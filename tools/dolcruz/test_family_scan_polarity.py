"""Regression checks for source polarity and bounded proof-reuse ranking.

The real-source excerpts test lexical indexing, not Lean validity. Their pinned
source is lefttosolve2/open-math-agents at
2a34633a6b384c62de81c2f73cdcd3d6add1e50e. No network or Lean invocation is used.
"""

from __future__ import annotations

import argparse
import os
from pathlib import Path
import subprocess
import tempfile
import unittest

import family_scan as scan


REAL_REFUTATIONS = {
    "OeisA108569.conjecture": """
-- Reuse the odd witness from the existing disproof.
set_option maxRecDepth 10000 in
theorem OMA.disproof : ¬ (type_of% @OeisA108569.conjecture) := by
  intro h
  have ht : Nat.totient 5095354107 = 3393612288 := by
    rw [Nat.totient_eq_div_primeFactors_mul]
    decide +kernel
""",
    "OeisA105720.conjecture": """
/-- The fourth square, independently reported in formal-conjectures issue 8311.
The two inclusive prime prefixes are certified above by a weighted Legendre sieve. -/
theorem OMA.disproof : ¬ (type_of% @OeisA105720.conjecture) := by
  intro h
  have hs : IsSquare (OeisA105720.a 111008771) := by
    rw [OMA.SumSieve.square_witness OMA.SumSieve.pages OMA.SumSieve.indices
      OMA.SumSieve.s0b4911 OMA.SumSieve.s1b6819]
    exact ⟨622112686,by decide⟩
  rcases (h 111008771 (by decide)).mp hs with h|h|h <;> omega
""",
    "oeis-a060957": """
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a060957.main) := by
  intro h
  apply Ang.disproof
  intro n p hp hpn m a hm ha k hk hka
  apply Ang.mem_products_iff.mpr
  exact h n p a m k hp hpn (Ang.mem_products_iff.mp hm) (Ang.mem_products_iff.mp ha) hk hka
""",
}

POSITIVE = "theorem OMA.solution : True := by trivial\n"
NEGATIVE = "theorem OMA.disproof : ¬ False := by simp\n"
REDUCTION = "def H1 : Prop := ∀ n : ℕ, n + 0 = n\ndef H2 : Prop := True\n"


class PolarityTests(unittest.TestCase):
    def evidence(self, source: str) -> dict:
        return scan.proof_evidence(source)

    def test_real_root_refutations_are_not_positive(self):
        for target, excerpt in REAL_REFUTATIONS.items():
            with self.subTest(target=target):
                evidence = self.evidence(excerpt)
                self.assertEqual(evidence["polarity"], "disproof")
                self.assertEqual(evidence["conclusion_declarations"], ["OMA.disproof"])

    def test_fake_comment_and_string_declarations_are_ignored(self):
        decoys = '''
/- theorem OMA.solution : True := by trivial
   /- theorem OMA.disproof : ¬ False := by simp -/
-/
-- theorem OMA.solution : True := by trivial
def message := "theorem OMA.solution : True := by trivial"
'''
        self.assertEqual(self.evidence(decoys)["polarity"], "undetermined")
        self.assertEqual(self.evidence(decoys + NEGATIVE)["polarity"], "disproof")
        self.assertEqual(self.evidence(decoys + POSITIVE)["polarity"], "proof")

    def test_namespace_and_root_qualified_conclusions(self):
        sources = [
            "namespace OMA\ntheorem solution : True := by trivial\nend OMA\n",
            "namespace OMA\nnoncomputable section\ntheorem solution : True := by trivial\nend\nend OMA\n",
            "namespace Helper\ntheorem _root_.OMA.solution : True := by trivial\nend Helper\n",
            "namespace «OMA»\ntheorem «solution» : True := by trivial\nend «OMA»\n",
            "section Outer\nnamespace OMA\nsection\ntheorem solution : True := by trivial\nend\nend OMA\nend Outer\n",
        ]
        for source in sources:
            with self.subTest(source=source):
                self.assertEqual(self.evidence(source)["polarity"], "proof")
        self.assertEqual(self.evidence(
            "namespace OMA\ntheorem disproof : ¬ False := by simp\nend OMA\n"
        )["polarity"], "disproof")

    def test_raw_string_with_quotes_cannot_forge_a_conclusion(self):
        source = '''def message := r##"a quote " and a shorter delimiter "#
theorem OMA.solution : True := by trivial
"##
'''
        self.assertEqual(self.evidence(source + NEGATIVE)["polarity"], "disproof")
        with self.assertRaises(ValueError):
            self.evidence('def message := r#"unclosed')

    def test_shadow_namespace_is_not_root_conclusion(self):
        source = "namespace Helper\n" + POSITIVE + "end Helper\n" + NEGATIVE
        self.assertEqual(self.evidence(source)["polarity"], "disproof")
        self.assertEqual(self.evidence(
            "namespace OMA.Helpers\ntheorem solution : True := by trivial\nend OMA.Helpers\n"
        )["polarity"], "undetermined")

    def test_dot_inside_escaped_identifier_is_not_namespace_separator(self):
        self.assertEqual(self.evidence(
            "theorem «OMA.solution» : True := by trivial\n"
        )["polarity"], "undetermined")

    def test_duplicate_and_mixed_conclusions_are_ambiguous(self):
        for source in [POSITIVE + POSITIVE, POSITIVE + NEGATIVE,
                       POSITIVE + "namespace OMA\ntheorem solution : True := by trivial\nend OMA\n"]:
            with self.subTest(source=source):
                evidence = self.evidence(source)
                self.assertEqual(evidence["polarity"], "undetermined")
                self.assertEqual(evidence["polarity_reason"], "multiple_canonical_conclusions")

    def test_attributes_and_multiline_theorem_name_are_indexed(self):
        self.assertEqual(self.evidence("@[simp] " + POSITIVE)["polarity"], "proof")
        self.assertEqual(self.evidence(
            "@[simp]\ntheorem\n  _root_.OMA.disproof : ¬ False := by simp\n" + POSITIVE
        )["polarity"], "undetermined")

    def test_unbalanced_scope_never_assumes_positive(self):
        for source in ["namespace OMA\ntheorem solution : True := by trivial\n", "end\n" + POSITIVE]:
            self.assertEqual(self.evidence(source)["polarity_reason"], "unbalanced_scope")

    def test_private_conclusion_is_not_canonical(self):
        self.assertEqual(self.evidence("private " + POSITIVE)["polarity"], "undetermined")
        self.assertEqual(self.evidence("private " + POSITIVE + NEGATIVE)["polarity"], "disproof")

    def test_mutual_end_does_not_pop_namespace(self):
        source = "namespace OMA\nmutual\ndef f : Nat := 0\nend\ntheorem solution : True := by trivial\nend OMA\n"
        self.assertEqual(self.evidence(source)["polarity"], "proof")

    def test_malformed_comment_is_not_evidence(self):
        with self.assertRaises(ValueError):
            self.evidence("/-" + POSITIVE)

    def test_existing_hypothesis_comment_and_duplicate_guard(self):
        self.assertEqual(list(scan.extract_hypotheses(
            "-- def H3 : Prop := False\n/- def H4 : Prop := False -/\n" + REDUCTION
        )), ["H1", "H2"])
        with self.assertRaises(ValueError):
            scan.extract_hypotheses(REDUCTION + "def H1 : Prop := False\n")


class RankingIntegrationTests(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory(prefix="scan-polarity-", dir=Path(__file__).resolve().parent)
        self.addCleanup(self.temp.cleanup)
        self.repo = Path(self.temp.name)
        self.git("init", "-q")

    def git(self, *args: str):
        return subprocess.run(
            ["git", "-c", "user.name=Scanner Fixture", "-c", "user.email=fixture@example.invalid",
             "-c", "commit.gpgsign=false", "-c", "core.hooksPath=/dev/null", "-C", str(self.repo), *args],
            check=True, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
            env={**os.environ, "GIT_NO_LAZY_FETCH": "1"},
        )

    def write(self, path: str, content: str):
        file = self.repo / path
        file.parent.mkdir(parents=True, exist_ok=True)
        file.write_text(content)

    def root(self, name: str, proof: str):
        self.write(f"reductions/{name}.R1.lean", REDUCTION)
        self.write(f"proofs/{name}.lean", proof)

    def run_scan(self, **options):
        self.git("add", ".")
        self.git("commit", "-qm", "fixture", "--allow-empty", "--no-verify")
        settings = dict(repo=str(self.repo), ref="HEAD", family=[], limit=25, max_siblings=4,
                        evidence_max_bytes=65536, evidence_budget_bytes=2097152,
                        source_repo="https://github.com/example/fixture")
        settings.update(options)
        return scan.scan(argparse.Namespace(**settings))

    def test_limit_applies_after_refutation_is_demoted(self):
        self.root("ARefuted", REAL_REFUTATIONS["OeisA108569.conjecture"])
        self.root("ZPositive", POSITIVE)
        result = self.run_scan(limit=1)
        self.assertEqual(result["results"][0]["target"], "ZPositive.R1.H1")
        self.assertEqual(result["results"][0]["reuse_class"], "positive_ancestor_requires_bridge")
        self.assertFalse(result["eligibility_checked"])

    def test_refutation_kept_as_manual_source(self):
        self.root("ARefuted", NEGATIVE)
        result = self.run_scan()["results"][0]
        self.assertEqual(result["reuse_class"], "refuted_ancestor_manual_only")
        self.assertEqual(result["nearest_proved_ancestor"]["polarity"], "disproof")
        self.assertEqual(result["nearest_proved_ancestor"]["reuse_role"], "refutation_manual_only")

    def test_positive_sibling_does_not_hide_refuted_ancestor(self):
        self.root("Refuted", NEGATIVE)
        self.write("proofs/Refuted.R1.H2.lean", POSITIVE)
        result = self.run_scan()["results"][0]
        self.assertEqual(result["reuse_class"], "refuted_ancestor_manual_only")
        self.assertEqual(result["proved_siblings"][0]["polarity"], "proof")

    def test_positive_sibling_and_exact_proof_exclusion(self):
        self.write("reductions/Sibling.R1.lean", REDUCTION)
        self.write("proofs/Sibling.R1.H2.lean", POSITIVE)
        report = self.run_scan()
        self.assertEqual([r["target"] for r in report["results"]], ["Sibling.R1.H1"])
        result = report["results"][0]
        self.assertEqual(result["reuse_class"], "positive_sibling_requires_bridge")
        self.assertEqual(result["proved_siblings"][0]["polarity"], "proof")
        self.assertEqual(report["statistics"]["exact_proof_targets_excluded"], 1)

    def test_zero_budget_marks_sources_unclassified(self):
        self.root("ARefuted", NEGATIVE)
        self.root("ZPositive", POSITIVE)
        report = self.run_scan(evidence_budget_bytes=0)
        self.assertEqual(report["statistics"]["proof_evidence_objects_read"], 0)
        for result in report["results"]:
            self.assertEqual(result["reuse_class"], "source_unclassified")
            self.assertEqual(result["nearest_proved_ancestor"]["polarity_status"], "skipped")
            self.assertEqual(result["nearest_proved_ancestor"]["polarity_reason"], "total_byte_budget")

    def test_oversized_source_is_not_presumed_positive(self):
        self.root("ARefuted", NEGATIVE)
        report = self.run_scan(evidence_max_bytes=1)
        result = report["results"][0]
        self.assertEqual(result["reuse_class"], "source_unclassified")
        self.assertEqual(result["nearest_proved_ancestor"]["polarity_reason"], "per_file_byte_limit")

    def test_ambiguous_source_is_not_ranked_as_positive(self):
        self.root("AAmbiguous", POSITIVE + NEGATIVE)
        self.root("ZPositive", POSITIVE)
        report = self.run_scan()
        self.assertEqual(report["results"][0]["target"], "ZPositive.R1.H1")
        ambiguous = next(r for r in report["results"] if r["target"] == "AAmbiguous.R1.H1")
        self.assertEqual(ambiguous["reuse_class"], "source_unclassified")

    def test_parse_error_remains_explicit_and_unclassified(self):
        self.root("Malformed", "/* not Lean */\n/-" + POSITIVE)
        result = self.run_scan()["results"][0]
        self.assertEqual(result["reuse_class"], "source_unclassified")
        self.assertEqual(result["nearest_proved_ancestor"]["polarity_status"], "parse_error")

    def test_shared_blob_is_read_once(self):
        self.root("One", POSITIVE)
        self.root("Two", POSITIVE)
        report = self.run_scan()
        self.assertEqual(report["statistics"]["proof_evidence_objects_read"], 1)
        self.assertEqual(report["statistics"]["proof_evidence_bytes_read"], len(POSITIVE.encode()))
        self.assertEqual(set(report["proof_evidence"]), {"One", "Two"})

    def test_zero_result_limit_reads_no_proof_bodies(self):
        self.root("One", POSITIVE)
        report = self.run_scan(limit=0)
        self.assertEqual(report["results"], [])
        self.assertEqual(report["statistics"]["proof_evidence_objects_read"], 0)


if __name__ == "__main__":
    unittest.main()
