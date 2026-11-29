"""Regression tests for read-only scans of incomplete Git object stores."""
import argparse
import importlib.util
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

spec = importlib.util.spec_from_file_location("family_scan", Path(__file__).with_name("family_scan.py"))
scanner = importlib.util.module_from_spec(spec)
sys.modules[spec.name] = scanner
spec.loader.exec_module(scanner)


class PartialCloneScanTests(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory(prefix="lts-partial-test-", dir="/tmp")
        self.root = Path(self.tmp.name)
        self.repo = self.root / "repo"
        self.repo.mkdir()
        self.git("init", "-q")
        self.git("config", "user.name", "Scanner Test")
        self.git("config", "user.email", "scanner-test@example.invalid")
        self.files = {
            "reductions/Demo.R1.lean": "def H1 : Prop := True\ndef H2 : Prop := True\n",
            "reductions/Missing.R1.lean": "def H1 : Prop := False\ndef H2 : Prop := True\n",
            "proofs/Demo.lean": "theorem OMA.solution : True := True.intro\n",
            "proofs/Demo.R1.H1.lean": "theorem OMA.solution : True := by trivial\n",
        }
        for name, content in self.files.items():
            path = self.repo / name
            path.parent.mkdir(exist_ok=True)
            path.write_text(content)
        self.git("add", ".")
        self.git("commit", "-qm", "Fixture")
        self.git("config", "core.repositoryformatversion", "1")
        self.git("config", "extensions.partialClone", "origin")
        self.git("config", "remote.origin.promisor", "true")
        self.git("config", "remote.origin.url", "proof-test::unused")
        self.git("config", "protocol.proof-test.allow", "always")
        self.called = self.root / "remote-was-called"
        helper = self.root / "git-remote-proof-test"
        helper.write_text("#!/bin/sh\nprintf invoked > \"$PROOF_TEST_SENTINEL\"\nexit 1\n")
        helper.chmod(0o755)
        self.environment = patch.dict(os.environ, {
            "PATH": str(self.root) + os.pathsep + os.environ["PATH"],
            "PROOF_TEST_SENTINEL": str(self.called),
        })
        self.environment.start()

    def tearDown(self):
        self.environment.stop()
        self.tmp.cleanup()

    def git(self, *args):
        return subprocess.check_output(["git", "-C", str(self.repo), *args], stderr=subprocess.PIPE).decode().strip()

    def remove_blob(self, name):
        sha = self.git("rev-parse", "HEAD:" + name)
        path = self.repo / ".git" / "objects" / sha[:2] / sha[2:]
        path.unlink()
        return sha

    def scan(self, families=None):
        args = argparse.Namespace(repo=str(self.repo), ref="HEAD", family=families or [],
            limit=20, max_siblings=4, evidence_max_bytes=65536,
            evidence_budget_bytes=2097152, source_repo="https://github.com/example/proofs")
        report = scanner.scan(args)
        self.assertFalse(self.called.exists(), "Scanning attempted a remote lazy fetch")
        return report

    def test_missing_proof_body_still_excludes_solved_target(self):
        self.remove_blob("proofs/Demo.R1.H1.lean")
        report = self.scan(["Demo"])
        self.assertEqual([r["target"] for r in report["results"]], ["Demo.R1.H2"])
        self.assertEqual(report["statistics"]["exact_proof_targets_excluded"], 1)
        self.assertEqual(report["statistics"]["proof_files_missing_locally"], 1)
        self.assertEqual(report["proof_evidence"]["Demo.R1.H1"]["reason"], "missing_local_blob")

    def test_missing_reduction_does_not_invent_hypotheses(self):
        sha = self.remove_blob("reductions/Missing.R1.lean")
        report = self.scan()
        self.assertEqual([r["target"] for r in report["results"]], ["Demo.R1.H2"])
        self.assertFalse(report["statistics"]["reduction_scan_complete"])
        self.assertEqual(report["statistics"]["reduction_files_missing_locally"], 1)
        self.assertEqual(report["warnings"][0]["blob_sha"], sha)

    def test_unknown_ancestor_size_is_explicit_and_not_read(self):
        self.remove_blob("proofs/Demo.lean")
        report = self.scan(["Demo"])
        self.assertIsNone(report["results"][0]["nearest_proved_ancestor"]["bytes"])
        self.assertEqual(report["proof_evidence"]["Demo"]["reason"], "missing_local_blob")
        self.assertEqual(report["proof_evidence"]["Demo.R1.H1"]["polarity"], "proof")

    def test_complete_clone_keeps_existing_semantics(self):
        report = self.scan(["Demo"])
        self.assertTrue(report["statistics"]["reduction_scan_complete"])
        self.assertEqual(report["statistics"]["reduction_files_missing_locally"], 0)
        self.assertEqual(report["statistics"]["proof_evidence_objects_read"], 2)
        self.assertEqual(report["proof_evidence"]["Demo"]["polarity"], "proof")


if __name__ == "__main__":
    unittest.main()
