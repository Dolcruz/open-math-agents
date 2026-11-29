"""Focused regressions for the import-order failures seen in real proofs."""

import hashlib
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

from header_guard import check_file, check_source


class HeaderGuardTests(unittest.TestCase):
    def assert_ok(self, source):
        report = check_source(source)
        self.assertTrue(report["ok"], report)
        return report

    def assert_late(self, source, count=1):
        report = check_source(source)
        errors = [error for error in report["errors"] if error["code"] == "late_import"]
        self.assertEqual(len(errors), count, report)
        self.assertFalse(report["ok"])
        return report

    def test_actual_e643_header_shape(self):
        self.assert_late("import OMAReductions.R_Erdos643\n\n/-!\nAttribution.\n-/\n\nimport Mathlib\n")

    def test_actual_kaplansky_header_shape(self):
        self.assert_late("import OMAReductions.R_Kaplansky\n/-! Credit -/\n"
                         "import Mathlib.RingTheory.TensorProduct.Maps\n"
                         "import Mathlib.Algebra.Quaternion\n", 2)

    def test_repaired_attribution_after_all_imports(self):
        self.assert_ok("import OMAReductions.R_Test\nimport Mathlib\n/-! Credit -/\ntheorem x : True := trivial\n")

    def test_ordinary_attribution_before_and_between_imports(self):
        self.assert_ok("/- License -/\nimport A\n/- Credit -/\nimport B\n")

    def test_nested_doc_markers_inside_ordinary_comment_are_whitespace(self):
        self.assert_ok("/- outer /-! nested doc -/ /-- nested declaration -/ -/\nimport A\n")

    def test_lean_compact_ordinary_comment_opener(self):
        # Lean's whitespace parser consumes the third character before its
        # nested-comment scanner starts. This was checked with parseHeader.
        self.assert_ok("/-/-/ import A\n")
        self.assert_ok("/-/-/ import A /-/-/ import B\n")

    def test_doc_opener_dash_is_not_an_early_comment_close(self):
        report = check_source("/--/")
        self.assertFalse(report["ok"])
        self.assertEqual(report["errors"][0]["code"], "unterminated_comment")

    def test_module_doc_with_nested_comments_is_still_a_boundary(self):
        report = self.assert_late("import A\n/-! docs /- nested -/ still docs -/\nimport B\n")
        self.assertEqual(report["header_end"]["reason"], "module documentation")

    def test_declaration_doc_ends_header_too(self):
        report = self.assert_late("/-- A declaration doc is a token, not whitespace. -/\nimport A\n")
        self.assertEqual(report["header_end"]["token"], "/--")

    def test_doc_lookalike_with_space_is_ordinary_comment(self):
        self.assert_ok("/- ! this is ordinary /- -/ -/\nimport A\n")

    def test_comment_only_and_empty_files_have_no_order_error(self):
        for source in ("", "\n-- import A\n", "/-! import A -/", "/-- import A -/"):
            with self.subTest(source=source):
                self.assert_ok(source)

    def test_line_comment_does_not_open_block_or_string(self):
        self.assert_ok('-- /-! " import Fake\nimport A\n-- import Fake\nimport B\n')

    def test_block_comment_quotes_are_not_string_delimiters(self):
        self.assert_ok('/- a quote " /- nested -/ -/ import A\n')
        self.assert_late('/-! a quote " -/ import A\n')

    def test_ordinary_comment_after_command_does_not_reopen_header(self):
        self.assert_late("import A\nnamespace N\n/- import Fake -/\nimport B\nend N\n")

    def test_late_import_after_any_command_on_same_or_later_line(self):
        for command in ("open Nat", "set_option maxRecDepth 100", "namespace N", "section",
                        "def x := 1", "#check Nat", "attribute [simp] Nat.add_zero"):
            for gap in ("\n", " "):
                with self.subTest(command=command, gap=gap):
                    self.assert_late("import A\n" + command + gap + "import B\n")

    def test_header_module_prelude_and_import_modifiers(self):
        report = self.assert_ok("/- License -/\nmodule\nprelude\npublic import A\n"
                                "public meta import B\nmeta import C\nimport all D\n")
        self.assertEqual([item["module"] for item in report["imports"]], ["A", "B", "C", "D"])

    def test_modifiers_and_module_identifier_can_span_lines_and_comments(self):
        self.assert_ok("module\npublic /- c -/ meta\nimport\nall\nA.B\n")

    def test_multiple_import_commands_on_same_line(self):
        self.assert_ok("import A import B\n")

    def test_import_accepts_one_identifier_not_entire_line(self):
        self.assert_late("import A open Nat import B\n")

    def test_misplaced_prelude_ends_header(self):
        self.assert_late("import A\nprelude\nimport B\n")

    def test_late_qualified_import_is_detected(self):
        self.assert_late("module\nimport A\n/-! Doc -/\npublic meta import B\n")

    def test_string_words_and_comment_markers_are_opaque(self):
        self.assert_ok('import A\ndef s := "import B /-! /- -- -/"\n')
        self.assert_late('import A\ndef s := "import B /-! -/"\nimport C\n')

    def test_escaped_quotes_backslashes_and_multiline_strings(self):
        self.assert_ok('import A\ndef s := "quote \\" import Fake\\n /-! end"\n')
        self.assert_ok('import A\ndef s := "line one\nimport Fake\nline three"\n')

    def test_raw_strings_with_hashes_and_embedded_quotes(self):
        self.assert_ok('import A\ndef s := r##"quote " import Fake /-! \nmore"##\n')
        self.assert_late('import A\ndef s := r#"import Fake"#\nimport B\n')

    def test_interpolated_string_nested_string(self):
        self.assert_ok('import A\ndef s := s!"hello {("import Fake /-!")} tail"\n')
        self.assert_late('import A\ndef s := m!"{(s!"nested {"import Fake"}")}"\nimport B\n')

    def test_chars_do_not_change_comment_or_delimiter_state(self):
        self.assert_ok("import A\ndef a := '/'\ndef b := '('\ndef c := '\\''\ndef d := '\\u0041'\n")

    def test_primed_identifiers_are_not_character_literals(self):
        self.assert_late("import A\ndef x' := 1\nimport B\n")

    def test_identifier_substrings_and_escaped_names_are_not_imports(self):
        self.assert_ok("import A\ndef important := 1\ndef importα := 2\ndef «import» := 3\n"
                       "#check Lean.Parser.Command.import\n#check «import Fake /-! »\n")

    def test_qualified_and_escaped_module_names(self):
        report = self.assert_ok("import A.«import».B\nimport «Module with space»\n")
        self.assertEqual(report["imports"][0]["module"], "A.«import».B")

    def test_name_literals_and_syntax_quotations_are_not_commands(self):
        self.assert_ok("import A\n#eval `import\n#eval ``import\n"
                       "#eval `(command| import B)\n#eval `(command| import C)\n")
        self.assert_late("import A\n#eval `(command| import Fake)\nimport Real\n")

    def test_syntax_declaration_string_is_not_an_import(self):
        self.assert_ok('import A\nsyntax "import" ident : command\n')

    def test_unterminated_comments_strings_and_identifiers_fail_closed(self):
        for source, code in (("import A\n/- nested /- x -/", "unterminated_comment"),
                             ('import A\ndef x := "import Fake', "unterminated_string"),
                             ('import A\ndef x := r##"unterminated"#', "unterminated_string"),
                             ("import «bad", "unterminated_identifier")):
            with self.subTest(code=code):
                report = check_source(source)
                self.assertFalse(report["ok"])
                self.assertEqual(report["errors"][0]["code"], code)

    def test_unclosed_quotation_does_not_silently_hide_later_import(self):
        report = check_source("import A\n#eval `(command|\nimport B\n")
        self.assertFalse(report["ok"])
        self.assertEqual(report["errors"][-1]["code"], "unclosed_delimiter")

    def test_missing_import_module_fails_closed(self):
        report = check_source("import\n/-! doc -/\n")
        self.assertFalse(report["ok"])
        self.assertEqual(report["errors"][0]["code"], "missing_module")

    def test_crlf_unicode_positions_and_exact_hash(self):
        source = "import A\r\n/-! α -/\r\n  import B\r\n"
        report = self.assert_late(source)
        self.assertEqual((report["errors"][0]["line"], report["errors"][0]["column"]), (3, 3))
        self.assertEqual(report["sha256"], hashlib.sha256(source.encode()).hexdigest())

    def test_cli_batch_json_failure_and_no_source_mutation(self):
        with tempfile.TemporaryDirectory() as directory:
            good, bad = (Path(directory) / name for name in ("good.lean", "bad.lean"))
            good.write_bytes(b"import A\r\n/-! Doc -/\r\n")
            bad.write_text("/-! Doc -/\nimport A\n", encoding="utf-8")
            before = good.read_bytes(), bad.read_bytes()
            result = subprocess.run([sys.executable, str(Path(__file__).with_name("header_guard.py")),
                                     "--json", str(good), str(bad)], capture_output=True, text=True)
            self.assertEqual(result.returncode, 1, result.stderr)
            self.assertEqual([report["ok"] for report in json.loads(result.stdout)], [True, False])
            self.assertEqual(before, (good.read_bytes(), bad.read_bytes()))
            self.assertEqual(check_file(good)["sha256"], hashlib.sha256(before[0]).hexdigest())

    def test_cli_missing_file_is_distinct_error(self):
        with tempfile.TemporaryDirectory() as directory:
            result = subprocess.run([sys.executable, str(Path(__file__).with_name("header_guard.py")),
                                     "--json", str(Path(directory) / "missing.lean")], capture_output=True, text=True)
            self.assertEqual(result.returncode, 2)
            self.assertEqual(json.loads(result.stdout)[0]["errors"][0]["code"], "read_error")


if __name__ == "__main__":
    unittest.main()
