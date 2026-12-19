"""Small regression checks for proof collection. No signing keys are needed."""
import json
import re
from pathlib import Path
import subprocess
import tempfile
import unittest
from unittest.mock import patch

from memory_bridge import parse, translate, definitions
from memory_layout import parse_goal
from annotate import HERE, ROOT, attach, prepare
from wp import check_coverage, check_task
from coverage_report import review


class VerificationTests(unittest.TestCase):
    def setUp(self):
        directory = tempfile.TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        self.root = Path(directory.name)
        self.file = self.root / "sample_Why3_Z3_4_8_12.why"
        self.header = b"(* WP Task for Prover Z3,4.8.12 *)\n"
        self.body = b"(assert false)\n(check-sat)\n"
        self.file.write_bytes(self.header + self.body)

    def test_manual_arithmetic_bridge_inventory(self):
        # Inventory only. Equivalence of the two statement languages is manual.
        header = HERE / "include" / "word_facts.h"
        imported = re.findall(r"^\s*axiom\s+(\w+):", header.read_text(), re.M)
        lean = (ROOT / "proofs" / "WordFacts.lean").read_text()
        self.assertTrue(imported)
        self.assertCountEqual(imported, re.findall(r"^theorem (\w+) ", lean, re.M))
        self.assertCountEqual(imported, re.findall(r"^#print axioms (\w+)$", lean, re.M))
        for file in list(HERE.glob("*.acsl")) + list((HERE / "include").rglob("*.h")):
            if file != header:
                self.assertNotRegex(file.read_text(), r"\b(?:axiom|admit)\b")

    def test_typed_translation(self):
        shift = "(assert (forall ((p addr) (k Int)) (= (shift p k) (addrqtmk (base p) (+ (offset p) k)))))"
        self.assertIn("⟨p.base, (p.offset + k)⟩", translate("shift'def", shift))
        for wrong in (shift.replace("shift p k", "shift k p"), shift.replace("+", "*"),
                      shift.replace("(base p)", "(base z)"), shift + shift):
            with self.assertRaises(ValueError):
                translate("shift'def", wrong)
        with self.assertRaises(ValueError):
            parse("(select (unclosed)")
        with self.assertRaises(ValueError):
            definitions("(declare-sort addr 0)")

    def test_nested_member_uses_cell_offsets(self):
        goal = """(assert (not (forall ((t (Array Int Int)) (a addr))
            (=> (<= (region (base a)) 0) (=> (linked t)
            (=> (valid_rw t a 21483)
                (valid_rw t (shift (shift a 3655) 5556) 3309))))))) (check-sat)"""
        self.assertEqual(parse_goal(goal), (21483, 9211, 3309))
        for bad in (goal.replace("a 3655", "p 3655"), goal.replace("5556", "delta"),
                    goal.replace("t (shift", "other (shift"), goal.replace("valid_rw", "valid_rd"),
                    goal.replace("linked t", "linked u"), goal + goal):
            with self.assertRaises(ValueError):
                parse_goal(bad)

    def test_overlay_rejects_code(self):
        with self.assertRaises(ValueError):
            attach("int x;\n" * 40, "@2\n*/ int extra; /*")

    def test_malformed_task_is_rejected(self):
        for data in (self.body, self.header, self.header + self.body * 2):
            self.file.write_bytes(data)
            with self.assertRaises(ValueError):
                check_task((self.file, 1))

    def test_missing_rte_or_warning_is_rejected(self):
        log = "[rte:annot] annotating function f\n"
        check_coverage(log, {"f"})
        with self.assertRaises(RuntimeError):
            check_coverage(log, {"f", "g"})
        with self.assertRaises(RuntimeError):
            check_coverage(log + "[wp] Warning: \n  Unknown contract\n", {"f"})

    def test_unknown_and_timeout_do_not_prove_a_goal(self):
        for response in (subprocess.CompletedProcess([], 0, b"unknown\n", b""),
                         subprocess.TimeoutExpired([], 1)):
            with patch("wp.subprocess.run", side_effect=[response] * 3):
                self.assertIsNone(check_task((self.file, 1)))

    def test_retry_keeps_the_formula(self):
        answers = [subprocess.CompletedProcess([], 0, b"unknown\n", b""),
                   subprocess.CompletedProcess([], 0, b"unsat\n", b"")]
        with patch("wp.subprocess.run", side_effect=answers) as run:
            self.assertEqual(check_task((self.file, 1)), "cvc4")
            self.assertEqual([call.kwargs["input"] for call in run.call_args_list],
                             [self.body, self.body])

    def test_unexpected_solver_response_is_rejected(self):
        for code, output in ((0, b"sat"), (1, b"unsat"), (0, b"error\nunsat")):
            result = subprocess.CompletedProcess([], code, output, b"")
            with patch("wp.subprocess.run", return_value=result):
                with self.assertRaises(RuntimeError):
                    check_task((self.file, 1))

    def test_stale_header_or_unproved_report_is_rejected(self):
        src = self.root / "expected"
        folder = self.root / "provider-44"
        prepare(src)
        prepare(folder)
        header = folder / "include" / "memory_model.h"
        original = header.read_bytes()
        header.write_bytes(original + b"\n")
        with self.assertRaisesRegex(ValueError, "Stale source"):
            review(self.root, 44, src)
        header.write_bytes(original)
        (folder / "command.json").write_text(json.dumps(["-wp", "-wp-rte", "offline", "-wp-model", "Typed",
                                                        "-DLP_ML_DSA=44"]))
        names = ["frame", "expand_matrix", "xof"]
        (folder / "checked.json").write_text(json.dumps(
            {"mode": 44, "functions": names, "unproved": ["one"]}))
        (folder / "report.json").write_text(json.dumps(
            {"wp:functions": dict.fromkeys(names), "wp:global": {"wp:main": {}}}))
        (folder / "wp.log").write_text("".join(
            f"[rte:annot] annotating function {s}\n" for s in names))
        with self.assertRaisesRegex(ValueError, "Incomplete checks"):
            review(self.root, 44, src)


if __name__ == "__main__":
    unittest.main()
