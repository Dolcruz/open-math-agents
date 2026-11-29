import argparse
import contextlib
import importlib.util
import io
import json
from pathlib import Path
import tempfile
import time
import unittest

QUEUE_PATH = Path(__file__).resolve().parents[1] / "tools" / "dolcruz" / "queue.py"
spec = importlib.util.spec_from_file_location("proof_queue", QUEUE_PATH)
queue = importlib.util.module_from_spec(spec)
spec.loader.exec_module(queue)


class RejectedClaimRecoveryTest(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)
        self.db = Path(self.tmp.name) / "queue.sqlite3"
        self.old_proof = Path(self.tmp.name) / "old.lean"
        self.old_proof.write_text("theorem old_proof : True := by trivial\n")
        self.old_details = {"proof": str(self.old_proof), "sha256": queue.digest(self.old_proof),
                            "pr": 123, "note": "Rejected because the parent was missing"}
        with queue.database(self.db) as conn:
            conn.execute("INSERT INTO work VALUES (?,?,?,?,?,?)", (
                "example.R1.H1", "old-worker", "rejected", time.time() + 3600,
                time.time(), json.dumps(self.old_details)))

    def claim(self, owner):
        with contextlib.redirect_stdout(io.StringIO()):
            self.assertEqual(queue.claim(argparse.Namespace(
                db=self.db, target="example.R1.H1", owner=owner, minutes=30)), 0)

    def row(self):
        with queue.database(self.db) as conn:
            return dict(conn.execute("SELECT * FROM work WHERE target=?", ("example.R1.H1",)).fetchone())

    def record_replacement(self, owner):
        proof = Path(self.tmp.name) / "new.lean"
        proof.write_text("theorem new_proof : True := True.intro\n")
        with contextlib.redirect_stdout(io.StringIO()):
            queue.record(argparse.Namespace(db=self.db, target="example.R1.H1", owner=owner,
                state="proof_ready", proof=proof, pr=456, note="Replacement checked"))
        return proof

    def test_new_owner_keeps_failed_artifact_without_treating_it_as_current(self):
        self.claim("new-worker")
        details = json.loads(self.row()["details"])
        self.assertEqual(set(details), {"prior_attempts"})
        prior = details["prior_attempts"]
        self.assertEqual(prior[0]["owner"], "old-worker")
        self.assertEqual(prior[0]["state"], "rejected")
        self.assertEqual(prior[0]["details"], self.old_details)
        proof = self.record_replacement("new-worker")
        after = json.loads(self.row()["details"])
        self.assertEqual(after["prior_attempts"], prior)
        self.assertEqual(after["sha256"], queue.digest(proof))
        self.assertEqual(after["pr"], 456)
        self.assertTrue(self.old_proof.exists())

    def test_same_owner_repair_archives_before_overwriting_proof_metadata(self):
        self.claim("old-worker")
        self.record_replacement("old-worker")
        details = json.loads(self.row()["details"])
        self.assertEqual(details["prior_attempts"][0]["details"], self.old_details)
        self.assertEqual(details["pr"], 456)

    def test_renewal_retains_history_without_duplicate_attempt(self):
        self.claim("new-worker")
        before = self.row()["details"]
        self.claim("new-worker")
        self.assertEqual(self.row()["details"], before)


if __name__ == "__main__":
    unittest.main()
