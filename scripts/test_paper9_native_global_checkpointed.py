#!/usr/bin/env python3
"""Regression for the exact-target acceptance guard; no Agda proof run."""
import unittest
from pathlib import Path
import check_paper9_native_global_checkpointed as driver


class GuardTests(unittest.TestCase):
    def test_inherited_diagnostics_cannot_bypass(self):
        old = {"AGDA_TARGETS_FILE": "/tmp/not-the-proof", "DASHI_REPO_ROOT": "/tmp/other",
               "DASHI_SYNC_ONLY": "1", "DASHI_SKIP_RSYNC": "1",
               "DASHI_AGDA29_CLEAN": "1", "DASHI_AGDA29_EPHEMERAL": "1",
               "AGDA_STDLIB_UPDATE": "1", "AGDA_BIN": "/pinned/agda"}
        env = driver.acceptance_environment(old, Path("/proof"))
        self.assertNotIn("AGDA_TARGETS_FILE", env)
        self.assertEqual(env["DASHI_REPO_ROOT"], "/proof")
        for key in ("DASHI_SYNC_ONLY", "DASHI_SKIP_RSYNC", "DASHI_AGDA29_CLEAN",
                    "DASHI_AGDA29_EPHEMERAL", "AGDA_STDLIB_UPDATE"):
            self.assertEqual(env[key], "0")
        self.assertEqual(env["DASHI_NO_TMUX"], "1")
        self.assertEqual(env["AGDA_BIN"], "/pinned/agda")
        self.assertEqual(old["DASHI_SYNC_ONLY"], "1")

    def test_exact_target(self):
        target = driver.TERMINAL
        self.assertTrue(driver.checked_requested_stage("Checking: "+target+"\n", target))
        for log in ("", "Shadow tree synchronized: /shadow\n",
                    "Checking: Other.agda\n",
                    "Checking: "+target+"\nChecking: Other.agda\n",
                    "Checking: "+target+"\nShadow tree synchronized: /shadow\n"):
            self.assertFalse(driver.checked_requested_stage(log, target))


if __name__ == "__main__":
    unittest.main()
