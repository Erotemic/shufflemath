#!/usr/bin/env python3
"""Offline tests: only temporary files are touched."""
from contextlib import redirect_stdout
import io
import json
from pathlib import Path
import stat
import tempfile
import unittest

from configure import MANAGED, MANAGED_ENV, configure, mcp_state


class ConfigTests(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)
        self.root = Path(self.tmp.name)
        self.path = self.root / "extensions/pi-lean-ctx/config.json"

    def put(self, value):
        self.path.parent.mkdir(parents=True, exist_ok=True)
        self.path.write_text(json.dumps(value), encoding="utf-8")

    def test_create_and_idempotence(self):
        self.assertEqual(configure(self.path), 0)
        config = json.loads(self.path.read_text())
        self.assertEqual(config, dict(MANAGED, env=MANAGED_ENV))
        self.assertEqual(stat.S_IMODE(self.path.stat().st_mode), 0o600)
        before = self.path.stat().st_mtime_ns
        self.assertEqual(configure(self.path), 0)
        self.assertEqual(self.path.stat().st_mtime_ns, before)
        self.assertEqual(configure(self.path, check=True), 0)

    def test_merge_exact_observed_config(self):
        self.put({"env": {**MANAGED_ENV, "CUSTOM": "keep"}, "routeShell": True,
                  "other": [1, 2]})
        self.path.chmod(0o640)
        self.assertEqual(configure(self.path, check=True), 1)
        self.assertEqual(configure(self.path), 0)
        config = json.loads(self.path.read_text())
        self.assertEqual(config, {**MANAGED, "env": {**MANAGED_ENV, "CUSTOM": "keep"}, "other": [1, 2]})
        self.assertEqual(stat.S_IMODE(self.path.stat().st_mode), 0o640)

    def test_bad_json_not_overwritten(self):
        self.put({})
        self.path.write_text("invalid", encoding="utf-8")
        with self.assertRaises(ValueError):
            configure(self.path)
        self.assertEqual(self.path.read_text(), "invalid")

    def test_bad_env_not_overwritten(self):
        self.put({"env": ["bad"]})
        before = self.path.read_bytes()
        with self.assertRaises(ValueError):
            configure(self.path)
        self.assertEqual(self.path.read_bytes(), before)

    def test_symlink_not_replaced(self):
        target = self.root / "managed.json"
        target.write_text("{}")
        self.path.parent.mkdir(parents=True)
        self.path.symlink_to(target)
        with self.assertRaises(ValueError):
            configure(self.path)
        self.assertTrue(self.path.is_symlink())
        self.assertEqual(target.read_text(), "{}")

    def test_mcp_absent_matching_conflicting(self):
        path = self.root / "mcp.json"
        self.assertEqual(mcp_state(path, "0.33.0"), 3)
        value = {"mcpServers": {"other": {"command": "other"}, "lean-lsp": {
            "command": "uvx", "args": ["lean-lsp-mcp==0.33.0"], "env": {"EXTRA": "keep"}}}}
        path.write_text(json.dumps(value))
        before = path.read_bytes()
        self.assertEqual(mcp_state(path, "0.33.0"), 0)
        self.assertEqual(mcp_state(path, "0.34.0"), 4)
        self.assertEqual(path.read_bytes(), before)


if __name__ == "__main__":
    # Silence routine helper messages in the test output.
    with redirect_stdout(io.StringIO()):
        unittest.main()
