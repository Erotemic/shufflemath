#!/usr/bin/env python3
"""Merge only the Inkling-owned settings, without replacing unrelated config."""
import argparse
import json
import os
from pathlib import Path
import stat
import sys
import tempfile


MANAGED = {
    "mode": "additive",
    "routeShell": False,
    "enableMcp": True,
    "toolProfile": "lean",
    "toolPrefix": "lc_",
}
MANAGED_ENV = {
    "LEAN_CTX_COMPRESSION_LEVEL": "lite",
    "LEAN_CTX_SAVINGS_FOOTER": "never",
}


def agent_dir():
    return Path(os.environ.get("PI_CODING_AGENT_DIR", str(Path.home() / ".pi/agent"))).expanduser()


def read_object(path):
    if path.exists():
        data = json.loads(path.read_text(encoding="utf-8"))
    else:
        data = {}
    if not isinstance(data, dict):
        raise ValueError(f"{path}: expected a JSON object")
    return data


def desired_config(config):
    result = dict(config)
    env = result.get("env", {})
    if not isinstance(env, dict):
        raise ValueError("Expected config.env to be a JSON object; refusing to overwrite it")
    result.update(MANAGED)
    result["env"] = dict(env, **MANAGED_ENV)
    return result


def write_atomic(path, data):
    # Preserve an existing config's permission bits; create new configs private.
    # Do not silently replace a symlink (potentially managed by provisioning).
    if path.is_symlink():
        raise ValueError(f"{path}: symlink; manage its target explicitly")
    path.parent.mkdir(parents=True, exist_ok=True)
    mode = stat.S_IMODE(path.stat().st_mode) if path.exists() else 0o600
    fd, tmpname = tempfile.mkstemp(prefix=f".{path.name}.", dir=path.parent)
    try:
        with os.fdopen(fd, "w", encoding="utf-8") as file:
            os.fchmod(file.fileno(), mode)
            json.dump(data, file, indent=2, ensure_ascii=False)
            file.write("\n")
            file.flush()
            os.fsync(file.fileno())
        os.replace(tmpname, path)
    finally:
        if os.path.exists(tmpname):
            os.unlink(tmpname)


def configure(path, check=False):
    original = read_object(path)
    desired = desired_config(original)
    if original == desired:
        print(f"OK: {path}")
        return 0
    if check:
        print(f"Configuration differs: {path}", file=sys.stderr)
        return 1
    write_atomic(path, desired)
    print(f"Updated: {path}")
    return 0


def mcp_state(path, version):
    """0 = matching, 3 = absent, 4 = conflicting. Never print server secrets."""
    root = read_object(path)
    servers = root.get("mcpServers", {})
    if not isinstance(servers, dict):
        raise ValueError(f"{path}: mcpServers must be an object")
    if "lean-lsp" not in servers:
        print("Global lean-lsp registration is absent")
        return 3
    server = servers["lean-lsp"]
    if (isinstance(server, dict) and server.get("command") == "uvx"
            and server.get("args") == [f"lean-lsp-mcp=={version}"]):
        print(f"OK: global lean-lsp registration ({version})")
        return 0
    print("Conflicting global lean-lsp registration; inspect it locally and explicitly replace it if desired", file=sys.stderr)
    return 4


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("action", choices=["apply", "check", "mcp-state"])
    parser.add_argument("--agent-dir", type=Path, default=agent_dir())
    parser.add_argument("--lean-lsp-version", default=os.environ.get("INKLING_LEAN_LSP_VERSION", "0.33.0"))
    args = parser.parse_args()
    try:
        if args.action == "mcp-state":
            return mcp_state(args.agent_dir / "mcp.json", args.lean_lsp_version)
        config = args.agent_dir / "extensions/pi-lean-ctx/config.json"
        return configure(config, check=args.action == "check")
    except (OSError, ValueError) as exc:
        print(f"Configuration error: {exc}", file=sys.stderr)
        return 1


if __name__ == "__main__":
    sys.exit(main())
