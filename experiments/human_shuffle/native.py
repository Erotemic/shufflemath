"""Compile a C or C++ file of this package once, into the user's cache."""
from __future__ import annotations

import hashlib
import os
import platform
import shutil
import subprocess
from functools import lru_cache
from pathlib import Path
from typing import Optional


@lru_cache(maxsize=None)
def compiled(source: Path) -> Optional[Path]:
    """The program built from ``source``, or None without a compiler."""
    names = ("c++", "g++", "clang++") if source.suffix == ".cpp" else ("cc", "gcc", "clang")
    cc = next(filter(None, map(shutil.which, names)), None)
    if cc is None:
        return None
    key = hashlib.sha256(source.read_bytes() + platform.node().encode()).hexdigest()[:16]
    cache = Path(os.environ.get("XDG_CACHE_HOME") or Path.home() / ".cache") / "shufflemath"
    out = cache / f"{source.stem}-{key}"
    if out.exists():
        return out
    try:
        cache.mkdir(parents=True, exist_ok=True)
        part = out.with_suffix(f".{os.getpid()}")
        for extra in (["-fopenmp"], []):
            if subprocess.run([cc, "-O3", "-march=native", *extra, str(source), "-o", str(part)],
                              capture_output=True).returncode == 0:
                part.replace(out)
                return out
    except OSError:
        pass
    return None
