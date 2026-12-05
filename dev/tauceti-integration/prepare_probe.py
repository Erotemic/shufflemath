#!/usr/bin/env python3
"""Prepare a pinned, isolated Lake probe; never edit the production checkout."""
from __future__ import annotations

import argparse
import json
from pathlib import Path
import re
import subprocess

URL = "https://github.com/TauCetiProject/TauCeti.git"
REVIEWED = "6a08df592dbe16c29dca320a9e3ee2425e573d66"
MODULES = {
    "TauCeti.Probability.Kernel.PMF": [
        "ProbabilityTheory.Kernel.ofPMF",
        "ProbabilityTheory.Kernel.ofPMF_apply_singleton",
        "ProbabilityTheory.Kernel.ofPMF_comp_ofPMF",
    ],
    "TauCeti.Probability.Kernel.Invariance": [
        "ProbabilityTheory.Kernel.invariant_ofPMF_toMeasure_iff",
        "ProbabilityTheory.Kernel.isReversible_ofPMF_toMeasure_iff",
    ],
    "TauCeti.Probability.Kernel.Matrix.Spectral": [
        "ProbabilityTheory.Kernel.symmetrizedTransitionMatrix",
        "ProbabilityTheory.Kernel.exists_orthonormal_eigenbasis",
    ],
    "TauCeti.Probability.Kernel.Matrix.Transition": [
        "ProbabilityTheory.Kernel.transitionMatrix_comp",
        "ProbabilityTheory.Kernel.isReversible_iff_measureReal_mul_transitionMatrix",
    ],
    "TauCeti.Probability.MarkovChain.AbsoluteSpectralGap": [
        "ProbabilityTheory.Kernel.absSpectralGap",
        "ProbabilityTheory.Kernel.norm_le_one_sub_absSpectralGap",
    ],
    "TauCeti.Probability.MarkovChain.Mixing": [
        "ProbabilityTheory.Kernel.tvToStationary",
        "ProbabilityTheory.Kernel.mixingTime_le_iff",
        "ProbabilityTheory.Kernel.dobrushinCoeff_comp_le",
    ],
    "TauCeti.Probability.MarkovChain.DirichletForm": [
        "ProbabilityTheory.Kernel.spectralGap_mul_variance_le_dirichletForm",
    ],
    "TauCeti.MeasureTheory.Measure.TotalVariation.Countable": [
        "MeasureTheory.tvDist_eq_tsum_abs_singleton",
    ],
    "TauCeti.Analysis.InnerProductSpace.CourantFischer": [
        "LinearMap.IsSymmetric.abs_eigenvalues_sub_le_opNorm",
    ],
    "TauCeti.Analysis.InnerProductSpace.YuWangSamworth.SinTheta": [
        "LinearMap.IsSymmetric.sinThetaFrobenius_orderedEigenframe_le",
    ],
}
SHA = re.compile(r"[0-9a-f]{40}\Z")


def git(repo: Path, *args: str) -> str:
    return subprocess.check_output(["git", "-C", str(repo), *args], text=True,
                                   stderr=subprocess.PIPE).strip()


def manifest_pins(manifest: dict) -> dict:
    return {p["name"]: p["rev"] for p in manifest["packages"] if p.get("rev")}


def metadata(repo: Path, rev: str) -> dict:
    sha = git(repo, "rev-parse", "--verify", rev + "^{commit}")
    manifest = json.loads(git(repo, "show", f"{sha}:lake-manifest.json"))
    pins = manifest_pins(manifest)
    mathlib = next(p for p in manifest["packages"] if p["name"] == "mathlib")
    if not SHA.fullmatch(sha) or not SHA.fullmatch(pins["mathlib"]):
        raise ValueError("Expected full Git commit IDs")
    if mathlib["url"].rstrip("/").removesuffix(".git") != "https://github.com/leanprover-community/mathlib4":
        raise ValueError("Unexpected Mathlib upstream; inspect manually")
    toolchain = git(repo, "show", f"{sha}:lean-toolchain")
    if not re.fullmatch(r"leanprover/lean4:v[0-9A-Za-z.\-]+", toolchain):
        raise ValueError(f"Unexpected Lean toolchain: {toolchain!r}")
    return {"tauceti_rev": sha, "tauceti_url": URL, "lean_toolchain": toolchain,
            "mathlib_rev": pins["mathlib"], "mathlib_url": mathlib["url"],
            "upstream_dependency_pins": pins}


def source_screen(repo: Path, rev: str) -> list[str]:
    """A cheap source-presence screen, NOT a build or visibility check."""
    missing = []
    for module, names in MODULES.items():
        path = module.replace(".", "/") + ".lean"
        try:
            src = git(repo, "show", f"{rev}:{path}")
        except subprocess.CalledProcessError:
            missing.append(path)
            continue
        for name in names:
            leaf = name.rsplit(".", 1)[-1]
            if not re.search(r"\b(?:theorem|lemma|def|abbrev)\s+(?:[\w.]+\.)?" + re.escape(leaf) + r"\b", src):
                missing.append(name)
    return missing


def candidate_history(repo: Path, start: str, limit: int):
    # Inspect the tips of historical pin intervals as well as the changes
    # themselves. A theorem can land after a pin change and before the next.
    seen = set()
    revs = git(repo, "log", "--first-parent", f"--max-count={limit}",
               "--format=%H", start, "--", "lean-toolchain", "lake-manifest.json").splitlines()
    for ref in [start] + [x for rev in revs for x in (rev, rev + "^1")]:
        try:
            sha = git(repo, "rev-parse", "--verify", ref + "^{commit}")
        except subprocess.CalledProcessError:
            continue
        if sha not in seen:
            seen.add(sha)
            yield sha


def root_metadata(root: Path) -> dict:
    return {"lean_toolchain": (root / "lean-toolchain").read_text().strip(),
            "mathlib_rev": manifest_pins(json.loads((root / "lake-manifest.json").read_text()))["mathlib"]}


def prepare(out: Path, meta: dict, root_meta: dict) -> None:
    out.mkdir(parents=True, exist_ok=False)
    (out / "lean-toolchain").write_text(meta["lean_toolchain"] + "\n")
    (out / "lakefile.lean").write_text(
        'import Lake\nopen Lake DSL\n\npackage taucetiProbe\n\n'
        f'require mathlib from git\n  "{meta["mathlib_url"]}" @ "{meta["mathlib_rev"]}"\n\n'
        f'require TauCeti from git\n  "{URL}" @ "{meta["tauceti_rev"]}"\n\n'
        '@[default_target]\nlean_lib Smoke\n')
    lines = [f"import {m}" for m in MODULES]
    lines += ["", "-- Verify actual exported declaration names, not just file existence."]
    lines += [f"#check {n}" for names in MODULES.values() for n in names]
    lines += ["", "#print axioms ProbabilityTheory.Kernel.exists_orthonormal_eigenbasis",
              "#print axioms LinearMap.IsSymmetric.sinThetaFrobenius_orderedEigenframe_le"]
    (out / "Smoke.lean").write_text("\n".join(lines) + "\n")
    (out / "dependency-plan.json").write_text(json.dumps(
        {**meta, "shufflemath_before": root_meta,
         "exact_compatibility": all(meta[k] == v for k, v in root_meta.items()),
         "verification": "source screen only; run Lake probe"}, indent=2) + "\n")


def verify_manifest(probe: Path) -> None:
    plan = json.loads((probe / "dependency-plan.json").read_text())
    pins = manifest_pins(json.loads((probe / "lake-manifest.json").read_text()))
    want = {**plan["upstream_dependency_pins"], "TauCeti": plan["tauceti_rev"]}
    mismatch = {k: {"expected": v, "actual": pins.get(k)} for k, v in want.items()
                if pins.get(k) != v}
    if mismatch:
        raise SystemExit("Resolved dependencies differ from reviewed pins:\n" + json.dumps(mismatch, indent=2))
    if (probe / "lean-toolchain").read_text().strip() != plan["lean_toolchain"]:
        raise SystemExit("Lean toolchain differs from reviewed pin")
    print("All reviewed dependency pins match the resolved manifest.")


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest="command", required=True)
    p = sub.add_parser("prepare")
    p.add_argument("--upstream", required=True, type=Path)
    p.add_argument("--root", type=Path, default=Path.cwd())
    p.add_argument("--rev", default=REVIEWED)
    p.add_argument("--find-exact", action="store_true")
    p.add_argument("--history-limit", type=int, default=80)
    p.add_argument("--output", required=True, type=Path)
    v = sub.add_parser("verify-manifest")
    v.add_argument("--probe", required=True, type=Path)
    args = parser.parse_args()
    if args.command == "verify-manifest":
        verify_manifest(args.probe)
        return
    root = args.root.resolve()
    out = args.output.resolve()
    if out == root or root in out.parents:
        raise SystemExit("Use a scratch probe OUTSIDE the production checkout.")
    root_meta = root_metadata(root)
    if args.find_exact:
        meta = None
        for rev in candidate_history(args.upstream, args.rev, args.history_limit):
            try:
                cand = metadata(args.upstream, rev)
            except (subprocess.CalledProcessError, ValueError, KeyError):
                continue
            if all(cand[k] == v for k, v in root_meta.items()):
                missing = source_screen(args.upstream, rev)
                if not missing:
                    meta = cand
                    break
                print(f"Exact pin candidate {rev[:12]} missing {len(missing)} source declarations/files")
        if meta is None:
            raise SystemExit("No exact compatible candidate in scanned history; this is NOT proof none exists. Prepare reviewed pin without --find-exact and assess migration.")
    else:
        meta = metadata(args.upstream, args.rev)
        missing = source_screen(args.upstream, meta["tauceti_rev"])
        if missing:
            raise SystemExit("Missing screened APIs:\n" + "\n".join(missing))
    prepare(out, meta, root_meta)
    print((out / "dependency-plan.json").read_text())
    print("Probe generated. Compile it and verify resolved pins before changing production.")


if __name__ == "__main__":
    main()
