#!/usr/bin/env python3
"""Standalone public Lean 4.28.0 verifier for SixBirdsQGGR.

Builds and verifies all 16 strict return modules (5 additive extension + 11
passed Stage 2-4 and Continuum completion modules covering 112 compiled strict
modules) under `-DwarningAsError=true` and runs a literal `#print axioms` probe
verifying that all 29 audited endpoints depend ONLY on Lean's three standard
axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`.

Supports fast per-claim verification (`--claim R1`, `--claim stage4`, etc.)
matching `verification/PAPER_CHECKS.md`, automatic Mathlib cache fetching
(`--fetch-cache`), and optional diagnostic/F05 CoherentJournal verification
(`--include-diagnostics`).

Zero dependency on private directories or proof-tree registries.
"""
import argparse
import re
import subprocess
import sys
import tempfile
from pathlib import Path

STANDARD_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}

# Map each selectable paper claim ID to (description, return_modules, audited_endpoints)
CLAIMS: dict[str, tuple[str, list[str], list[str]]] = {
    "R1": (
        "Sec. 4.1-4.2: Robust parent-factorization exclusions & tight 13/50 Lipschitz bound",
        ["SixBirdsQGGR.Completion.ExtRobustReturn"],
        [
            "SixBirdsQGGR.Completion.Ext.robust_parent_exclusion",
            "SixBirdsQGGR.Completion.Ext.robust_parent_return",
        ],
    ),
    "R2": (
        "Sec. 4.3-4.4: Unified crossed-preparation apparatus & locked-mediator unclassified twin",
        ["SixBirdsQGGR.Completion.ExtCrossedReturn"],
        [
            "SixBirdsQGGR.Completion.Ext.crossed_apparatus",
            "SixBirdsQGGR.Completion.Ext.crossed_apparatus_return",
        ],
    ),
    "R3": (
        "Sec. 5.1-5.2: Non-circular interventional adequacy & calibrated error <= alpha",
        ["SixBirdsQGGR.Completion.ExtInterventionReturn"],
        [
            "SixBirdsQGGR.Completion.Ext.intervention_adequacy",
            "SixBirdsQGGR.Completion.Ext.intervention_return",
        ],
    ),
    "R4": (
        "Sec. 5.3-5.4: Operational frame transfer, non-transfer counterexamples & margin survival",
        ["SixBirdsQGGR.Completion.ExtFrameReturn"],
        [
            "SixBirdsQGGR.Completion.Ext.operational_frame_transfer",
            "SixBirdsQGGR.Completion.Ext.operational_frame_return",
        ],
    ),
    "R5": (
        "Sec. 6: Prospective calibrated exclusion regions (BMV, temporal CHSH, two-frequency CQ noise)",
        ["SixBirdsQGGR.Completion.ExtExperimentReturn"],
        [
            "SixBirdsQGGR.Completion.Ext.calibrated_exclusion_regions",
            "SixBirdsQGGR.Completion.Ext.experiment_return",
        ],
    ),
    "d2": (
        "Sec. 7 / App. A.7: D2 QFT field comparator control (N = (sqrt(3)-1)/4)",
        ["SixBirdsQGGR.Completion.CheckedFieldControl"],
        [
            "SixBirdsQGGR.Completion.CheckedField.qft_control",
            "SixBirdsQGGR.Completion.CheckedField.both_deliveries",
        ],
    ),
    "stage4-rows": (
        "Sec. 3.1: Earned 1,215-row Stage 4 admission & realization equivalence",
        ["SixBirdsQGGR.Completion.EarnedRows"],
        [
            "SixBirdsQGGR.Completion.Earned.full_row_return",
            "SixBirdsQGGR.Completion.Earned.realization_equivalence",
        ],
    ),
    "stage4-census": (
        "Sec. 3.1 Table 1: Ordered underdetermination census",
        ["SixBirdsQGGR.Completion.PrimaryReasons"],
        ["SixBirdsQGGR.Completion.Reasons.ordered_census"],
    ),
    "stage4-acq": (
        "Sec. 3.2: Finite-shot measurement acquisition & classified assay coverage",
        [
            "SixBirdsQGGR.Completion.NativeInterval",
            "SixBirdsQGGR.Completion.TemporalInterval",
            "SixBirdsQGGR.Completion.CheckedAssayCoverage",
        ],
        [
            "SixBirdsQGGR.Completion.Tomography.uniform_sampling",
            "SixBirdsQGGR.Completion.Parity.joint_sampling",
            "SixBirdsQGGR.Completion.Assay.joint_acquisition",
            "SixBirdsQGGR.Completion.Assay.classified_acquisition",
        ],
    ),
    "stage4-floor": (
        "Sec. 3.2: Passive record-only minimax 1/2 join-decision floor",
        ["SixBirdsQGGR.Completion.OrderPairedReturn"],
        ["SixBirdsQGGR.Completion.Assay.Capability.same_record"],
    ),
    "stage4-grav": (
        "Sec. 4.2: Buffered gravitational transport headline",
        ["SixBirdsQGGR.Completion.TransportHeadline"],
        ["SixBirdsQGGR.Completion.Gravity.buffered_headline"],
    ),
    "stage4-int": (
        "Sec. 3 & 4.2: Integrated Stage 4 settlement return & buffered gate",
        ["SixBirdsQGGR.Completion.Stage4BufferedReturn"],
        [
            "SixBirdsQGGR.Completion.Stage4.buffered_headline_assay",
            "SixBirdsQGGR.Completion.Stage4.buffered_coverage",
            "SixBirdsQGGR.Completion.Stage4.stage4_buffered_return",
            "SixBirdsQGGR.Completion.Stage4.stage4_no_question_settlement_integrated",
            "SixBirdsQGGR.Completion.Stage4.bufferedGateDelivery",
        ],
    ),
    "continuum-bh": (
        "Sec. 7 / App. A.8: C2 three black-hole families joint convergence",
        ["SixBirdsQGGR.Completion.FamilyJoint"],
        ["SixBirdsQGGR.Continuum.C2Spherical.family_joint"],
    ),
    "continuum-rad": (
        "Sec. 7 / App. A.8: C4 prepared curved radiation FLRW Einstein return (Lambda = 0)",
        ["SixBirdsQGGR.Completion.RadiationGlobal"],
        [
            "SixBirdsQGGR.Continuum.Radiation.prepared",
            "SixBirdsQGGR.Continuum.Radiation.global_return",
        ],
    ),
}

CLAIM_GROUPS: dict[str, list[str]] = {
    "extension": ["R1", "R2", "R3", "R4", "R5"],
    "stage4": ["stage4-rows", "stage4-census", "stage4-acq", "stage4-floor", "stage4-grav", "stage4-int"],
    "continuum": ["continuum-bh", "continuum-rad"],
}

EXTENSION_MODULES = [m for cid in CLAIM_GROUPS["extension"] for m in CLAIMS[cid][1]]
COMPLETION_MODULES = [
    m
    for cid in ["d2"] + CLAIM_GROUPS["stage4"] + CLAIM_GROUPS["continuum"]
    for m in CLAIMS[cid][1]
]
AUDITED_ENDPOINTS = [d for _, _, decls in CLAIMS.values() for d in decls]

DIAGNOSTIC_MODULES = [
    "SixBirdsQGGR.Verdict.Diagnostics.AdmissionTest",
    "SixBirdsQGGR.Verdict.Diagnostics.BackgroundTest",
    "SixBirdsQGGR.Verdict.CoherentJournal.CoherentJournalBoundedTT",
    "SixBirdsQGGR.Verdict.CoherentJournal.CoherentJournalSeparableSensitivity",
]


def resolve_selection(claim_args: list[str] | None) -> tuple[list[str], list[str]]:
    if not claim_args:
        return list(EXTENSION_MODULES + COMPLETION_MODULES), list(AUDITED_ENDPOINTS)
    mods: list[str] = []
    decls: list[str] = []
    for raw in claim_args:
        cids = CLAIM_GROUPS.get(raw, [raw])
        for cid in cids:
            if cid not in CLAIMS:
                valid = ", ".join(list(CLAIMS) + list(CLAIM_GROUPS))
                raise SystemExit(f"Unknown claim ID {cid!r}. Valid IDs: {valid}")
            for m in CLAIMS[cid][1]:
                if m not in mods:
                    mods.append(m)
            for d in CLAIMS[cid][2]:
                if d not in decls:
                    decls.append(d)
    return mods, decls


def parse_axioms(output: str, expected_decls: list[str]) -> dict[str, set[str]]:
    found: dict[str, set[str]] = {}
    for m in re.finditer(r"'([^']+)'\s+depends on axioms:\s*\[([^\]]*)\]", output, re.DOTALL):
        decl = m.group(1)
        axs = {a.strip() for a in m.group(2).split(",") if a.strip()}
        found[decl] = axs
    for m0 in re.finditer(r"'([^']+)'\s+does not depend on any axioms", output):
        found[m0.group(1)] = set()
    missing = [d for d in expected_decls if d not in found]
    if missing:
        raise RuntimeError(f"Missing #print axioms output for {len(missing)} endpoints: {missing[:5]}")
    bad = {d: sorted(axs - STANDARD_AXIOMS) for d, axs in found.items() if not axs.issubset(STANDARD_AXIOMS)}
    if bad:
        raise RuntimeError(f"Non-standard axioms detected: {bad}")
    return found


def maybe_fetch_mathlib_cache(lean_dir: Path) -> None:
    sentinel = lean_dir / ".lake/packages/mathlib/.lake/build/lib/lean/Mathlib.olean"
    if sentinel.is_file():
        return
    print("[lean] Fetching prebuilt Mathlib cache (`lake exe cache get`)...")
    subprocess.run(["lake", "exe", "cache", "get"], cwd=lean_dir, check=True)


def main() -> int:
    ap = argparse.ArgumentParser(description="Verify public Lean 4.28.0 strict modules and axioms.")
    ap.add_argument("--list", action="store_true", help="List selectable claim IDs and exit.")
    ap.add_argument("--claim", action="append", help="Verify only the named claim ID or group (repeatable).")
    ap.add_argument("--fetch-cache", action="store_true", help="Run `lake exe cache get` if Mathlib cache is absent.")
    ap.add_argument("--no-build", action="store_true", help="Skip `lake build` and run strict/axiom checks on existing .olean files.")
    ap.add_argument("--include-diagnostics", action="store_true", help="Also build ported AdmissionTest, BackgroundTest, and F05 CoherentJournal modules.")
    args = ap.parse_args()

    if args.list:
        print("Selectable claim IDs (use with --claim <ID> or ./verify.sh --claim <ID>):")
        for cid, (desc, mods, decls) in CLAIMS.items():
            print(f"  {cid:14s}  ({len(mods)} mod, {len(decls)} decl)  {desc}")
        print("\nConvenience groups:")
        for grp, members in CLAIM_GROUPS.items():
            print(f"  {grp:14s}  -> {', '.join(members)}")
        return 0

    repo_root = Path(__file__).resolve().parents[2]
    lean_dir = repo_root / "lean"
    if not (lean_dir / "lakefile.toml").exists():
        raise FileNotFoundError(f"Expected Lean project at {lean_dir}")

    modules, endpoints = resolve_selection(args.claim)

    if args.fetch_cache and not args.no_build:
        maybe_fetch_mathlib_cache(lean_dir)

    if not args.no_build:
        cmd = ["lake", "build"] + modules
        print(f"[lean] Building dependency closures for {len(modules)} strict return module(s)...")
        subprocess.run(cmd, cwd=lean_dir, check=True)
        if args.include_diagnostics:
            print(f"[lean] Building {len(DIAGNOSTIC_MODULES)} diagnostic/F05 modules...")
            subprocess.run(["lake", "build"] + DIAGNOSTIC_MODULES, cwd=lean_dir, check=True)

    # Enforce -DwarningAsError=true directly on every selected return module
    print(f"[lean] Checking {len(modules)} return module(s) under -DwarningAsError=true...")
    for idx, m in enumerate(modules, 1):
        mod_path = lean_dir / (m.replace(".", "/") + ".lean")
        res_m = subprocess.run(
            ["lake", "env", "lean", "-DwarningAsError=true", str(mod_path)],
            cwd=lean_dir,
            text=True,
            capture_output=True,
            check=False,
        )
        if res_m.returncode != 0:
            sys.stderr.write(res_m.stdout)
            sys.stderr.write(res_m.stderr)
            raise RuntimeError(f"Strict check (-DwarningAsError=true) failed on {m}")
        print(f"[lean]   OK ({idx}/{len(modules)}) {m}")

    probe_lines = [f"import {m}" for m in modules]
    probe_lines.append("")
    probe_lines.extend(f"#print axioms {d}" for d in endpoints)
    probe_src = "\n".join(probe_lines) + "\n"

    with tempfile.TemporaryDirectory() as td:
        probe_file = Path(td) / "PublicAxiomProbe.lean"
        probe_file.write_text(probe_src, encoding="utf-8")
        print(f"[lean] Running strict #print axioms probe on {len(endpoints)} endpoint(s)...")
        res = subprocess.run(
            ["lake", "env", "lean", "-DwarningAsError=true", str(probe_file)],
            cwd=lean_dir,
            text=True,
            capture_output=True,
            check=False,
        )
        if res.returncode != 0:
            sys.stderr.write(res.stdout)
            sys.stderr.write(res.stderr)
            raise RuntimeError(f"Strict axiom probe failed with exit code {res.returncode}")
        found = parse_axioms(res.stdout, endpoints)

    print(f"[lean] PASS: {len(found)}/{len(endpoints)} audited endpoints verified under standard axioms only ({sorted(STANDARD_AXIOMS)}).")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
