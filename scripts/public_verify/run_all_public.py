#!/usr/bin/env python3
"""Run all public verification checks (exact Python + Stage 4 table + strict Lean 4.28.0)."""
import argparse
import subprocess
import sys
from pathlib import Path

EXACT_SCRIPTS = [
    "physics_atlas/stage4_verdict/check_rows.py",
    "scripts/public_verify/ext_robust_parent.py",
    "scripts/public_verify/ext_crossed_apparatus.py",
    "scripts/public_verify/ext_intervention_adequacy.py",
    "scripts/public_verify/ext_frame_transfer.py",
    "scripts/public_verify/ext_calibrated_regions.py",
    "scripts/public_verify/dynamics_controls.py",
    "scripts/public_verify/switch_controls.py",
    "scripts/public_verify/exact_feedback_score.py",
    "scripts/public_verify/exact_stage4_witness.py",
]


def main() -> int:
    ap = argparse.ArgumentParser(description="Run public verification suite for SixBirdsQGGR.")
    ap.add_argument("--python-only", action="store_true", help="Run only exact Python and Stage 4 table checks.")
    ap.add_argument("--lean-only", action="store_true", help="Run only strict Lean 4.28.0 build and axiom probe.")
    ap.add_argument("--no-lean-build", action="store_true", help="Pass --no-build to check_lean_public.py.")
    ap.add_argument("--include-diagnostics", action="store_true", help="Also build diagnostic/F05 Lean modules.")
    args = ap.parse_args()

    repo_root = Path(__file__).resolve().parents[2]
    if not args.lean_only:
        for rel in EXACT_SCRIPTS:
            print(f"=== Running {rel} ===")
            subprocess.run([sys.executable, "-I", str(repo_root / rel)], cwd=repo_root, check=True)
        print(f"=== Exact Python & Stage 4 table checks: {len(EXACT_SCRIPTS)}/{len(EXACT_SCRIPTS)} PASS ===")

    if not args.python_only:
        cmd = [sys.executable, "-I", str(repo_root / "scripts/public_verify/check_lean_public.py")]
        if args.no_lean_build:
            cmd.append("--no-build")
        if args.include_diagnostics:
            cmd.append("--include-diagnostics")
        subprocess.run(cmd, cwd=repo_root, check=True)

    print("ALL PUBLIC CHECKS PASSED.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
