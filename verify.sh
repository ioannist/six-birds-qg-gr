#!/usr/bin/env bash
# Single-command verifier for the Six Birds QM-GR public repository.
# Usage:
#   ./verify.sh --quick           Fast exact Python & 1,215-row Stage 4 table (~15-30s)
#   ./verify.sh --claim <ID>      Verify one theorem family in Lean 4.28.0 (strict + axioms)
#   ./verify.sh --lean            Fetch Mathlib cache & verify all 16 strict return modules (29 endpoints)
#   ./verify.sh --all             Run both --quick and --lean
#   ./verify.sh --list            List all selectable claim IDs (see verification/PAPER_CHECKS.md)
set -euo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
PYTHON="${PYTHON:-python3}"

if [ $# -eq 0 ]; then
  set -- --all
fi

case "$1" in
  --quick|--python)
    exec "$PYTHON" -I "$ROOT/scripts/public_verify/run_all_public.py" --python-only
    ;;
  --list)
    exec "$PYTHON" -I "$ROOT/scripts/public_verify/check_lean_public.py" --list
    ;;
  --claim)
    shift
    if [ $# -eq 0 ]; then
      echo "Usage: ./verify.sh --claim <ID> [extra check_lean_public.py flags]" >&2
      echo "Run './verify.sh --list' to see available claim IDs." >&2
      exit 2
    fi
    CLAIM="$1"
    shift
    exec "$PYTHON" -I "$ROOT/scripts/public_verify/check_lean_public.py" --fetch-cache --claim "$CLAIM" "$@"
    ;;
  --lean)
    shift
    exec "$PYTHON" -I "$ROOT/scripts/public_verify/check_lean_public.py" --fetch-cache "$@"
    ;;
  --all)
    shift
    "$PYTHON" -I "$ROOT/scripts/public_verify/run_all_public.py" --python-only
    exec "$PYTHON" -I "$ROOT/scripts/public_verify/check_lean_public.py" --fetch-cache "$@"
    ;;
  -h|--help)
    sed -n '2,8p' "$0" | sed 's/^# \?//'
    exit 0
    ;;
  *)
    echo "Unknown option: $1 (try --help)" >&2
    exit 2
    ;;
esac
