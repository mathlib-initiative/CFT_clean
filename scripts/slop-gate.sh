#!/usr/bin/env bash
# The SLOP gate. Replaces scripts/port-gate.sh for the slop-port swarm (integration branch slop/cft).
# Edison's binding standard for THIS track (2026-10): REAL proofs only — zero sorry/admit/stop/sorryAx/axiom —
# but NO cleanup. Unlimited set_option/erw/change/maxHeartbeats, no seam check, no sigdiff, no self-tests.
# ONLY acceptance: (1) whole tree provably hole-free, (2) it builds. Exit 0 = mergeable, 1 = not.
set -uo pipefail
cd "$(dirname "$0")/.."

# (1) HARD GATE: census FIRST — pure source scan, sub-second, fail fast before any build.
CENSUS="$(python3 scripts/sorry_check.py --list | tail -1)"
if [[ "$CENSUS" != "total 0 sorries, 0 axioms" ]]; then
  echo "SLOP GATE FAIL: census is \"$CENSUS\" (must be \"total 0 sorries, 0 axioms\")"
  python3 scripts/sorry_check.py --list | grep -vE '^total ' | head -40
  exit 1
fi
echo "== census OK: $CENSUS"

# (2) Build fully green. lakefile defaultTargets=["CFT"], globs=["CFT.+"] → whole present tree, incremental.
LOG=.lake/slop-gate-build.log
lake build >"$LOG" 2>&1
if ! grep -q "Build completed successfully" "$LOG"; then
  echo "SLOP GATE FAIL: build not green"
  grep -E "^error" "$LOG" | head -40
  exit 1
fi
echo "== build OK: $(tail -1 "$LOG")"
echo "SLOP GATE PASS"
