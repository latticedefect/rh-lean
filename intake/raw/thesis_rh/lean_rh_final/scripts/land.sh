#!/bin/zsh
# land.sh — land a sealed RHClose module on the single build lane (2026-09-06, Tom's rule:
# own prints of the NEW module (done by the verifier) → commits. NO per-landing Gate print (320 #print axioms ≈ 30 min —
# Tom, 2026-09-06: "stop rebuilding the whole thing"); the full Gate runs only on Tom's word: GATE=1 scripts/land.sh …
#
# usage:  scripts/land.sh <Module> <inner_commit_msg_file> <outer_commit_msg_file> [<next_skeleton.lean to parse>]
#   <Module>  e.g. CanonicalForm  (file RHClose/<Module>.lean; Gate/umbrella/PROOF-PATH already wired by the session)
# Run from anywhere; logs go to scripts/_land/<Module>.{build,gate,parse}.out (gitignored is fine; they are receipts).
set -o pipefail
ROOT="/Users/tbids/Projects/New Physics/thesis_final/16_riemann_hypothesis/lean_rh_final"
OUTER="/Users/tbids/Projects/New Physics"
MOD="$1"; INNER_MSG="$2"; OUTER_MSG="$3"; NEXT="$4"
[ -z "$MOD" ] && { echo "usage: land.sh <Module> <inner_msg_file> <outer_msg_file> [next.lean]"; exit 1; }
cd "$ROOT" || exit 1
mkdir -p scripts/_land; LOG="scripts/_land/$MOD"
if pgrep -f "lake build|lake env lean" >/dev/null; then echo "LANE BUSY - abort"; exit 2; fi
if [ "$SKIP_BUILD" = "1" ]; then echo "=== 1. module build SKIPPED (already built this session by the verifier)"; else
echo "=== 1. module build RHClose.$MOD"
LEAN_NUM_THREADS=2 timeout 1800 lake build --old "RHClose.$MOD" > "$LOG.build.out" 2>&1; be=$?
echo "BUILD exit=$be errors=$(grep -c 'error' "$LOG.build.out") $(tail -1 "$LOG.build.out")"
[ $be -ne 0 ] && { grep -m5 error "$LOG.build.out"; exit 3; }
fi
if [ "$GATE" = "1" ]; then
echo "=== 2. FULL Gate print (only on request)"
LEAN_NUM_THREADS=2 timeout 1800 lake env lean RHClose/Gate.lean > "$LOG.gate.out" 2>&1; ge=$?
echo "GATE exit=$ge errors=$(grep -c 'error' "$LOG.gate.out") sorryAx=$(grep -c sorryAx "$LOG.gate.out") prints=$(grep -c 'depends on axioms' "$LOG.gate.out")"
[ $ge -ne 0 ] && { grep -m5 error "$LOG.gate.out"; exit 4; }
[ "$(grep -c sorryAx "$LOG.gate.out")" != "0" ] && { echo "sorryAx in Gate - abort"; grep -m5 sorryAx "$LOG.gate.out"; exit 5; }
else echo "=== 2. Gate print skipped (per-landing rule); the module's own prints were checked by the verifier"; fi
echo "=== 3. commits"
git add "RHClose/$MOD.lean" RHClose/Gate.lean RHClose.lean RHClose/PROOF-PATH.md scripts/land.sh
git commit -q -F "$INNER_MSG" && echo "INNER COMMIT $(git log --format=%h -1)"
cd "$OUTER" && git add thesis_final/16_riemann_hypothesis/proof.md && git commit -q -F "$OUTER_MSG" && echo "OUTER COMMIT $(git log --format=%h -1)"
cd "$ROOT"
if [ -n "$NEXT" ]; then
  echo "=== 4. parse $NEXT"
  LEAN_NUM_THREADS=2 timeout 900 lake env lean "$NEXT" > "$LOG.parse.out" 2>&1; pe=$?
  grep -v 'declaration uses `sorry`' "$LOG.parse.out" | head -20
  echo "PARSE exit=$pe errors=$(grep -c 'error' "$LOG.parse.out")"
fi
echo "LANDING DONE"
