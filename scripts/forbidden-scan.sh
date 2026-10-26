#!/bin/sh
# Forbidden constructs (FLT's list plus debug.skipKernelTC; from 2026-10-26 also any heartbeat/recursion-depth raise:
# `maxHeartbeats`, `synthInstance.maxHeartbeats`, `maxRecDepth`, which CLAUDE.md forbids in a Solution and which the scan
# did not catch before). Exit 1 on any hit.
#   Solutions/, Definitions/, P2M/: everything below is forbidden, including `sorry`.
#   Theorems/: an OPEN target ends in `by sorry` by design (Prove2me workspace shape); everything else is forbidden.
#   intake/ is raw material to be read and rebuilt: not scanned, not built.
set -e
cd "$(dirname "$0")/.."
BASE='\baxiom\b|native_decide|decide \+native|\bunsafe\b|@\[extern|@\[implemented_by|\bpartial def\b|#eval|debug\.skipKernelTC|maxHeartbeats|maxRecDepth'
fail=0
if grep -rnE "$BASE|\bsorry\b" Solutions Definitions P2M --include='*.lean' | grep -v 'Solutions/SmokeTest.lean' ; then fail=1; fi
if grep -rnE "$BASE" Theorems --include='*.lean' ; then fail=1; fi
if [ $fail -ne 0 ]; then echo "forbidden construct found" >&2; exit 1; fi
echo "forbidden-scan: clean"
