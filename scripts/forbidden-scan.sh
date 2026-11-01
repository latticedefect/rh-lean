#!/bin/sh
# Forbidden constructs (FLT's list plus debug.skipKernelTC). Heartbeat / recursion-depth options (`maxHeartbeats`,
# `synthInstance.maxHeartbeats`, `maxRecDepth`) were scanned from 2026-10-26 and are allowed again from 2026-11-01
# (Tom: "the heartbeat its not a reason not to import compiling work"); the kernel still checks every proof. Exit 1 on any hit.
#   Solutions/, Definitions/, P2M/: everything below is forbidden, including `sorry`.
#   Theorems/: an OPEN target ends in `by sorry` by design (Prove2me workspace shape); everything else is forbidden.
#   intake/ is raw material to be read and rebuilt: not scanned, not built.
set -e
cd "$(dirname "$0")/.."
BASE='\baxiom\b|native_decide|decide \+native|\bunsafe\b|@\[extern|@\[implemented_by|\bpartial def\b|#eval|debug\.skipKernelTC'
fail=0
if grep -rnE "$BASE|\bsorry\b" Solutions Definitions P2M Vendor --include='*.lean' | grep -v 'Solutions/SmokeTest.lean' ; then fail=1; fi
if grep -rnE "$BASE" Theorems --include='*.lean' ; then fail=1; fi
if [ $fail -ne 0 ]; then echo "forbidden construct found" >&2; exit 1; fi
echo "forbidden-scan: clean"
