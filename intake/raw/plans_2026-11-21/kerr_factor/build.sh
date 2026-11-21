#!/bin/sh
# Elaborates KerrFactor.lean with `#print axioms` appended, against Bootstrap as scripts/intake_graph.py compiles it into
# .lake/intake_build/. Output: KerrFactor.out. Usage (repository root): sh intake/raw/plans_2026-11-21/kerr_factor/build.sh
cd "$(dirname "$0")/../../../.."
D=intake/raw/plans_2026-11-21/kerr_factor
mkdir -p .lake/kerr_factor_scratch
{ cat $D/KerrFactor.lean; for n in prime_sits_at_half horizons_circle horizons_norm_product euler_factor_normSq euler_factor_ge; do echo "#print axioms RH.KerrFactor.$n"; done; } > .lake/kerr_factor_scratch/KerrFactorAxioms.lean
t0=$(date +%s)
lake env sh -c "LEAN_PATH=\$LEAN_PATH:$PWD/.lake/intake_build lean .lake/kerr_factor_scratch/KerrFactorAxioms.lean" > $D/KerrFactor.out 2>&1
echo "== KerrFactor: exit $?, $(grep -c 'error' $D/KerrFactor.out) error lines, $(( $(date +%s) - t0 )) s"
cat $D/KerrFactor.out
