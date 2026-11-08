#!/bin/sh
# Compile the band port at the pin, in dependency order, into .lake/band_port_scratch (gitignored). Stops at the first failure.
# Run from the repository root: sh intake/raw/plans_2026-11-08/level_three/band_port/build.sh [first-module]
R=intake/raw/plans_2026-11-08/level_three/band_port
O=.lake/band_port_scratch
mkdir -p $O/RiemannHypothesis
start=${1:-WeilForm}; go=0
for m in WeilForm TaylorTails ArchKernel ArchIntegrability Collapse ExplicitFormulaWindows Assembly TheSwing TowerLimitClosed StabilityBand WindowL2 FiniteCertificate MatrixBlock; do
  [ "$m" = "$start" ] && go=1
  [ $go = 1 ] || continue
  out=$(lake env sh -c "LEAN_PATH=\$LEAN_PATH:$PWD/$O lean -R $R -o $O/RiemannHypothesis/$m.olean $R/RiemannHypothesis/$m.lean" 2>&1)
  errs=$(printf '%s\n' "$out" | grep -c "error")
  echo "== $m: $errs error lines"
  if [ "$errs" != "0" ]; then printf '%s\n' "$out" | grep -A6 "error" | head -60; exit 1; fi
done
echo "ALL OK"
