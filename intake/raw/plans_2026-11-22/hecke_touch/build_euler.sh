#!/bin/sh
# Builds the chain through TwistedPsi's dependencies (build_twisted.sh: ExplicitPull, ZeroSq, SmoothedPsi, GRHWire, PsiOne),
# compiles ZeroDist.lean and IntegralConv.lean to oleans (RH_ZeroDist, RH_IntegralConv) in .lake/hecke_touch_scratch/, then
# elaborates EulerLog.lean with `#print axioms` appended. Outputs: ZeroDist.out, IntegralConv.out, EulerLog.out.
# Usage (repository root): sh intake/raw/plans_2026-11-22/hecke_touch/build_euler.sh
cd "$(dirname "$0")/../../../.."
H=intake/raw/plans_2026-11-22/hecke_touch
B=.lake/hecke_touch_scratch
P="$PWD/$B:$PWD/.lake/alpo_topshape_scratch:\$LEAN_PATH"
sh $H/build_twisted.sh > /dev/null 2>&1
t0=$(date +%s)
for M in ZeroDist IntegralConv; do
  cp $H/$M.lean $B/RH_$M.lean
  lake env sh -c "LEAN_PATH=$P lean -DmaxHeartbeats=4000000 --root=$B -o $B/RH_$M.olean $B/RH_$M.lean" > $H/$M.out 2>&1
  echo "== RH_$M olean: exit $?"
done
{ echo "import RH_ZeroDist"; echo "#print axioms RH.ZeroDist.zsumR_recip_dist_le"; echo "#print axioms RH.ZeroDist.dirichlet_integral_bound"; } > $B/ZDAx.lean
lake env sh -c "LEAN_PATH=$P lean $B/ZDAx.lean" >> $H/ZeroDist.out 2>&1
{ echo "import RH_IntegralConv"; echo "#print axioms RH.IntegralConv.Jint_tendsto"; } > $B/ICAx.lean
lake env sh -c "LEAN_PATH=$P lean $B/ICAx.lean" >> $H/IntegralConv.out 2>&1
{ cat $H/EulerLog.lean; for n in eulerLog_eq avg_boundary_tendsto avgEulerLog_tendsto avgEulerLog_tendsto_of_everyCharacter avgEulerLog_tendsto_of_vWin_hyps; do echo "#print axioms RH.EulerLog.$n"; done; } > $B/EulerLogAxioms.lean
lake env sh -c "LEAN_PATH=$P lean -DmaxHeartbeats=4000000 $B/EulerLogAxioms.lean" > $H/EulerLog.out 2>&1
echo "== EulerLog: exit $?, $(( $(date +%s) - t0 )) s"
for f in ZeroDist IntegralConv EulerLog; do echo "--- $f.out"; cat $H/$f.out; done
