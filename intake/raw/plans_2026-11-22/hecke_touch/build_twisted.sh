#!/bin/sh
# Builds the chain through GRHWire (build_grhwire.sh), compiles GRHWire.lean and PsiOne.lean to oleans (RH_GRHWire,
# RH_PsiOne) in .lake/hecke_touch_scratch/, then elaborates TwistedPsi.lean with `#print axioms` appended.
# Outputs: PsiOne.out, TwistedPsi.out. Usage (repository root): sh intake/raw/plans_2026-11-22/hecke_touch/build_twisted.sh
cd "$(dirname "$0")/../../../.."
H=intake/raw/plans_2026-11-22/hecke_touch
B=.lake/hecke_touch_scratch
P="$PWD/$B:$PWD/.lake/alpo_topshape_scratch:\$LEAN_PATH"
sh $H/build_grhwire.sh > /dev/null 2>&1
t0=$(date +%s)
for M in GRHWire PsiOne; do
  cp $H/$M.lean $B/RH_$M.lean
  lake env sh -c "LEAN_PATH=$P lean -DmaxHeartbeats=4000000 --root=$B -o $B/RH_$M.olean $B/RH_$M.lean" > $B/$M.log 2>&1
  echo "== RH_$M olean: exit $?"
done
cp $B/PsiOne.log $H/PsiOne.out
{ echo "import RH_PsiOne"; echo "#print axioms RH.PsiOne.psiOne_bound"; } > $B/PsiOneAxioms.lean
lake env sh -c "LEAN_PATH=$P lean $B/PsiOneAxioms.lean" >> $H/PsiOne.out 2>&1
{ cat $H/TwistedPsi.lean; for n in psi0t_eq inner_bound avgPsiT_bound avgPsiT_littleO avgPsiT_littleO_of_everyCharacter avgPsiT_littleO_of_vWin_hyps; do echo "#print axioms RH.TwistedPsi.$n"; done; } > $B/TwistedPsiAxioms.lean
lake env sh -c "LEAN_PATH=$P lean -DmaxHeartbeats=4000000 $B/TwistedPsiAxioms.lean" > $H/TwistedPsi.out 2>&1
echo "== TwistedPsi: exit $?, $(( $(date +%s) - t0 )) s"
echo "--- PsiOne.out"; cat $H/PsiOne.out; echo "--- TwistedPsi.out"; cat $H/TwistedPsi.out
