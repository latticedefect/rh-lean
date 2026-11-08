# V174 next target: original-weight arithmetic correction

After the V174 release gate passes, C8, actual denominator growth and the
per-shell inverse-n residual bound are supplied. Do not redo the completed
four/eight-square constructions, cubic finite sum or denominator/decay proofs.

Read analysis/root/WEIGHTED_NEXT_LOOKUP.json and its exact source ranges first.
This bounded reconciliation locates the actual definitions and existing
suppliers; no broad historical audit is needed when their hashes are unchanged.

First define the coefficient-weighted finite cosine gate and its correction
from literal V158.signedHistoryCoefficient and V159.e_n, on the original
Finset.Icc 2 floor_nat(X). Retain DesertTransfer.gateWeight exactly:

    w_X(n)=Λ(n)n^(-1/2)(1−log(n)/log(X)),
    coefficientGate(X,t)=Σ w_X(n) a_n cos(t log n),
    residualGate(X,t)=Σ w_X(n) e_n cos(t log n).

Handle each dependent positive-index proof from membership; any extension at
n=0 must be proved irrelevant to this unchanged finite support. Use V159's
literal coefficient identity to prove

    coefficientGate(X,t)=c_id*originalMangoldtGate(X,t)+residualGate(X,t).

Then prove ∃M≥0, ∀X≥2, ∀t:ℝ, |residualGate(X,t)|≤M using V174's single
C/n bound, the original taper in [0,1], |cos|≤1, and the exact summable
majorant C*Λ(n)n^(-3/2). Keep EVERY prime power and the floor cutoff.

Reuse the standard Mathlib ArithmeticFunction.LSeriesSummable_vonMangoldt
supplier at real part 3/2 and prove the real absolute/finite-sum bridge.
V116 OriginalMellinRH.lean:293 already wraps this supplier; inspect it rather
than redoing the summability theorem or importing its RH endpoint. V115
OriginalDeterministicTransfer.lean supplies gateWeight/nonnegativity and generic
finite estimates; those generic amplitude hypotheses are not automatically
satisfied by this coefficient correction. V115 ActualGate.lean defines the
literal originalMangoldtGate. V122's dyadic correction is a different object.

The complete mixed F_n/U/off-profile eta specification is still paper in V131
screen/SCREEN.md and V132 discovery/DISCOVERY.md. V158 HistoryMaps gives actual
JointHistory/originalMap/insertedMap/returnMap for its later formalization.
Do not identify this new coefficient gate with the full mixed reader without
proving the actual identity and the remaining eta estimate.

Keep c_id symbolic until its value/sign/nonzero statement is separately proved.
Any later oriented comparison must use the proved sign; if c_id<0, upper
control of G requires lower control of the corresponding reader. A bounded
arithmetic correction alone supplies no independent reader bound or RH.

Original-weight correction, full reader calibration/height remainder and the
three RH duties are separate: uniform transfer, independent signed bound,
exact moving-height implication. All completed claims require intended-object
Lean, default-limit fresh builds, standard transitive axioms and independent
review. Preserve original height, weights, signs, branch/ and frozen releases.
