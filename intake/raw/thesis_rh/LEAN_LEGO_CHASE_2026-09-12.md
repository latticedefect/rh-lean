# Lean Lego Chase — spectral-triple/Pólya route

**Audit date:** 2026-09-12  
**Scope:** the RH-native spectral-triple/Pólya route, excluding Deligne and the
Satake-circle certificate as proof inputs.

## Outcome

The structural pieces really do assemble in Lean.  The exact assembled
statement is now:

\[
  W_x(\Phi f)=\mathcal D_\Phi(f)-\frac18\operatorname{Var}_\nu(f),
  \qquad
  \frac18\operatorname{Var}_\nu(f)\leq \mathcal D_\Phi(f)
  \quad\Longleftrightarrow\quad RH,
\]

where

\[
  d\nu(w)=4\cosh(w/2)\Phi(w)\,dw,
  \qquad
  \mathcal D_\Phi=mathcal D_{\rm Levy}+\mathcal D_{\rm prime}.
\]

This has been packaged in `lean_rh_final/RHClose/PolyaSpectralGap.lean`.
The package is an exact composition theorem, not a proof of the sharp
inequality.  The remaining unmatched socket is precisely the global sharp
`1/8` form inequality (or an independently proved theorem strong enough to
imply it).  Since that inequality is proved equivalent to RH, it cannot be
treated as a routine final adapter.

## Exact Lean chain

1. The weighted jump integrand is already defined and its algebraic square
   identity is proved in
   `lean_rh_final/RHClose/WeightedJumpIdentity.lean:41-45`.

2. The full Dirichlet form is the sum of the infinite Levy and prime energies:
   `polyaWeightedEnergy` is defined in
   `lean_rh_final/RHClose/PolyaWeightedIdentity.lean:34-37`.

3. The infinite weighted Weil identity is proved on every compact window:
   `lean_rh_final/RHClose/PolyaWeightedIdentity.lean:52-60` gives
   `weilForm = polyaWeightedEnergy - (1/8) * polyaVarianceCorrection`.

4. The density and measure are not placeholders.  They are defined at
   `lean_rh_final/RHClose/PolyaProbability.lean:23-30`, and total mass one is
   proved at `lean_rh_final/RHClose/PolyaProbability.lean:114-118`.

5. The correction is exactly the variance under that probability measure:
   `lean_rh_final/RHClose/PolyaProbability.lean:190-200`.

6. The new composition theorem rewrites the Weil form directly as energy minus
   variance at `lean_rh_final/RHClose/PolyaSpectralGap.lean:25-31`.

7. The sharp probability-form spectral gap is stated at
   `lean_rh_final/RHClose/PolyaSpectralGap.lean:33-36`.  It is proved exactly
   equivalent to the earlier algebraic `PolyaGap` at lines 38-46, and exactly
   equivalent to RH at lines 48-52.

8. The earlier endpoint independently identifies `PolyaGap` with RH in
   `lean_rh_final/RHClose/PolyaWeightedIdentity.lean:100-115`.

Thus the spectral-triple contribution is mathematically precise: it converts
RH into a sharp Poincaré/spectral-gap problem for the explicit Pólya jump form.
It is an RH-only route; no finite Ramanujan bound enters this chain.

### Golden-prime normalization of the constant

The existing Chapter 5 brick is more specific than an edge normalization. A
two-dimensional golden block has characteristic polynomial `T^2+T-1`, hence
orbit trace `-1`. Its Hashimoto orbit-trace phase is

\[
  \cos^2\theta_q=\frac{\operatorname{Tr}(a_q)^2}{4q};
  \qquad
  \cos^2\theta_2=\frac{(-1)^2}{4\cdot2}=\frac18.
\]

The canonical source states the formula and EM row at
`05_brandt_hamiltonian/chapter.md:1465-1475`, and the electron-anchor,
level-independence, and orbit-trace/eigenangle distinction at lines 1599-1621.
The exact computation is in
`05_brandt_hamiltonian/sage/29_electron_anchor_is_the_hashimoto_phase.sage`:
lines 34-57 build the orbit blocks, lines 83-103 census the golden levels, and
lines 105-152 show that the rational `1/8` belongs to the orbit trace rather
than either individual Satake eigenangle.

`lean_rh_final/RHClose/GoldenEighth.lean:52-72` now proves this directly from
the two roots of `T^2+T-1` using the already-clean Vieta theorem. No Deligne,
Ramanujan-disc, or critical-circle premise occurs.

The stronger point is now explicit rather than left in prose. The resonance
family is indexed by the level prime `p`, while the phase uses the fixed Hecke
prime `q=2`. `GoldenOrbitFamily` (`GoldenEighth.lean:70-103`) adds a dependent
orbit-copy index, so multiplicity-two and multiplicity-three levels are not
collapsed into a single trace. Its theorem
`GoldenOrbitFamily.orbitTraceCosSq_eq_eighth` gives `1/8` at every indexed
level and every orbit copy. Receipts 129–131 compute 28 resonance levels
through 3600 under the exact condition
`T²+T−1 ∣ charpoly(B₂(p))`; the universal Lean implication is algebraic once
that factor witness is supplied. This is distinct from receipts 327/334's
later, broader use of “golden prime” for `(5/p)=-1`. It is also only the
fixed-`q=2` anchor across the level family—not receipt 335's moving wave from
`q` to `p`.

Receipt 321 supplies a second exact route. The level prime `p` and Hecke prime
`q` are different variables. The golden window `q^2 - 3q + 1 < 0`, equivalently
`φ^(-2) < q < φ^2`, contains the unique prime `q=2`
(`sage/321_p_q_phi_the_golden_window.sage:26-31,144-173`) and gives the exact
squared scales `4q=8`, `(q+1)^2=9`, and `5q=10` at lines 175-183.

The same Lean module proves

```text
orbitTraceCosSq(-1,2) = inverseEdgeSquare(2) = 1/8
```

and packages both presentations through `goldenPhaseGap_iff_goldenEdgeGap`,
`goldenPhaseGap_iff_sharpGap`, and `goldenPhaseGap_iff_rh`. More directly,
`GoldenOrbitGap a b` inserts the trace of a pair of roots into the Pólya
inequality itself, and `goldenOrbitGap_iff_rh` proves the resulting all-window
statement equivalent to RH (`GoldenEighth.lean:167-184`). `GoldenFamilyGap`
then quantifies the same inequality over every level and every orbit copy;
`goldenFamilyGap_iff_sharpGap` and `goldenFamilyGap_iff_rh`
(`GoldenEighth.lean:186-212`) make the whole-family connection. Every theorem
prints only the standard Lean axiom trio. Thus the golden tower, its orbit
traces, and the Pólya coefficient are one exact constant in Lean; this is not
an inferred numerical resemblance. The equivalence still does not prove the
gap itself.

The modules are connected to the library surface, not left as verification
prototypes: `lean_rh_final/RHClose.lean:59-61` imports
`RHClose.PolyaSpectralGap`, `RHClose.GoldenEighth`, and the moving-pencil module
described next.

This normalization survives receipt 326's correction. The proposed smaller
bound `(log 2)^2/8` from receipt 324 does not: conversion to zeta's coordinate
forces the strip back to width `1/2`, giving exactly `1/8` and zero gain
(`sage/326_pencil_strip_coordinate_check.sage:14-27,102-145`). Thus the golden
arithmetic selects the right constant and the right Hecke operator twice over.
Equality of coefficients still does not by itself identify the finite Brandt
quadratic form with the all-window Pólya quadratic form.

### The September 11 moving pencil: `q -> p`

Receipt 335 must be read as two precise constructions, not as another fixed
`q=2` family statement. At a fixed level prime `p`, the good-prime Hecke wave
terminates at

```text
B_p(p) = W_p,
```

so the `q=p` operator is the Fricke involution. The good-prime quadratic
recursion no longer applies there: the level Euler denominator is degree one,
`1-eps*u`, with `a_p=eps` (`sage/335_involute_q_to_p.sage:4-13,81-128`).

The receipt's second construction keeps the eigenvalues of `B_2(p)` while
replacing the quadratic pencil's norm `2` by the level prime `p`:

```text
1 - lambda*u + p*u^2.
```

The general level bound `lambda²<=4p` puts its roots on
`|u|=1/sqrt(p)`. A nontrivial `B_2` eigenvalue enters from
`lambda²<=8<=4p`; the exceptional photon `lambda=3` is a separate direct case,
using `9<=4p` for `p>=3`. Under `u=p^(-s)` the photon roots have
`Re s=1/2` (`sage/335_involute_q_to_p.sage:15-34,130-169`). The receipt itself
also proves the category boundary: finite reciprocal local products have poles
at those roots and no global zeta zeros (`sage/335_involute_q_to_p.sage:171-198`).

`lean_rh_final/RHClose/InvoluteQToP.lean:31-69` now types the moving endpoint as
an `InvolutedHeckeTower`: `T p=W`, `W²=1`, `W` commutes with the wave, and `W`
fixes the photon. Lines 71-90 type the degree-one level factor. Lines 92-163
prove the general doubled-pencil circle theorem, the nontrivial fixed-`q=2`
corollary, and the separate photon critical-line theorem. All print only Lean's
standard axiom trio.

This formalizes yesterday's local pencil and the correct `q -> p` endpoint. It
does not yet instantiate the complete Brandt tower at every golden level or
prove that its moving finite forms converge/intertwine with the global Pólya
form. That is the remaining finite-to-infinite transfer below.

### Legacy Wick shortcut excluded

`ClassicalRH/WickFunctionalEquation.lean` contains useful clean algebra—most
importantly `orbit_a_vieta` at lines 53-67—but its advertised RH endpoint is
not an independent close. The declaration `weil_positivity_implies_rh` is an
explicit axiom at lines 101-122, and its third premise is already a
critical-circle hypothesis at lines 118-120. The theorem
`riemann_hypothesis_from_wick` at lines 124-133 consumes that axiom. None of
those declarations is used to claim the global result here; only the clean
Vieta lemma is used, as confirmed by the standard-trio axiom print for
`goldenOrbitTraceCosSq_eq_eighth`.

## What the nearby Lean bricks do—and do not do

### Normal contraction

The full energy satisfies the Markov normal-contraction inequality at
`lean_rh_final/RHClose/PolyaContraction.lean:200-209`.  This is the correct
Dirichlet-form property.  It does not imply the sharp Poincaré constant:
contraction lowers energy, while the required theorem compares energy with
variance for every mean-zero direction.

### Prime-tail asymptotics

For each fixed compact profile, the normalized finite moving prime rate tends
to half its compact pole moment
(`lean_rh_final/RHClose/PolyaMovingRate.lean:87-104`).  The file explicitly
states that it proves neither an infinite prime sum nor a spectral estimate
(`lean_rh_final/RHClose/PolyaMovingRate.lean:3-9`).  This is a one-profile tail
asymptotic, not the uniform two-point quadratic-form inequality needed for the
gap.

### Pointwise kernel shortcut

The tempting folded pointwise domination is not the missing proof: an exact
interior counterexample is proved in
`lean_rh_final/RHClose/PolyaKernelComparisonObstruction.lean:97-114`.  This
rules out that shortcut only; it does not refute the integrated gap.

### Width induction

The existing width machinery is already fully connected.  `StepClosure c` is
the exact all-rungs flank/cross-term input at
`lean_rh_final/RiemannHypothesis/TheClose.lean:112-118`, and it yields global
stability at lines 120-133.  Consequently, proving `StepClosure` would close
RH through a second exact consumer.  No theorem found in the Pólya contraction
or moving-rate modules supplies its two rungwise estimates.

### Generic tower limit

The limit logic is already finished: a pointwise limit of nonnegative finite
forms yields stability in
`lean_rh_final/RiemannHypothesis/TowerLimit.lean:31-43`.  Therefore another
abstract limit lemma is not needed.  The substantive work is to construct the
finite forms and prove that their values converge to the actual Weil/Pólya
form.

### Brandt/Born route

Finite Born positivity is genuinely proved as a sum of squares at
`lean_rh_final/RiemannHypothesis/FiniteBornPositivity.lean:188-197`.  Its
finite-to-infinite realization is still an explicit axiom,
`scaffold_born_tower_transfer`, at lines 270-285; RH is derived from that
transfer at lines 287-314.  The level-167 carrier also still assumes the full
Hecke family `scaffold_Tm167` at
`lean_rh_final/RiemannHypothesis/BrandtTowerWitness.lean:354-369`.

The finite level-167 Satake-faithfulness theorem is separate: its own source
says it uses the sharp Ramanujan/Deligne certificate and `native_decide`
compiler trust at
`lean_rh_final/RiemannHypothesis/FiniteBornPositivity.lean:241-260`.  It must
not be smuggled into the present Deligne-independent route.

### Existing Hecke comparison adapter

The generic operator adapter is also already present.  A single uniform
all-vector tooth/form bound produces the four relative form inequalities in
`lean_rh_final/RiemannHypothesis/HeckeBridge.lean:200-215`, and then relative
eigenvalue control at lines 217-230.  This module consumes a quantitative
comparison; it does not prove the comparison between a Brandt form and the
Pólya form.

## The exact unmatched socket

There are three equivalent ways to attack the remaining mathematics, but none
is currently supplied by an unconditional Lean theorem:

1. **Direct Pólya estimate:** prove `PolyaSpectralGap.SharpGap`, i.e.
   \((1/8)\operatorname{Var}_\nu(f)\leq\mathcal D_\Phi(f)\) for every compact
   smooth even window.

2. **Width propagation:** prove `TheClose.StepClosure c` for some `c > 1`,
   including both the flank positivity and cross-term bound at every rung.

3. **Finite spectral transfer:** construct finite carriers and maps `T_N` with
   all three facts

   \[
   \operatorname{Var}_\nu(f)=\lim_N V_N(T_Nf),\qquad
   \mathcal D_\Phi(f)=\lim_N E_N(T_Nf),\qquad
   \frac18V_N(h)\leq E_N(h),
   \]

   or prove an all-vector comparison estimate strong enough for
   `HeckeBridge.relClose_forms_of_tooth_bound`.

The third formulation is the cleanest place to reconnect a genuine spectral
triple or finite Brandt construction.  Positivity, the generic limit passage,
the operator comparison adapter, the Weil identity, the variance
normalization, and the RH consumer are all already present.  The nontrivial
new theorem is the uniform form convergence/comparison, not another dictionary
identity.

## Axiom verification performed

The verification driver is
`lean_rh_final/RHClose/verification/September12SpectralTripleLegoAxioms.lean`.
Its exact declarations are listed at lines 19-61. A serialized Lean check was
run with two threads and a 6144 MiB cap.  Every listed theorem—including the
weighted identities, probability variance, golden orbit-trace phase,
golden-window selection, the equality of their `1/8` normalizations,
the `q=p` Fricke endpoint, the degree-one local factor, the doubled-pencil
circle, the photon critical-line result, contraction, moving-prime limit, Weil
criterion, RH equivalence, unconditional band, and width-induction consumer—
reported only Lean's standard `propext`, `Classical.choice`, and `Quot.sound`
axioms.

`PolyaSpectralGap.lean`, `GoldenEighth.lean`, and `InvoluteQToP.lean` were also
compiled independently under the same resource discipline. Their public
theorems likewise reported only that standard trio. In particular, the new
assembly itself contains no `sorryAx`, Deligne assumption, or hidden
spectral-gap axiom. The doubled-pencil theorem does consume the explicit
elementary bound `lambda²<=4p`; its `q=2` corollary consumes `lambda²<=8`, while
the photon case proves its own bound from `p>=3`.

## Verdict

Yes: the other Lego bricks are there, and they now snap together into a clean
Lean theorem saying that the explicit Pólya spectral gap is equivalent to RH.
What is not yet in the corpus is an unconditional proof of that sharp gap, or
an unconditional finite-to-infinite spectral transfer that implies it.  That
is the one remaining RH-strength brick.
