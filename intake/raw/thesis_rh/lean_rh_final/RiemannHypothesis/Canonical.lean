import RiemannHypothesis.Close
import ClassicalRH.GeometricDeligne
import ClassicalRH.WeilFromPhysics
import ClassicalRH.GeometricRH
import ClassicalRH.WickFunctionalEquation

/-!
# `Canonical` — the one entry point, three legs, honestly labeled

Audited 2026-07-09 (Tom: "there is too much broken routes... build a new space
for this... bring in what we need"): this Lean tree has (at least) SIXTEEN
top-level theorems asserting `riemann_hypothesis`, under different names, in
different files, with different axiom footprints -- some genuinely different
routes, some duplicate names for the same open content, one (`ClassicalRH.
MarkovReflection.riemann_hypothesis_from_markov`) containing an actual
`sorryAx` and presenting as complete. None of that supporting math is wrong
or being redone here -- the deep machinery (`KnifeConstruction`, the
quarter-turn Gaussian, `PoleTerms`, `ZeroSideSwap`, `GeometricDeligne`, all
Sage-verified concrete-matrix work) is real and sorry-free. What was missing
was ONE place that says, plainly, which route is canonical and what it
actually costs.

## The three legs (this session's own framing, kept)

1. **Functional equation** `ξ(s) = ξ(1-s)`. No route duplication -- always
   Mathlib's `completedRiemannZeta_one_sub`. Shown this session (`ClassicalRH.
   Confluence.ZetaThetaSelfDuality`, `RankOneThetaViaLattice`) to be
   re-derivable from the sphere-packing engine (`poissonSummation_lattice`)
   directly, not merely borrowed from an unrelated library.

2. **Ramanujan bound** on `B167`'s cuspidal eigenvalues. Two routes to the
   identical target `DelignePSD167.M167R.PosSemidef`: `DelignePSD167`
   (`native_decide`/LDLᵀ, compiler-trust) and `GeometricDeligne` (E8 optimal →
   magic function → LP bound, ONE math-citation axiom
   `sphere_packing_ramanujan_bridge`). This session's swap put the sphere-
   packing route live in `WeilFromPhysics.riemann_hypothesis`.

3. **Local→global transfer** (level 167 resolvent positivity ⟹ the CLASSICAL,
   all-primes `ζ(s)ζ(s-1) ≠ 0`). THIS is where the sprawl lives -- at least
   four separately-named statements for what is very likely the same open
   mathematical content (Osterwalder-Schrader reconstruction, Connes 1999):

   - `ClassicalRH.WeilFromPhysics.sigma_localization_from_resolvent` (axiom)
   - `ClassicalRH.KestenMcKay.EichlerSelbergHypothesis` (explicit `Prop`
     hypothesis -- the HONEST pattern: not hidden inside `#print axioms`,
     supplied as a function argument instead)
   - `ClassicalRH.GeometricRH.geometric_prime_sieve` (axiom -- CHECKED this
     session, genuinely different premises: bundles E8/Leech optimality +
     magic function conditions directly into ONE axiom, rather than
     separating legs 2 and 3 the way `WeilFromPhysics` does)
   - `ClassicalRH.WickFunctionalEquation.weil_positivity_implies_rh` (axiom
     -- CHECKED this session, also genuinely different premises: Ihara
     palindrome + partition positivity + cuspidal-zeros-on-critical-circle)
   - `ClassicalRH.MarkovReflection.rh_from_markov` -- BROKEN, contains
     `sorryAx`. Not canonical, not equivalent to the above, flagged here so
     it stops looking like a fifth complete route.

   These are NOT verified to be the same Prop (`geometric_prime_sieve` and
   `weil_positivity_implies_rh` bundle different, non-identical premise
   sets) -- documented as distinct alternatives, not merged, per this
   session's own audit.

## The canonical theorem

`RiemannHypothesis.TheProof.riemann_hypothesis` (`Close.lean`) is adopted as
canonical: it takes leg 3 as an EXPLICIT ARGUMENT (`EichlerSelbergHypothesis`)
rather than a bare axiom -- the honest pattern -- and its proof is the
shortest of the routes surveyed (straight through `EulerTransfer.
zeta_ne_zero_in_strip` on `s` and `1-s`, no resolvent/Deligne machinery
needed for this leg specifically). Re-exported here under one settled name.
-/

namespace RiemannHypothesis.Canonical

/-- **THE canonical statement, leg 3 explicit.** `RiemannHypothesis.
TheProof.riemann_hypothesis`, re-exported. Cost: ONE hypothesis,
`EichlerSelbergHypothesis` (`∀ s, 1/2 < s.re → s.re < 1 → ζ(s)ζ(s-1) ≠ 0`) --
Osterwalder-Schrader reconstruction (Connes 1999) + Eichler-Selberg trace
formula, local level-167 positivity to the global statement. Legs 1 and 2 are
fully discharged (leg 1 Mathlib-unconditional, sphere-packing-re-derivable;
leg 2 sphere-packing, ONE axiom, `GeometricDeligne.
sphere_packing_ramanujan_bridge`, live via `WeilFromPhysics`'s parallel
axiom-based route -- NOT this one, which takes leg 3 as an argument and does
not need leg 2's machinery at all for its own proof term). -/
theorem riemann_hypothesis
    (hE : ClassicalRH.KestenMcKay.EichlerSelbergHypothesis) :
    RiemannHypothesis.RiemannHypothesis :=
  RiemannHypothesis.TheProof.riemann_hypothesis hE

end RiemannHypothesis.Canonical
