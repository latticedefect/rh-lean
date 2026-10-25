import RHClose.PolyaSpectralGap
import ClassicalRH.WickFunctionalEquation

/-!
# GoldenEighth — the golden orbit-trace phase and the Pólya `1/8`

The primary Chapter 5 identity is the orbit-trace Hashimoto phase

`cos^2 theta_q = Tr(a_q)^2 / (4q)`.

Every two-dimensional golden orbit at every golden level `p` has
characteristic polynomial `T^2 + T - 1`, hence orbit trace `-1`.  At the fixed
Hecke prime `q = 2` this gives `cos^2 theta_2 = (-1)^2 / (4*2) = 1/8`.  The
level prime `p` varies; `q=2` does not.  This is an orbit-trace phase, not the
Satake angle of either individual eigenvalue, and its derivation uses only the
golden polynomial and elementary arithmetic.  Multiplicity is handled by an
additional orbit index: for example, a level with two copies of the golden
factor supplies two separately indexed two-dimensional orbits, each with the
same trace and phase.

This is the fixed-`q=2` anchor across the level family.  It is not receipt 335's
moving Hecke wave `q -> p`; that endpoint is typed separately in
`RHClose.InvoluteQToP`.

Receipt 321 independently distinguishes two prime variables.  The Brandt
tower is indexed by level primes `p`; the Hecke operator used on every rung has
prime degree `q`.  The exact golden-window inequality

`q^2 - 3q + 1 < 0`

selects `q = 2` among natural primes.  At that degree the squared Ramanujan edge
is `4q = 8`, the photon square is `(q+1)^2 = 9`, and the golden trace square is
`5q = 10`.  Consequently the sharp Pólya coefficient `1/8` is exactly the
inverse squared edge scale `1/(4q)`.

This file records both exact routes to the constant and rewrites the
already-proved `SharpGap ↔ RH` interface using the orbit-trace phase.  The
rewrite loses no content, but is not itself a proof of the gap.
-/

namespace RHClose.GoldenEighth

open MeasureTheory ProbabilityTheory
open RiemannHypothesis RiemannHypothesis.PolyaKernel
open RHClose.PolyaProbability RHClose.PolyaWeightedIdentity
open RHClose.PolyaSpectralGap

noncomputable section

/-! ## The Chapter 5 golden orbit-trace phase -/

/-- The squared orbit-trace Hashimoto phase `Tr(a_q)^2/(4q)`.

The `trace` argument is the rational trace of the full two-dimensional orbit,
not either individual Hecke eigenvalue. -/
def orbitTraceCosSq (trace q : ℝ) : ℝ :=
  trace ^ 2 / (4 * q)

/-- The golden characteristic polynomial forces orbit trace `-1`; at `q=2`
that trace has squared Hashimoto phase exactly `1/8`.

No Ramanujan/Deligne bound or critical-circle hypothesis enters this theorem. -/
theorem goldenOrbitTraceCosSq_eq_eighth (a b : ℝ)
    (ha : a ^ 2 + a - 1 = 0) (hb : b ^ 2 + b - 1 = 0) (hab : a ≠ b) :
    orbitTraceCosSq (a + b) 2 = 1 / 8 := by
  rw [(ClassicalRH.WickFunctionalEquation.orbit_a_vieta a b ha hb hab).1]
  norm_num [orbitTraceCosSq]

/-- The same phase calculation after the orbit trace has already been exposed
as `-1`, as in the Chapter 5 Brandt receipts. -/
theorem orbitTraceCosSq_neg_one_two : orbitTraceCosSq (-1) 2 = 1 / 8 := by
  norm_num [orbitTraceCosSq]

/-! ## The whole level-prime family

The concrete Brandt census is indexed by a level prime `p`, and a level may
contain more than one copy of the golden factor.  `GoldenOrbitFamily` records
exactly those two indices.  It deliberately does not define membership in the
empirical finite census: it is the algebraic interface for any collection of
levels and orbit copies whose factors are `T^2+T-1`.
-/

/-- A level-indexed family of two-dimensional golden orbit copies.

`Level` can be the subtype of golden level primes, while `Orbit p` indexes the
possibly multiple copies of `T^2+T-1` at level `p`. -/
structure GoldenOrbitFamily (Level : Type*) where
  Orbit : Level → Type*
  rootA : (p : Level) → Orbit p → ℝ
  rootB : (p : Level) → Orbit p → ℝ
  rootA_spec : ∀ p i, rootA p i ^ 2 + rootA p i - 1 = 0
  rootB_spec : ∀ p i, rootB p i ^ 2 + rootB p i - 1 = 0
  roots_ne : ∀ p i, rootA p i ≠ rootB p i

namespace GoldenOrbitFamily

variable {Level : Type*}

/-- **All golden levels, all orbit copies.** Every indexed golden orbit has
the same `q=2` orbit-trace phase `1/8`, independently of its level prime. -/
theorem orbitTraceCosSq_eq_eighth (F : GoldenOrbitFamily Level)
    (p : Level) (i : F.Orbit p) :
    orbitTraceCosSq (F.rootA p i + F.rootB p i) 2 = 1 / 8 :=
  goldenOrbitTraceCosSq_eq_eighth (F.rootA p i) (F.rootB p i)
    (F.rootA_spec p i) (F.rootB_spec p i) (F.roots_ne p i)

end GoldenOrbitFamily

/-! ## The independent golden-window selection of `q = 2` -/

/-- The polynomial form of receipt 321's golden window. -/
def InGoldenWindow (q : ℕ) : Prop :=
  (q : ℤ) ^ 2 - 3 * (q : ℤ) + 1 < 0

/-- **The golden window selects the unique prime `q = 2`.** -/
theorem prime_eq_two_of_inGoldenWindow {q : ℕ} (hq : Nat.Prime q)
    (hwindow : InGoldenWindow q) : q = 2 := by
  have hq2 : 2 ≤ q := hq.two_le
  by_contra hqne
  have hq3 : 3 ≤ q := by omega
  have hq3z : (3 : ℤ) ≤ (q : ℤ) := by exact_mod_cast hq3
  have hq0z : (0 : ℤ) ≤ (q : ℤ) := by positivity
  have hprod : (0 : ℤ) ≤ (q : ℤ) * ((q : ℤ) - 3) :=
    mul_nonneg hq0z (sub_nonneg.mpr hq3z)
  unfold InGoldenWindow at hwindow
  nlinarith

/-- The inverse squared Ramanujan-edge scale at Hecke prime `q`. -/
def inverseEdgeSquare (q : ℕ) : ℝ :=
  1 / (4 * (q : ℝ))

/-- At the Hecke prime selected by the golden window, the edge-square inverse
is exactly `1/8`.  This `q` is not the varying golden level prime `p`. -/
theorem inverseEdgeSquare_eq_eighth_of_golden_prime {q : ℕ} (hq : Nat.Prime q)
    (hwindow : InGoldenWindow q) : inverseEdgeSquare q = 1 / 8 := by
  rw [prime_eq_two_of_inGoldenWindow hq hwindow]
  norm_num [inverseEdgeSquare]

/-- At the selected Hecke prime, the Chapter 5 orbit-trace phase and receipt
321's inverse edge-square are literally the same coefficient. -/
theorem goldenPhase_eq_inverseEdgeSquare :
    orbitTraceCosSq (-1) 2 = inverseEdgeSquare 2 := by
  norm_num [orbitTraceCosSq, inverseEdgeSquare]

/-- The exact `8,9,10` package at the unique prime in the golden window. -/
theorem edge_photon_golden_squares_of_golden_prime {q : ℕ} (hq : Nat.Prime q)
    (hwindow : InGoldenWindow q) :
    4 * (q : ℝ) = 8 ∧ ((q : ℝ) + 1) ^ 2 = 9 ∧ 5 * (q : ℝ) = 10 := by
  rw [prime_eq_two_of_inGoldenWindow hq hwindow]
  norm_num

/-- The sharp gap written using the inverse edge-square selected by the golden window. -/
def GoldenEdgeGap : Prop :=
  ∀ x : ℝ, 1 < x → ∀ f : ℝ → ℝ, IsWindow x f →
    inverseEdgeSquare 2 * variance f polyaMeasure ≤ polyaWeightedEnergy f

/-- The golden-edge normalization loses no content: it is exactly `SharpGap`. -/
theorem goldenEdgeGap_iff_sharpGap : GoldenEdgeGap ↔ SharpGap := by
  simp only [GoldenEdgeGap, SharpGap, inverseEdgeSquare]
  norm_num

/-- RH in the exact normalization selected by the golden-prime/Hecke-`2` construction. -/
theorem goldenEdgeGap_iff_rh :
    GoldenEdgeGap ↔ RiemannHypothesis.RiemannHypothesis :=
  goldenEdgeGap_iff_sharpGap.trans sharpGap_iff_rh

/-- The Pólya gap with its coefficient supplied directly by the trace of two
candidate golden roots. -/
def GoldenOrbitGap (a b : ℝ) : Prop :=
  ∀ x : ℝ, 1 < x → ∀ f : ℝ → ℝ, IsWindow x f →
    orbitTraceCosSq (a + b) 2 * variance f polyaMeasure ≤ polyaWeightedEnergy f

/-- Any distinct pair of roots of `T²+T-1` supplies exactly the sharp Pólya
coefficient. This is the direct golden-polynomial-to-form connection. -/
theorem goldenOrbitGap_iff_sharpGap (a b : ℝ)
    (ha : a ^ 2 + a - 1 = 0) (hb : b ^ 2 + b - 1 = 0) (hab : a ≠ b) :
    GoldenOrbitGap a b ↔ SharpGap := by
  simp only [GoldenOrbitGap, SharpGap, goldenOrbitTraceCosSq_eq_eighth a b ha hb hab]

/-- The all-window gap normalized by any golden root pair is equivalent to RH. -/
theorem goldenOrbitGap_iff_rh (a b : ℝ)
    (ha : a ^ 2 + a - 1 = 0) (hb : b ^ 2 + b - 1 = 0) (hab : a ≠ b) :
    GoldenOrbitGap a b ↔ RiemannHypothesis.RiemannHypothesis :=
  (goldenOrbitGap_iff_sharpGap a b ha hb hab).trans sharpGap_iff_rh

/-- The Pólya inequality required simultaneously for every level prime and
every copy of its golden `T^2+T-1` orbit. -/
def GoldenFamilyGap {Level : Type*} (F : GoldenOrbitFamily Level) : Prop :=
  ∀ p : Level, ∀ i : F.Orbit p, ∀ x : ℝ, 1 < x → ∀ f : ℝ → ℝ, IsWindow x f →
    orbitTraceCosSq (F.rootA p i + F.rootB p i) 2 * variance f polyaMeasure ≤
      polyaWeightedEnergy f

/-- Once the family contains one orbit, asking for the gap at every golden
level and every orbit copy is exactly `SharpGap`: every such coefficient is
the same `1/8`. -/
theorem goldenFamilyGap_iff_sharpGap {Level : Type*}
    (F : GoldenOrbitFamily Level) (p₀ : Level) (i₀ : F.Orbit p₀) :
    GoldenFamilyGap F ↔ SharpGap := by
  constructor
  · intro h x hx f hf
    have h₀ := h p₀ i₀ x hx f hf
    rwa [F.orbitTraceCosSq_eq_eighth p₀ i₀] at h₀
  · intro h p i x hx f hf
    rw [F.orbitTraceCosSq_eq_eighth p i]
    exact h x hx f hf

/-- The all-level, all-copy golden orbit gap is equivalent to RH.  This is an
equivalence/reduction; it does not supply the gap itself. -/
theorem goldenFamilyGap_iff_rh {Level : Type*}
    (F : GoldenOrbitFamily Level) (p₀ : Level) (i₀ : F.Orbit p₀) :
    GoldenFamilyGap F ↔ RiemannHypothesis.RiemannHypothesis :=
  (goldenFamilyGap_iff_sharpGap F p₀ i₀).trans sharpGap_iff_rh

/-- The sharp gap with its coefficient written as the Chapter 5 orbit-trace
Hashimoto phase. -/
def GoldenPhaseGap : Prop :=
  ∀ x : ℝ, 1 < x → ∀ f : ℝ → ℝ, IsWindow x f →
    orbitTraceCosSq (-1) 2 * variance f polyaMeasure ≤ polyaWeightedEnergy f

/-- Replacing `1/8` by the exact golden orbit-trace phase is a normalization of
the same sharp spectral-gap problem. -/
theorem goldenPhaseGap_iff_sharpGap : GoldenPhaseGap ↔ SharpGap := by
  simp only [GoldenPhaseGap, SharpGap, orbitTraceCosSq]
  norm_num

/-- The orbit-phase and edge-square presentations are the same proposition. -/
theorem goldenPhaseGap_iff_goldenEdgeGap : GoldenPhaseGap ↔ GoldenEdgeGap :=
  goldenPhaseGap_iff_sharpGap.trans goldenEdgeGap_iff_sharpGap.symm

/-- RH expressed with the exact golden orbit-trace phase coefficient. -/
theorem goldenPhaseGap_iff_rh :
    GoldenPhaseGap ↔ RiemannHypothesis.RiemannHypothesis :=
  goldenPhaseGap_iff_sharpGap.trans sharpGap_iff_rh

#print axioms goldenOrbitTraceCosSq_eq_eighth
#print axioms orbitTraceCosSq_neg_one_two
#print axioms GoldenOrbitFamily.orbitTraceCosSq_eq_eighth
#print axioms prime_eq_two_of_inGoldenWindow
#print axioms inverseEdgeSquare_eq_eighth_of_golden_prime
#print axioms goldenPhase_eq_inverseEdgeSquare
#print axioms edge_photon_golden_squares_of_golden_prime
#print axioms goldenEdgeGap_iff_sharpGap
#print axioms goldenEdgeGap_iff_rh
#print axioms goldenOrbitGap_iff_sharpGap
#print axioms goldenOrbitGap_iff_rh
#print axioms goldenFamilyGap_iff_sharpGap
#print axioms goldenFamilyGap_iff_rh
#print axioms goldenPhaseGap_iff_sharpGap
#print axioms goldenPhaseGap_iff_goldenEdgeGap
#print axioms goldenPhaseGap_iff_rh

end

end RHClose.GoldenEighth
