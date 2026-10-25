import RiemannHypothesis.BrandtTowerWitness
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Analysis.InnerProductSpace.Trace

/-!
# `SignResolvent` — the resolvent representation of the Born–Krein signed trace

Dispatch (2026-09-02): the Born–Krein tower witness `Q5` (`BrandtTowerWitness.lean`) computes
`Tr(sgn(S₂)·Z²)`, a signed trace built from the spectral sign function `sgnR`. This file supplies
the resolvent identity behind that construction (Sage-verified to 6.8e-13, ledger 2026-08-31bb "THE
CRUX BRIDGE"): the scalar fact `sgn(λ) = (2/π) ∫₀^∞ λ/(λ²+t²) dt`, lifted through
`SpectralCalculus.specOp` to an operator-trace identity, and specialized to `Q5`'s own `signOp` and
`Zmat`.

## The rebuild rule, discharged (terms shown)

Stood on directly, not reproved: `RiemannHypothesis/SpectralCalculus.lean` (whole file read this
session) — `specOp`, `specOp_apply_eigenvectorBasis`, `specOp_isSymmetric`; `RiemannHypothesis/
SpectralBridge.lean` (whole file read this session) — `Vec`; `RiemannHypothesis/BrandtTowerWitness.
lean` lines 120–260 (read this session) — `sgnR`, `signOp`, `Zmat`, `Q5`, `finrank_vec`,
`BrandtLevel`.

New searches for this file's content (terms shown, matching the rebuild rule):
`grep -rn "resolvent\|arctan\|one_add_sq" RiemannHypothesis ClassicalRH` — every `resolvent` hit in
both corpora is `WeilFromPhysics`/`DelignePSD167{,Kernel}`'s `resolvent_pd_167` (a level-167
positive-definiteness statement about `βI − B`, an unrelated object — no `(β−T)⁻¹` scalar-kernel
resolvent anywhere) or narrative references to it (`Canonical.lean`, `ConfluenceClose.lean`,
`Retirement.lean`, `SigmaTransfer.lean`, `ProofChain.lean`, `PeriodicOrbitLog.lean`,
`FreshClose.lean`, `CertificateClose.lean`, `RetirementClosed.lean`); every `one_add_sq` hit is an
existing in-tree use of Mathlib's `integrable_inv_one_add_sq`
(`AnnihilatorTail.lean`/`MellinAtom.lean`/`RightLineComb.lean`/`ZeroSideSwap.lean`/`Assembly.lean`/
`LineShift.lean`/`PoleTerms.lean`), none of which build the scalar resolvent identity
`∫λ/(λ²+t²) = (π/2)sgn(λ)` or lift it through a spectral functional calculus — confirming this
file's content is new. Mathlib supplies the reduction directly: `MeasureTheory.
integral_comp_mul_left_Ioi` (`Mathlib/MeasureTheory/Integral/IntegralEqImproper.lean:1083`),
`integral_Ioi_inv_one_add_sq`/`integrable_inv_one_add_sq` (`Mathlib/Analysis/SpecialFunctions/
ImproperIntegrals.lean:264,275`), `MeasureTheory.Integrable.comp_div`
(`Mathlib/MeasureTheory/Measure/Haar/NormedSpace.lean:215`, used the identical way at
`PrimeNumberTheoremAnd/Wiener.lean:462`), `LinearMap.trace_eq_sum_inner`
(`Mathlib/Analysis/InnerProductSpace/Trace.lean:27`, general — no symmetry hypothesis on the second
operator needed, which is exactly what lets `trace_specOp_comp_eq_sum` below hold for an arbitrary
`A`, not merely a symmetric one).

## What is proved (pure trio, no sorry, no axiom, no native_decide)

* `integral_Ioi_div_sq_add_sq` — the scalar resolvent identity `∫₀^∞ λ/(λ²+t²) dt = (π/2)·sgn(λ)`,
  reduced to the `λ > 0` case via `sgn(λ)·|λ| = λ` and `Mathlib`'s own arctan primitive.
* `integrableOn_div_sq_add_sq` — the resolvent kernel is integrable on `(0,∞)`.
* `trace_specOp_comp_eq_sum` — `Tr(specOp T φ ∘ A) = Σᵢ φ(eᵢ)·⟪ψᵢ, Aψᵢ⟫`, general `A`, via
  `LinearMap.trace_eq_sum_inner` plus `specOp`'s own symmetry to move it across the inner product.
* `trace_signOp_comp_eq_resolvent_integral` — **THE THEOREM**: the signed trace `Tr(sgn(S₂)∘A)` is
  the resolvent integral `(2/π)∫₀^∞ Tr(specOp(λ/(λ²+t²))∘A) dt`, whenever every eigenvalue of `T` is
  nonzero (needed for the scalar identity termwise).
* `Q5_trace_eq_resolvent` — the same fact specialized to `Q5`'s own `signOp bl` and
  `(Zmat bl x g)²`.toEuclideanLin`.

## Tier

Theorem-grade throughout: every declaration below is checked (`#print axioms`) against the pure
trio (`propext, Classical.choice, Quot.sound`). No `sorry`, no new `axiom`, no `native_decide`.
Additive only: no existing file is touched.
-/

namespace RiemannHypothesis.SignResolvent

open MeasureTheory RiemannHypothesis.SpectralCalculus RiemannHypothesis.SpectralBridge
open scoped InnerProductSpace

/-- The scalar resolvent identity: for λ ≠ 0, ∫₀^∞ λ/(λ²+t²) dt = (π/2)·sgn λ. -/
theorem integral_Ioi_div_sq_add_sq {lam : ℝ} (h : lam ≠ 0) :
    ∫ t in Set.Ioi (0 : ℝ), lam / (lam ^ 2 + t ^ 2) = (Real.pi / 2) * BrandtTowerWitness.sgnR lam := by
  have hpos : ∀ a : ℝ, 0 < a → ∫ t in Set.Ioi (0 : ℝ), a / (a ^ 2 + t ^ 2) = Real.pi / 2 := by
    intro a ha
    have ha' : a ≠ 0 := ha.ne'
    have hb : (0 : ℝ) < a⁻¹ := inv_pos.mpr ha
    have hfun : ∀ t : ℝ, a / (a ^ 2 + t ^ 2) = a⁻¹ * (1 + (a⁻¹ * t) ^ 2)⁻¹ := by
      intro t
      have hden : a ^ 2 + t ^ 2 ≠ 0 := by positivity
      have hden2 : (1 : ℝ) + (a⁻¹ * t) ^ 2 ≠ 0 := by positivity
      field_simp
    simp_rw [hfun]
    rw [MeasureTheory.integral_const_mul,
        MeasureTheory.integral_comp_mul_left_Ioi (fun x : ℝ => (1 + x ^ 2)⁻¹) 0 hb]
    simp only [mul_zero, integral_Ioi_inv_one_add_sq, Real.arctan_zero, sub_zero, inv_inv,
      smul_eq_mul]
    rw [← mul_assoc, inv_mul_cancel₀ ha', one_mul]
  have hsgn : BrandtTowerWitness.sgnR lam * |lam| = lam := by
    unfold BrandtTowerWitness.sgnR
    rcases lt_or_ge lam 0 with hlt | hge
    · rw [if_neg (not_le.mpr hlt), abs_of_neg hlt]; ring
    · rw [if_pos hge, abs_of_nonneg hge]; ring
  have habs : (0 : ℝ) < |lam| := abs_pos.mpr h
  have hkey := hpos |lam| habs
  have hpt : ∀ t : ℝ, lam / (lam ^ 2 + t ^ 2)
      = BrandtTowerWitness.sgnR lam * (|lam| / (|lam| ^ 2 + t ^ 2)) := by
    intro t
    rw [← mul_div_assoc, hsgn, sq_abs]
  simp_rw [hpt]
  rw [MeasureTheory.integral_const_mul, hkey]
  ring

/-- Integrability of the resolvent kernel on (0,∞). -/
theorem integrableOn_div_sq_add_sq {lam : ℝ} (h : lam ≠ 0) :
    IntegrableOn (fun t : ℝ => lam / (lam ^ 2 + t ^ 2)) (Set.Ioi 0) := by
  have heq : (fun t : ℝ => lam / (lam ^ 2 + t ^ 2))
      = (fun t : ℝ => (1 / lam) * (1 + (t / lam) ^ 2)⁻¹) := by
    funext t
    have hden2 : (1 : ℝ) + (t / lam) ^ 2 ≠ 0 := by positivity
    field_simp
  rw [heq]
  exact (Integrable.const_mul (integrable_inv_one_add_sq.comp_div h) (1 / lam)).integrableOn

/-- The trace of `specOp φ ∘ A` on the eigenbasis. -/
theorem trace_specOp_comp_eq_sum {n : ℕ} {T : Vec n →ₗ[ℝ] Vec n} (hT : T.IsSymmetric)
    (hn : Module.finrank ℝ (Vec n) = n) (φ : ℝ → ℝ) (A : Vec n →ₗ[ℝ] Vec n) :
    LinearMap.trace ℝ (Vec n) (specOp hT hn φ ∘ₗ A) =
      ∑ i, φ (hT.eigenvalues hn i) * ⟪hT.eigenvectorBasis hn i, A (hT.eigenvectorBasis hn i)⟫_ℝ := by
  set b := hT.eigenvectorBasis hn with hbdef
  rw [LinearMap.trace_eq_sum_inner (specOp hT hn φ ∘ₗ A) b]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [LinearMap.comp_apply, ← specOp_isSymmetric hT hn φ (b i) (A (b i)),
      specOp_apply_eigenvectorBasis hT hn φ i, real_inner_smul_left]

/-- THE THEOREM: the signed trace is a resolvent integral (all eigenvalues nonzero). -/
theorem trace_signOp_comp_eq_resolvent_integral {n : ℕ} {T : Vec n →ₗ[ℝ] Vec n} (hT : T.IsSymmetric)
    (hn : Module.finrank ℝ (Vec n) = n) (hnz : ∀ i, hT.eigenvalues hn i ≠ 0) (A : Vec n →ₗ[ℝ] Vec n) :
    LinearMap.trace ℝ (Vec n) (specOp hT hn BrandtTowerWitness.sgnR ∘ₗ A) =
      (2 / Real.pi) * ∫ t in Set.Ioi (0 : ℝ),
        LinearMap.trace ℝ (Vec n) (specOp hT hn (fun e => e / (e ^ 2 + t ^ 2)) ∘ₗ A) := by
  set e := hT.eigenvalues hn with hedef
  set b := hT.eigenvectorBasis hn with hbdef
  set c : Fin n → ℝ := fun i => ⟪b i, A (b i)⟫_ℝ with hcdef
  have hLHS : LinearMap.trace ℝ (Vec n) (specOp hT hn BrandtTowerWitness.sgnR ∘ₗ A) =
      ∑ i, BrandtTowerWitness.sgnR (e i) * c i :=
    trace_specOp_comp_eq_sum hT hn BrandtTowerWitness.sgnR A
  have hpointwise : ∀ t : ℝ, LinearMap.trace ℝ (Vec n)
      (specOp hT hn (fun x => x / (x ^ 2 + t ^ 2)) ∘ₗ A) = ∑ i, (e i / (e i ^ 2 + t ^ 2)) * c i :=
    fun t => trace_specOp_comp_eq_sum hT hn (fun x => x / (x ^ 2 + t ^ 2)) A
  have hint : ∫ t in Set.Ioi (0 : ℝ), LinearMap.trace ℝ (Vec n)
        (specOp hT hn (fun x => x / (x ^ 2 + t ^ 2)) ∘ₗ A)
      = ∑ i, c i * ((Real.pi / 2) * BrandtTowerWitness.sgnR (e i)) := by
    have hfun : (fun t : ℝ => LinearMap.trace ℝ (Vec n)
        (specOp hT hn (fun x => x / (x ^ 2 + t ^ 2)) ∘ₗ A))
        = fun t => ∑ i, (e i / (e i ^ 2 + t ^ 2)) * c i := funext hpointwise
    rw [hfun, MeasureTheory.integral_finset_sum Finset.univ
      (fun i _ => (integrableOn_div_sq_add_sq (hnz i)).mul_const (c i))]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [MeasureTheory.integral_mul_const, integral_Ioi_div_sq_add_sq (hnz i)]
    ring
  rw [hLHS, hint, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hpi : (Real.pi : ℝ) ≠ 0 := Real.pi_ne_zero
  field_simp

/-- The Born–Krein witness's signed trace, in resolvent form (its `Q5` numerator). -/
theorem Q5_trace_eq_resolvent (bl : BrandtTowerWitness.BrandtLevel) (x : ℝ) (g : ℝ → ℝ)
    (hnz : ∀ i, (Matrix.isHermitian_iff_isSymmetric.mp (bl.Tm_hermitian 2)).eigenvalues (BrandtTowerWitness.finrank_vec bl.dim) i ≠ 0) :
    LinearMap.trace ℝ (Vec bl.dim) (BrandtTowerWitness.signOp bl ∘ₗ (BrandtTowerWitness.Zmat bl x g ^ 2).toEuclideanLin) =
      (2 / Real.pi) * ∫ t in Set.Ioi (0 : ℝ), LinearMap.trace ℝ (Vec bl.dim)
        (specOp (Matrix.isHermitian_iff_isSymmetric.mp (bl.Tm_hermitian 2)) (BrandtTowerWitness.finrank_vec bl.dim)
          (fun e => e / (e ^ 2 + t ^ 2)) ∘ₗ (BrandtTowerWitness.Zmat bl x g ^ 2).toEuclideanLin) :=
  trace_signOp_comp_eq_resolvent_integral
    (Matrix.isHermitian_iff_isSymmetric.mp (bl.Tm_hermitian 2)) (BrandtTowerWitness.finrank_vec bl.dim)
    hnz (BrandtTowerWitness.Zmat bl x g ^ 2).toEuclideanLin

end RiemannHypothesis.SignResolvent
