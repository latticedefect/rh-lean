-- VENDORED from intake/raw/plans_2026-11-01/bridge_port/Connect.lean@fadf030c (whole file; commit fadf030c, kappa<=1 => real index<=1 => photon-free span positivity): the module laid out at Gate A as Plans.Nov01.BridgeConnect, minus the
-- declarations frozen in [], namespaces {'ConnesVS': 'RH.ConnesVS', 'Doubling': 'RH.Doubling'} applied, node theorems renamed `_vendored`.
-- Generator: scripts/pipeline/vendor.py unit42. Do not edit; regenerate.
import Vendor.Nov01.BridgeVisibleZeros
import Theorems.Thm_RH_ConnectWeil_pfSpan_iff_index_le_one
import Definitions.Def_RH_DoorsMisc_BridgeVisibleZeros

/-
Connections between the ported bridge (Tom Blackburn's OpenAI bridge, ported in this folder) and rh-lean.
Written here (not copied): the bridge's "no negative plane" (`RH.Bridge.BrandtTower.NegPlaneG`, complex, sesquilinear,
real part) against rh-lean's sealed matrix form of index ≤ 1 (`RH.ConnectWeil.pfSpan_iff_index_le_one`, real Gram).
Intake file: not a lake target; checked with `lake env lean` at rh-lean's pin, importing the sibling port
`bridge_port.VisibleZeros` (compiled to .lake/bridge_scratch) and the built sealed statement.
-/
namespace RH.Bridge.Connect

open Matrix RH.Bridge.BrandtTower

/-- The complexified quadratic form of a real matrix: `Re (z̄ᵀ M z) = xᵀ M x + yᵀ M y` for `z = x + i y`
(no symmetry of `M` needed: the cross terms are purely imaginary). -/
lemma re_star_dotProduct_mulVec_vendored {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ) (z : ι → ℂ) :
    (star z ⬝ᵥ (M.map (↑) *ᵥ z)).re =
      (fun i => (z i).re) ⬝ᵥ (M *ᵥ fun i => (z i).re) +
        (fun i => (z i).im) ⬝ᵥ (M *ᵥ fun i => (z i).im) := by
  simp only [dotProduct, mulVec, Pi.star_apply, Matrix.map_apply, Complex.re_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.mul_im]
  ring

/-- **Bridge κ ≤ 1 ⟹ rh-lean index ≤ 1.** If the complexified form of a real matrix `M` has no negative plane in the
bridge's sense (`NegPlaneG`), then every real plane carries a nontrivial vector with `vᵀ M v ≥ 0`: the right-hand side
of the sealed `RH.ConnectWeil.pfSpan_iff_index_le_one`. -/
theorem index_le_one_of_noNegPlaneG_vendored {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ)
    (h : ∀ u v : ι → ℂ, ¬ NegPlaneG (fun u v => star u ⬝ᵥ (M.map (↑) *ᵥ v)) u v) :
    ∀ u w : ι → ℝ, ∃ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧
      0 ≤ (a • u + b • w) ⬝ᵥ (M *ᵥ (a • u + b • w)) := by
  intro u w
  by_contra hneg
  push Not at hneg
  set Qr : ℝ → ℝ → ℝ := fun p q => (p • u + q • w) ⬝ᵥ (M *ᵥ (p • u + q • w)) with hQr
  have hle : ∀ p q, Qr p q ≤ 0 := by
    intro p q
    by_cases hpq : p ≠ 0 ∨ q ≠ 0
    · exact (hneg p q hpq).le
    · push Not at hpq
      simp [hQr, hpq.1, hpq.2]
  let U : ι → ℂ := fun i => (u i : ℂ)
  let W : ι → ℂ := fun i => (w i : ℂ)
  have hre : ∀ a b : ℂ, (star (a • U + b • W) ⬝ᵥ (M.map (↑) *ᵥ (a • U + b • W))).re =
      Qr a.re b.re + Qr a.im b.im := by
    intro a b
    rw [re_star_dotProduct_mulVec_vendored]
    have e1 : (fun i => ((a • U + b • W) i).re) = a.re • u + b.re • w := by
      ext i; simp [U, W]
    have e2 : (fun i => ((a • U + b • W) i).im) = a.im • u + b.im • w := by
      ext i; simp [U, W]
    rw [e1, e2]
  have hlt : ∀ a b : ℂ, (a, b) ≠ 0 →
      (star (a • U + b • W) ⬝ᵥ (M.map (↑) *ᵥ (a • U + b • W))).re < 0 := by
    intro a b hab
    rw [hre]
    have hab' : (a.re ≠ 0 ∨ b.re ≠ 0) ∨ (a.im ≠ 0 ∨ b.im ≠ 0) := by
      by_contra hc
      push Not at hc
      apply hab
      exact Prod.ext (Complex.ext hc.1.1 hc.2.1) (Complex.ext hc.1.2 hc.2.2)
    rcases hab' with h1 | h1
    · linarith [hneg _ _ h1, hle a.im b.im]
    · linarith [hneg _ _ h1, hle a.re b.re]
  refine h U W ⟨?_, hlt⟩
  rw [LinearIndependent.pair_iff]
  intro s t hst
  by_contra hc
  have hne : (s, t) ≠ 0 := by
    intro h0
    apply hc
    exact ⟨congrArg Prod.fst h0, congrArg Prod.snd h0⟩
  have := hlt s t hne
  rw [hst] at this
  simp at this

/-- **Bridge κ ≤ 1 gives rh-lean's photon-free span positivity.** On a finite window span with a ghost
(`A₀ x₀ = c`, `R < 0`), no negative plane of the complexified Gram form (the bridge's `NegPlaneG`) gives `PFSpan`,
through the sealed `pfSpan_iff_index_le_one`. -/
theorem pfSpan_of_noNegPlaneG_vendored {ι : Type*} [Fintype ι] {y : ℝ} {φ : ι → ℝ → ℝ}
    (hφ : ∀ i, RH.Thesis.IsWindow y (φ i)) (x : ℝ) (x₀ : ι → ℝ)
    (hx : RH.ConnectWeil.gram x φ *ᵥ x₀ = RH.ConnectWeil.poleVec φ)
    (hR : RH.ConnectWeil.poleVec φ ⬝ᵥ x₀ < 0)
    (h : ∀ u v : ι → ℂ,
      ¬ NegPlaneG (fun u v => star u ⬝ᵥ ((RH.ConnectWeil.gram x φ).map (↑) *ᵥ v)) u v) :
    RH.ConnectWeil.PFSpan x φ :=
  (RH.ConnectWeil.pfSpan_iff_index_le_one hφ x x₀ hx hR).2 (index_le_one_of_noNegPlaneG_vendored _ h)

end RH.Bridge.Connect

#print axioms RH.Bridge.Connect.index_le_one_of_noNegPlaneG_vendored
#print axioms RH.Bridge.Connect.pfSpan_of_noNegPlaneG_vendored
