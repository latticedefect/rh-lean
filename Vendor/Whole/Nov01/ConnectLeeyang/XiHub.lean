-- MOVED from intake/raw/plans_2026-11-01/connect_leeyang/XiHub.lean@b7e95cc6c (whole file, raw).
import Definitions.Def_RH_Thesis_Xi
import Definitions.Def_RH_Thesis_Zeros
import Definitions.Def_RH_Hub
import Theorems.Thm_RH_Hub_hub
import Theorems.Thm_RH_Hurwitz_riemannHypothesis_of_zeroFree_limit
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# XiHub — ξ (the thesis's entire completion) glued to the sealed hub and the sealed Hurwitz door

Sources.  The `xi_differentiable`, `xi_eq_completed`, `xi_zero_iff` lemmas below are copied from
`intake/raw/thesis_rh/lean_rh_final/RiemannHypothesis/Xi.lean` (lines 38-125), fixing only the
namespace (`RiemannHypothesis.Xi` -> sealed `RH.Thesis.Xi`, `IsNontrivialZero` -> `RH.Thesis.IsNontrivialZero`)
because the *definitions* are frozen in `Definitions/`.  Everything else is new glue over sealed theorems:
`RH.Hub.leaf_iff_*` and `RH.Hurwitz.riemannHypothesis_of_zeroFree_limit`.

Main results.
* `leaf_iff_xi_zeroFree`          : Leaf <-> xi has no zero on Re s > 1/2.
* `leaf_iff_xi_zeros_on_line`     : Leaf <-> every zero of xi has Re = 1/2.
* `leaf_iff_xiLine_real_zeros`    : Leaf <-> every zero t of t |-> xi(1/2 + t I) is real (Polya's form).
* `riemannHypothesis_of_zeroFree_xi_limit` : the sealed Hurwitz door with L := xi (its three L-hypotheses
  `hL`, `hL2`, `hLzeta` are all discharged); remaining hypothesis: zero-free analytic `F k` -> xi.
* `zeroFree_xi_limit_iff`         : that door is *equivalent* to RH (constant sequence F k = xi).
-/

namespace RH.ConnectLeeYang.XiHub -- MOVE: was `namespace RH.ConnectLeeYang`; nested because nine of its names are in RealZeroDoor, NoGoXi and a Theorems statement

open Complex Filter Topology
open RH.Thesis.Xi (xi)

/-! ## ξ basics (copied from the thesis `Xi.lean`, namespace fixed) -/

theorem xi_differentiable : Differentiable ℂ xi := by
  unfold xi
  exact (((differentiable_id.mul (differentiable_id.sub_const 1)).div_const 2).mul
    differentiable_completedZeta₀).add_const _

@[simp] theorem xi_zero : xi 0 = 1 / 2 := by simp [xi]

@[simp] theorem xi_one : xi 1 = 1 / 2 := by simp [xi]

theorem xi_eq_completed {s : ℂ} (hs0 : s ≠ 0) (hs1 : s ≠ 1) :
    xi s = s * (s - 1) / 2 * completedRiemannZeta s := by
  rw [completedRiemannZeta_eq, xi]
  have h1s : (1 : ℂ) - s ≠ 0 := sub_ne_zero.mpr (Ne.symm hs1)
  field_simp
  ring

theorem xi_zero_iff (ρ : ℂ) : xi ρ = 0 ↔ RH.Thesis.IsNontrivialZero ρ := by
  unfold RH.Thesis.IsNontrivialZero
  rcases eq_or_ne ρ 0 with rfl | hρ0
  · constructor
    · intro h
      rw [xi_zero] at h
      norm_num at h
    · rintro ⟨-, h, -⟩
      simp at h
  rcases eq_or_ne ρ 1 with rfl | hρ1
  · constructor
    · intro h
      rw [xi_one] at h
      norm_num at h
    · rintro ⟨-, -, h⟩
      simp at h
  · rw [xi_eq_completed hρ0 hρ1]
    have hne : (ρ * (ρ - 1) / 2 : ℂ) ≠ 0 :=
      div_ne_zero (mul_ne_zero hρ0 (sub_ne_zero.mpr hρ1)) two_ne_zero
    constructor
    · intro h
      rcases mul_eq_zero.mp h with h1 | hcz
      · exact absurd h1 hne
      · have hζ : riemannZeta ρ = 0 := by
          rw [riemannZeta_def_of_ne_zero hρ0, hcz, zero_div]
        refine ⟨hζ, ?_, ?_⟩
        · by_contra hle
          push_neg at hle
          have hcz' : completedRiemannZeta (1 - ρ) = 0 :=
            (completedRiemannZeta_one_sub ρ).trans hcz
          have h1ρ_ne : (1 : ℂ) - ρ ≠ 0 := sub_ne_zero.mpr hρ1.symm
          have hζ' : riemannZeta (1 - ρ) = 0 := by
            rw [riemannZeta_def_of_ne_zero h1ρ_ne, hcz', zero_div]
          have hre : (1 : ℝ) ≤ (1 - ρ).re := by
            rw [Complex.sub_re, Complex.one_re]
            linarith
          exact riemannZeta_ne_zero_of_one_le_re hre hζ'
        · by_contra hge
          push_neg at hge
          exact riemannZeta_ne_zero_of_one_le_re hge hζ
    · rintro ⟨hζ, hre0, hre1⟩
      have hGne : Gammaℝ ρ ≠ 0 := Gammaℝ_ne_zero_of_re_pos hre0
      have hdef := riemannZeta_def_of_ne_zero hρ0
      rw [hζ] at hdef
      have hcz : completedRiemannZeta ρ = 0 :=
        (div_eq_zero_iff.mp hdef.symm).resolve_right hGne
      rw [mul_eq_zero]
      right
      exact hcz

/-! ## New: ξ against the leaf -/

/-- ξ(2) = Λ(2) = Γℝ(2) ζ(2) ≠ 0. -/
theorem xi_two_ne_zero : xi 2 ≠ 0 := by
  rw [Ne, xi_zero_iff]
  rintro ⟨-, -, h⟩
  norm_num at h

/-- Away from `Re s ≥ 1`... ζ-zeros right of the line are ξ-zeros. -/
theorem xi_eq_zero_of_zeta_zero {s : ℂ} (hs : 1 / 2 < s.re) (hz : riemannZeta s = 0) : xi s = 0 := by
  rw [xi_zero_iff]
  refine ⟨hz, by linarith, ?_⟩
  by_contra h
  push_neg at h
  exact riemannZeta_ne_zero_of_one_le_re h hz

/-- ξ-zeros are ζ-zeros (the other direction of `xi_eq_zero_of_zeta_zero`). -/
theorem zeta_eq_zero_of_xi_zero {s : ℂ} (hz : xi s = 0) : riemannZeta s = 0 :=
  ((xi_zero_iff s).1 hz).1

/-- **Leaf <-> ξ is zero-free on Re s > 1/2.** -/
theorem leaf_iff_xi_zeroFree :
    RH.Hub.Leaf ↔ ∀ s : ℂ, 1 / 2 < s.re → xi s ≠ 0 := by
  constructor
  · intro h s hs hxi
    exact h s hs (zeta_eq_zero_of_xi_zero hxi)
  · intro h s hs hz
    exact h s hs (xi_eq_zero_of_zeta_zero hs hz)

/-- **Leaf <-> every zero of ξ lies on Re = 1/2** (through the sealed thesis-RH face of the hub). -/
theorem leaf_iff_xi_zeros_on_line :
    RH.Hub.Leaf ↔ ∀ s : ℂ, xi s = 0 → s.re = 1 / 2 := by
  rw [RH.Hub.leaf_iff_thesisRH]
  constructor
  · intro h s hs
    exact h s ((xi_zero_iff s).1 hs)
  · intro h s hs
    exact h s ((xi_zero_iff s).2 hs)

/-- Pólya's normalisation: `Ξ(t) = ξ(1/2 + i t)`; the zero `t` of `Ξ` is real iff the zero `1/2 + i t` of ξ is on the line. -/
noncomputable def xiLine (t : ℂ) : ℂ := xi (1 / 2 + t * I)

theorem xiLine_differentiable : Differentiable ℂ xiLine :=
  xi_differentiable.comp ((differentiable_const _).add (differentiable_id.mul (differentiable_const _)))

/-- the substitution `t = -I (ρ - 1/2)` inverts `ρ = 1/2 + I t`. -/
theorem affine_inverse (ρ : ℂ) : (1 : ℂ) / 2 + (-I * (ρ - 1 / 2)) * I = ρ := by
  have h : (-I * (ρ - 1 / 2)) * I = -(I * I) * (ρ - 1 / 2) := by ring
  rw [h, Complex.I_mul_I]; ring

theorem affine_inverse_im (ρ : ℂ) : (-I * (ρ - 1 / 2)).im = 1 / 2 - ρ.re := by
  simp [Complex.mul_im, Complex.sub_im, Complex.sub_re]

theorem re_one_half_add_mul_I (t : ℂ) : ((1 : ℂ) / 2 + t * I).re = 1 / 2 - t.im := by
  simp [Complex.mul_re]
  ring

/-- **Leaf <-> the entire function t ↦ ξ(1/2 + it) has only real zeros** (Pólya/Laguerre form of RH). -/
theorem leaf_iff_xiLine_real_zeros :
    RH.Hub.Leaf ↔ ∀ t : ℂ, xiLine t = 0 → t.im = 0 := by
  rw [leaf_iff_xi_zeros_on_line]
  constructor
  · intro h t ht
    have := h _ ht
    rw [re_one_half_add_mul_I] at this
    linarith
  · intro h s hs
    have h1 : xiLine (-I * (s - 1 / 2)) = 0 := by
      unfold xiLine
      rw [affine_inverse]
      exact hs
    have := h _ h1
    rw [affine_inverse_im] at this
    linarith

/-- Mathlib-RH version. -/
theorem riemannHypothesis_iff_xiLine_real_zeros :
    _root_.RiemannHypothesis ↔ ∀ t : ℂ, xiLine t = 0 → t.im = 0 := by
  rw [← RH.Hub.leaf_iff_mathlibRH, leaf_iff_xiLine_real_zeros]

/-! ## The sealed Hurwitz door with L := ξ -/

/-- `L := ξ` satisfies all three L-hypotheses of the sealed Hurwitz door. -/
theorem xi_door_hyps :
    AnalyticOnNhd ℂ xi {s : ℂ | 1 / 2 < s.re} ∧ xi 2 ≠ 0 ∧
      ∀ s : ℂ, 1 / 2 < s.re → s ≠ 1 → riemannZeta s = 0 → xi s = 0 :=
  ⟨fun s _ => xi_differentiable.analyticAt s, xi_two_ne_zero,
    fun s hs _ hz => xi_eq_zero_of_zeta_zero hs hz⟩

/-- **The Hurwitz door fed with ξ.** Zero-free analytic `F k` on `Re s > 1/2` converging locally uniformly to ξ
force RH.  Only `F` and `hconv` remain; `hL`, `hL2`, `hLζ` are discharged. -/
theorem riemannHypothesis_of_zeroFree_xi_limit (F : ℕ → ℂ → ℂ)
    (hF : ∀ k, DifferentiableOn ℂ (F k) {s : ℂ | 1 / 2 < s.re})
    (hFne : ∀ k, ∀ s : ℂ, 1 / 2 < s.re → F k s ≠ 0)
    (hconv : TendstoLocallyUniformlyOn F xi atTop {s : ℂ | 1 / 2 < s.re}) :
    _root_.RiemannHypothesis :=
  RH.Hurwitz.riemannHypothesis_of_zeroFree_limit xi xi_door_hyps.1 xi_door_hyps.2.1 xi_door_hyps.2.2 F hF hFne hconv

/-- **That door is exactly RH.**  Conversely RH makes the constant sequence `F k = ξ` admissible; so the door with
`L = ξ` is a *restatement* of RH (the content is in producing the `F k`), not a reduction. -/
theorem zeroFree_xi_limit_iff :
    _root_.RiemannHypothesis ↔
      ∃ F : ℕ → ℂ → ℂ, (∀ k, DifferentiableOn ℂ (F k) {s : ℂ | 1 / 2 < s.re}) ∧
        (∀ k, ∀ s : ℂ, 1 / 2 < s.re → F k s ≠ 0) ∧
        TendstoLocallyUniformlyOn F xi atTop {s : ℂ | 1 / 2 < s.re} := by
  constructor
  · intro h
    have hleaf : RH.Hub.Leaf := (RH.Hub.leaf_iff_mathlibRH).2 h
    refine ⟨fun _ => xi, fun _ => xi_differentiable.differentiableOn, fun _ s hs =>
      (leaf_iff_xi_zeroFree.1 hleaf) s hs, ?_⟩
    intro u hu x _
    exact ⟨_, self_mem_nhdsWithin, Filter.Eventually.of_forall fun n y _ => refl_mem_uniformity hu⟩
  · rintro ⟨F, hF, hFne, hconv⟩
    exact riemannHypothesis_of_zeroFree_xi_limit F hF hFne hconv

end RH.ConnectLeeYang.XiHub -- MOVE: was `end RH.ConnectLeeYang`
