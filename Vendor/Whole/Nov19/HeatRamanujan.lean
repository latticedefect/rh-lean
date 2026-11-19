-- VENDORED from intake/raw/plans_2026-11-19/heat_step/HeatRamanujan.lean@9643fbeee (whole file, sealed as it is; source sha256 892d6302cd1214b62b8df414754e6642088e23937371de8ff359876d1876962d): only the import lines are mapped to the
-- build's modules.
-- Generator: scripts/seal_whole.py. Do not edit; regenerate.
import Mathlib
import Vendor.Whole.Nov05.EFBridge
import Vendor.Whole.Nov19.HeatStep
import Definitions.Def_RH_Thesis_Hadamard
import Definitions.Def_RH_Thesis_Zeros
import Definitions.Def_RH_Triangle_Companion
import Theorems.Thm_RH_RungRoute_xiDivisor_nonneg
import Theorems.Thm_RH_Thesis_Xi_xi_zero_iff
import Theorems.Thm_RH_riemann_hypothesis_of_zeta_ne_zero

/-!
# Heat per step joined to the Ramanujan bound

Two joins of the heat-per-step route (`RH.HeatStep`) with the bound of Ramanujan. Zero by zero: the pair `p^β + p^{1−β}` of a
zero with real part `β` meets the bound `(p^β + p^{1−β})² ≤ 4p` at a prime `p` exactly when `β = ½` (`pairSum_sq_le_iff`), where
its heat is zero (`heat_eq_zero_of_onLine`), so the Riemann hypothesis holds exactly when every zero's pair meets the bound
at every prime (`rh_iff_ramanujan_pairs`). On windows: the Riemann hypothesis, and so the heat paid at every level, gives the
record's window form of the bound at every prime and every level, `W(T_p v) ≤ 4p · W(v)` (`ramanujanBound_of_rh`,
`ramanujanBound_of_paysHeat`), the input of the Companion doors. The explicit formula's summability, stated privately in
`EFBridge`, is restated here under a public name (`explicitFormula_windows`).
-/

set_option autoImplicit false
noncomputable section

namespace RH.HeatRamanujan

open RH.Thesis RH.Thesis.Xi RH.Thesis.ExplicitFormulaWindows RH.EFBridge RH.NaturalHodge

open private RH.Thesis.Assembly.explicit_formula_windows_weighted from Vendor.Whole.Nov05.EFBridge
open private RH.Thesis.ExplicitFormulaWindows.zeroTransform from Vendor.Whole.Nov05.EFBridge

/-- The explicit formula on windows, as proved in `EFBridge`: for every window `g` of level `x > 1` the zeros' terms
`m_ρ Re ĝ(ρ)²` are summable and add up to the Weil form. Stated publicly for the joins of this file. -/
theorem explicitFormula_windows {x : ℝ} (hx : 1 < x) {g : ℝ → ℝ} (hg : IsWindow x g) :
    (Summable fun u : XiZeros => (xiDivisor u.val : ℝ) * (RH.Thesis.ExplicitFormulaWindows.zeroTransform g u.val).re) ∧
      weilForm x g = ∑' u : XiZeros, (xiDivisor u.val : ℝ) * (RH.Thesis.ExplicitFormulaWindows.zeroTransform g u.val).re :=
  RH.Thesis.Assembly.explicit_formula_windows_weighted x hx g hg

/-- On a window of level `x > 1` the terms of the zeros on the critical line, `m_ρ ĝ(γ)²`, are summable. A step of the
join of the heat route with the Ramanujan bound. -/
theorem summable_onLine {x : ℝ} (hx : 1 < x) {g : ℝ → ℝ} (hg : IsWindow x g) :
    Summable fun u : XiZeros => (if u.val.re = 1 / 2 then (xiDivisor u.val : ℝ) else 0) *
      cosTransform g u.val.im ^ 2 := by
  refine Summable.of_norm_bounded (explicitFormula_windows hx hg).1.abs fun u => ?_
  simp only [Real.norm_eq_abs]
  split_ifs with h
  · rw [zeroTransform_re_onLine hg h]
  · simp only [zero_mul, abs_zero]
    exact abs_nonneg _

/-- The pair of a zero with real part `β` at the prime base `q`: `q^β + q^{1−β}`, the eigenvalue whose local factor has the
two roots `q^β` and `q^{1−β}`. The object the Ramanujan bound is stated on in this join. -/
def pairSum (q β : ℝ) : ℝ := q ^ β + q ^ (1 - β)

/-- For `q > 0`, `q ≠ 1`, the pair meets the Ramanujan bound `(q^β + q^{1−β})² ≤ 4q` exactly when `β = ½`. The zero-by-zero
join: the bound holds exactly where the pair's heat vanishes. -/
theorem pairSum_sq_le_iff {q : ℝ} (hq : 0 < q) (hq1 : q ≠ 1) (β : ℝ) : pairSum q β ^ 2 ≤ 4 * q ↔ β = 1 / 2 := by
  have hm : q ^ β * q ^ (1 - β) = q := by
    rw [← Real.rpow_add hq]; simp
  have key : pairSum q β ^ 2 = 4 * q + (q ^ β - q ^ (1 - β)) ^ 2 := by
    unfold pairSum; nlinarith [hm]
  constructor
  · intro h
    rw [key] at h
    have h0 : (q ^ β - q ^ (1 - β)) ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
    have he : q ^ β = q ^ (1 - β) := sub_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp h0)
    have hlog := congrArg Real.log he
    rw [Real.log_rpow hq, Real.log_rpow hq] at hlog
    have hl : Real.log q ≠ 0 := by
      intro h'; rcases Real.log_eq_zero.mp h' with h'' | h'' | h''
      · linarith
      · exact hq1 h''
      · linarith
    have := mul_right_cancel₀ hl hlog
    linarith
  · rintro rfl
    rw [key]; norm_num

/-- A zero on the critical line has no heat on any window: its `sinh((Re ρ − ½) t)` is zero. The zero-by-zero join. -/
theorem heat_eq_zero_of_onLine (g : ℝ → ℝ) {ρ : ℂ} (hρ : ρ.re = 1 / 2) : RH.HeatStep.heat g ρ = 0 := by
  simp [RH.HeatStep.heat, sinhPart, hρ]

/-- Mathlib's `RiemannHypothesis` holds exactly when every zero of `ξ` has its pair within the Ramanujan bound at every
prime: `(p^{Re ρ} + p^{1 − Re ρ})² ≤ 4p`. The zero-by-zero join of the Riemann hypothesis with the walk's bound. -/
theorem rh_iff_ramanujan_pairs : _root_.RiemannHypothesis ↔
    ∀ u : XiZeros, ∀ p : ℕ, p.Prime → pairSum p u.val.re ^ 2 ≤ 4 * p := by
  constructor
  · intro hRH u p hp
    obtain ⟨hz, h0, h1⟩ := (xi_zero_iff u.val).1 u.property
    have hre : u.val.re = 1 / 2 := by
      refine hRH u.val hz ?_ ?_
      · rintro ⟨n, hn⟩
        have := congrArg Complex.re hn
        simp at this
        have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        linarith
      · rintro h'
        rw [h'] at h1; norm_num at h1
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
    have hp1 : (p : ℝ) ≠ 1 := by exact_mod_cast hp.one_lt.ne'
    exact (pairSum_sq_le_iff hp0 hp1 _).2 hre
  · intro h
    apply RH.riemann_hypothesis_of_zeta_ne_zero
    intro s hs hz
    have hs1 : s.re < 1 := by
      by_contra hge; exact riemannZeta_ne_zero_of_one_le_re (not_lt.1 hge) hz
    have hxi : xi s = 0 := (xi_zero_iff s).2 ⟨hz, by linarith, hs1⟩
    have h2 := h ⟨s, hxi⟩ 2 Nat.prime_two
    have := (pairSum_sq_le_iff (q := (2 : ℕ)) (by norm_num) (by norm_num) _).1 (by exact_mod_cast h2)
    simp at this
    linarith

/-- **Heat paid gives the Ramanujan bound on windows.** Under the Riemann hypothesis, at every prime `p` and level `y > 1`,
every window `v` of level `y` whose Hecke image `T_p v` is also a window has `W(T_p v) ≤ 4p · W(v)`: every zero pays the
square `ĝ(γ)²`, and the Hecke step multiplies it by `4p cos²(γ log p) ≤ 4p`. This is `RH.Companion.RamanujanBound`, the
input of the Companion doors. -/
theorem ramanujanBound_of_rh (hRH : _root_.RiemannHypothesis) : RH.Companion.RamanujanBound := by
  intro p hp y hy v hv hTv _
  have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  rw [weilForm_eq_onLine_add_offLine hy hTv, weilForm_eq_onLine_add_offLine hy hv, offLine_zero_of_rh hRH,
    offLine_zero_of_rh hRH, add_zero, add_zero]
  have hS := summable_onLine hy hv
  have hle : ∀ u : XiZeros,
      (if u.val.re = 1 / 2 then (xiDivisor u.val : ℝ) else 0) * cosTransform (heckeW p v) u.val.im ^ 2 ≤
        4 * p * ((if u.val.re = 1 / 2 then (xiDivisor u.val : ℝ) else 0) * cosTransform v u.val.im ^ 2) := by
    intro u
    have ha0 : 0 ≤ (if u.val.re = 1 / 2 then (xiDivisor u.val : ℝ) else 0) := by
      split_ifs
      · exact RH.RungRoute.xiDivisor_nonneg u
      · exact le_rfl
    rw [RH.Plans.Hammer.NaturalOfMeasure.cosTransform_heckeW hv p u.val.im,
      show ∀ c t : ℝ, (2 * Real.sqrt p * c * t) ^ 2 = 4 * Real.sqrt p ^ 2 * c ^ 2 * t ^ 2 from fun c t => by ring,
      Real.sq_sqrt hp0]
    have hc := Real.cos_sq_le_one (u.val.im * Real.log p)
    have hn : 0 ≤ (if u.val.re = 1 / 2 then (xiDivisor u.val : ℝ) else 0) * cosTransform v u.val.im ^ 2 :=
      mul_nonneg ha0 (sq_nonneg _)
    have hc0 := sq_nonneg (Real.cos (u.val.im * Real.log p))
    nlinarith [mul_le_mul_of_nonneg_right hc hn]
  have hS' := hS.mul_left (4 * (p : ℝ))
  have hT := Summable.of_nonneg_of_le (fun u => ?_) hle hS'
  · calc _ ≤ _ := hT.tsum_le_tsum hle hS'
      _ = _ := tsum_mul_left
  · refine mul_nonneg ?_ (sq_nonneg _)
    split_ifs
    · exact RH.RungRoute.xiDivisor_nonneg u
    · exact le_rfl

/-- **Heat per step gives the Ramanujan bound.** If at every integer level `n ≥ 4` every zero off the line pays its heat with
its own cold, the window form of the Ramanujan bound holds at every prime and every level. The join of the heat-per-step
route (`RH.HeatStep.riemannHypothesis_of_paysHeat`) with the Companion doors' input. -/
theorem ramanujanBound_of_paysHeat (h : ∀ n : ℕ, 4 ≤ n → RH.HeatStep.PaysHeatAt n) : RH.Companion.RamanujanBound :=
  ramanujanBound_of_rh (RH.HeatStep.riemannHypothesis_of_paysHeat h)

end RH.HeatRamanujan

#print axioms RH.HeatRamanujan.pairSum_sq_le_iff
#print axioms RH.HeatRamanujan.rh_iff_ramanujan_pairs
#print axioms RH.HeatRamanujan.ramanujanBound_of_rh
#print axioms RH.HeatRamanujan.ramanujanBound_of_paysHeat
