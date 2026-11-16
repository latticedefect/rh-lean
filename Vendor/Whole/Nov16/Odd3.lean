-- VENDORED from intake/raw/plans_2026-11-16/odd_sector_three/Odd3.lean@1dd5935a9 (whole file, sealed as it is; source sha256 0865ec5e1a541f12ae91aa688dbfb77040021d469c1817953fafe6fc0a37080f): only the import lines are mapped to the
-- build's modules.
-- Generator: scripts/seal_whole.py. Do not edit; regenerate.
-- rh-lean's own (2026-11-16). Builds on `ThreeForm`, `DiagModes`, `Cert3` (this folder) and `OddSector`, `Parity`
-- (`plans_2026-11-12/door_h3_level_two/`). Compile with `test.sh`. Intake only: not built, not in the DAG.
import Vendor.Whole.Nov16.ThreeForm
import Vendor.Whole.Nov16.DiagModes
import Vendor.Whole.Nov16.Cert3

/-!
# The odd sector of the door's form at level 3

**`oddBound_three : OddBound 3 (1/200000)`**: every odd vector `u` on every `{−N, …, N}` has `u·u/200000 ≤ u·Q_N u` for
`Q = qWeil 3`. The proof: the diagonal lower bound `form_three_ge'` with one diagonal function; the free term `t(−1)^k` (it
does not change the form, `Σ_k ‖f̂_k‖² (−1)^k = Φ(L)/(4L) = 0`, `hasSum_coef_alt`) turns the two tail constants `δ_9`, `δ_10`
into one, `δ̄ = dbar3`; the entries from below mode by mode (`diag_ge_1` … `diag_ge_16`), by symmetry (`dEntry_neg`) and in the
tail (`dEntry_tail`); the low modes `k = 1 … 8` by the Bessel certificate `low_modes3`; so `u·Q_N u ≥ 2(δ̄ − λ) u·u` with
`2(δ̄ − λ) = 5.26·10⁻⁶`. On the path: the odd sector at level 3, pole term included; with the stationary form it is the
hypothesis `OddPos 3` of the Levinson door.
-/

set_option autoImplicit false
noncomputable section

namespace RH.OddThree

open MeasureTheory RH.ConnesVS RH.ConnesVSQuad RH.DoorH3 Finset Matrix

lemma abs_poleCos_three_le (k : ℤ) : |poleCos (Real.log 3) k| ≤ 3 := by
  rw [poleCos_three]
  have hs := inv_sqrt3_le
  have hs0 : 0 ≤ (Real.sqrt 3)⁻¹ := by positivity
  have hd : 1 ≤ 1 + 4 * (Real.pi * k / Real.log 3) ^ 2 := by nlinarith [sq_nonneg (Real.pi * k / Real.log 3)]
  rw [abs_div, abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ 4 * (Real.sqrt 3)⁻¹), abs_zpow, abs_neg, abs_one,
    _root_.one_zpow, mul_one, abs_of_pos (by linarith)]
  rw [div_le_iff₀ (by linarith)]
  nlinarith

/-- **The diagonal lower bound with one diagonal function.** For bounded `e` with `e k ≤ dEntry k` for every `k`,
`4L Σ_k ‖f̂_k‖² e_k ≤ v·Q_N v`, `L = log 3`. -/
theorem form_three_ge' {N : ℕ} (v : Idx N → ℝ) (e : ℤ → ℝ) {B : ℝ} (heB : ∀ k, |e k| ≤ B)
    (he : ∀ k, e k ≤ dEntry k) :
    4 * Real.log 3 * ∑' k, coef (Real.log 3) v k * e k ≤ v ⬝ᵥ trunc (qWeil 3) N *ᵥ v := by
  set ρ : ℤ → ℝ := fun k => -(Real.log 2 / Real.sqrt 2) * Real.cos (Real.pi * k * Real.log 2 / Real.log 3) with hρ
  set ω : ℤ → ℝ := fun k => 2 * (e k - cArch (Real.log 3) - poleCos (Real.log 3) k - ρ k) with hω
  have hS : |Real.log 2 / Real.sqrt 2| ≤ 1 := by
    have := S_bounds
    rw [abs_le]; constructor <;> nlinarith
  have hρB : ∀ k, |ρ k| ≤ 1 := fun k => by
    simp only [hρ]; rw [abs_mul, abs_neg]
    calc |Real.log 2 / Real.sqrt 2| * |Real.cos (Real.pi * k * Real.log 2 / Real.log 3)| ≤ 1 * 1 :=
          mul_le_mul hS (Real.abs_cos_le_one _) (abs_nonneg _) zero_le_one
      _ = 1 := by ring
  set B' := 2 * (|B| + |cArch (Real.log 3)| + 3 + 1) + 3 + 1 with hB'
  have hωB : ∀ k, |ω k| ≤ B' := fun k => by
    simp only [hω]
    have h1 := heB k; have h2 := abs_poleCos_three_le k; have h3 := hρB k
    have hB0 : B ≤ |B| := le_abs_self B
    rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    have : |e k - cArch (Real.log 3) - poleCos (Real.log 3) k - ρ k| ≤ |B| + |cArch (Real.log 3)| + 3 + 1 := by
      calc |e k - cArch (Real.log 3) - poleCos (Real.log 3) k - ρ k|
          ≤ |e k| + |cArch (Real.log 3)| + |poleCos (Real.log 3) k| + |ρ k| := by
            have := abs_sub (e k - cArch (Real.log 3) - poleCos (Real.log 3) k) (ρ k)
            have := abs_sub (e k - cArch (Real.log 3)) (poleCos (Real.log 3) k)
            have := abs_sub (e k) (cArch (Real.log 3))
            linarith
        _ ≤ |B| + |cArch (Real.log 3)| + 3 + 1 := by linarith
    simp only [hB']; linarith [abs_nonneg B, abs_nonneg (cArch (Real.log 3))]
  have hπB : ∀ k, |poleCos (Real.log 3) k| ≤ B' := fun k => by
    have := abs_poleCos_three_le k; simp only [hB']; linarith [abs_nonneg B, abs_nonneg (cArch (Real.log 3))]
  have hρB' : ∀ k, |ρ k| ≤ B' := fun k => by
    have := hρB k; simp only [hB']; linarith [abs_nonneg B, abs_nonneg (cArch (Real.log 3))]
  have hωle : ∀ k, ω k ≤ levyCos (Real.log 3) k := fun k => by
    have := he k; simp only [hω, hρ]; unfold dEntry at this; linarith
  have H := form_three_ge v (cArch (Real.log 3)) le_rfl ω (poleCos (Real.log 3)) ρ hωB hπB hρB' hωle
    (fun k => le_rfl) (fun k => by simp only [hρ]; exact le_rfl)
  have e1 : (fun k => coef (Real.log 3) v k * (cArch (Real.log 3) + ω k / 2 + poleCos (Real.log 3) k + ρ k))
      = fun k => coef (Real.log 3) v k * e k := by
    funext k; simp only [hω]; ring
  rw [e1] at H
  exact H

/-- `Σ_k ‖f̂_k‖² (−1)^k = 0`: `Φ(L) = 0`. -/
lemma hasSum_coef_alt {L : ℝ} (hL : 0 < L) {N : ℕ} (v : Idx N → ℝ) :
    HasSum (fun k : ℤ => coef L v k * (-1 : ℝ) ^ k) 0 := by
  have h := hasSum_phiV hL hL.le le_rfl v
  rw [phiV_end hL] at h
  have h2 := h.div_const (4 * L)
  rw [zero_div] at h2
  refine h2.congr_fun fun k => ?_
  have hc : Real.cos (Real.pi * k * L / L) = (-1 : ℝ) ^ k := by
    rw [show Real.pi * k * L / L = (k : ℝ) * Real.pi by field_simp, Real.cos_int_mul_pi]
  rw [hc]
  field_simp

/-- `dEntry` is even in `k`. -/
lemma dEntry_neg (k : ℤ) : dEntry (-k) = dEntry k := by
  simp only [dEntry, levyCos, poleCos, Int.cast_neg, mul_neg, neg_mul, neg_div, Real.cos_neg]

/-- **The tail.** For `k ≥ 17`, `dEntry k ≥ 1/2`. -/
lemma dEntry_tail {k : ℤ} (hk : 17 ≤ k) : (1 / 2 : ℝ) ≤ dEntry k := by
  rw [dEntry_eq]
  have hk0 : (0 : ℤ) ≤ k := by omega
  have hkr : (17 : ℝ) ≤ k := by exact_mod_cast hk
  have hL := log3_pos
  have hκ := archKernel_mode_ge 16 (by decide)
  simp only [hTab, rTab, K0LO] at hκ
  have hmono : RH.Thesis.archKernel (Real.pi * ((16 : ℕ) : ℝ) / Real.log 3) ≤ RH.Thesis.archKernel (Real.pi * k / Real.log 3) :=
    archKernel_mono' (by positivity) (by
      apply div_le_div_of_nonneg_right _ hL.le
      push_cast
      nlinarith [Real.pi_pos])
  have hS := S_bounds
  have hcos : Real.cos (Real.pi * k * Real.log 2 / Real.log 3) ≤ 1 := Real.cos_le_one _
  have hS0 : 0 ≤ Real.log 2 / Real.sqrt 2 := by positivity
  have hprime : -(Real.log 2 / Real.sqrt 2) ≤ -(Real.log 2 / Real.sqrt 2 * Real.cos (Real.pi * k * Real.log 2 / Real.log 3)) := by
    nlinarith
  -- `W₁₇ ≤ ω²`
  have hW : ((314159265358979323846 / 100000000000000000000 : ℝ) * 17 / (109861228866810969141 / 100000000000000000000)) ^ 2
      ≤ (Real.pi * k / Real.log 3) ^ 2 := by
    refine le_trans ?_ (om_sq k hk0).1
    apply pow_le_pow_left₀ (by norm_num)
    apply div_le_div_of_nonneg_right _ (by norm_num)
    nlinarith
  rcases Int.even_or_odd k with he | ho
  · have hser := series_ge_even he (s := 0) (W := (Real.pi * k / Real.log 3) ^ 2) le_rfl (by positivity) le_rfl 0
    have hpol := pole_ge_even' he (s := 0) (W := (Real.pi * k / Real.log 3) ^ 2) le_rfl (by positivity) le_rfl
    simp only [Finset.range_zero, Finset.sum_empty, mul_zero, zero_div] at hser hpol
    norm_num at hκ hS ⊢
    linarith
  · have hser := series_ge_odd ho (s := (14433756729740644113 / 25000000000000000000 : ℝ)) inv_sqrt3_le (by positivity) hW 8
    have hpol := pole_ge_odd' ho (s := (14433756729740644113 / 25000000000000000000 : ℝ)) inv_sqrt3_le (by positivity) hW
    have hsv : (-1 / 1000 : ℝ) ≤ -(∑ m ∈ Finset.range 8, (14433756729740644113 / 25000000000000000000 : ℝ) * (1 / 9) ^ m * aE m /
        (aE m ^ 2 + ((314159265358979323846 / 100000000000000000000 : ℝ) * 17 / (109861228866810969141 / 100000000000000000000)) ^ 2)
        + (14433756729740644113 / 25000000000000000000 : ℝ) * (1 / 9) ^ 8 * (9 / 8) / aE 8) := by
      norm_num [aE, Finset.sum_range_succ]
    have hpv : (-1 / 1000 : ℝ) ≤ -(4 * (14433756729740644113 / 25000000000000000000 : ℝ) /
        (1 + 4 * ((314159265358979323846 / 100000000000000000000 : ℝ) * 17 / (109861228866810969141 / 100000000000000000000)) ^ 2)) := by
      norm_num
    norm_num at hκ hS ⊢
    linarith

/-! ## The diagonal of the certificate -/

/-- `δ_9` and `δ_10` (`diag_ge_9`, `diag_ge_10`) and the free term `t = (δ_9 − δ_10)/2`. -/
def del9 : ℝ := (88576436817443 / 200000000000000 : ℝ)
def del10 : ℝ := (241290408860871 / 500000000000000 : ℝ)
def tAlt : ℝ := (del9 - del10) / 2

/-- The certificate's diagonal: `δ̄ − m_{|k|−1}` on the low modes, `δ̄` above, anything at `k = 0` (`‖f̂_0‖² = 0`). -/
def eDiag (k : ℤ) : ℝ :=
  if k = 0 then dEntry 0 + tAlt else if k.natAbs ≤ 8 then dbar3 - m3 (k.natAbs - 1) else dbar3

lemma dEntry_natAbs (k : ℤ) : dEntry k = dEntry (k.natAbs : ℤ) := by
  rcases Int.natAbs_eq k with h | h
  · nth_rewrite 1 [h]; rfl
  · nth_rewrite 1 [h]; exact dEntry_neg _

lemma neg_one_zpow_natAbs (k : ℤ) : (-1 : ℝ) ^ k = (-1 : ℝ) ^ (k.natAbs : ℤ) := by
  rcases Int.even_or_odd k with h | h
  · rw [h.neg_one_zpow, ((Int.even_coe_nat _).mpr (Int.natAbs_even.mpr h)).neg_one_zpow]
  · rw [h.neg_one_zpow, ((Int.odd_coe_nat _).mpr (Int.natAbs_odd.mpr h)).neg_one_zpow]

lemma eDiag_le (k : ℤ) : eDiag k ≤ dEntry k + tAlt * (-1 : ℝ) ^ k := by
  unfold eDiag
  split_ifs with h0 h8
  · subst h0; simp
  · rw [dEntry_natAbs k, neg_one_zpow_natAbs k]
    have hn1 : 1 ≤ k.natAbs := Int.natAbs_pos.mpr h0
    generalize k.natAbs = n at h8 hn1 ⊢
    interval_cases n
    · have := diag_ge_1; simp only [m3, dbar3, tAlt, del9, del10]; norm_num at this ⊢; linarith
    · have := diag_ge_2; simp only [m3, dbar3, tAlt, del9, del10]; norm_num at this ⊢; linarith
    · have := diag_ge_3; simp only [m3, dbar3, tAlt, del9, del10]; norm_num at this ⊢; linarith
    · have := diag_ge_4; simp only [m3, dbar3, tAlt, del9, del10]; norm_num at this ⊢; linarith
    · have := diag_ge_5; simp only [m3, dbar3, tAlt, del9, del10]; norm_num at this ⊢; linarith
    · have := diag_ge_6; simp only [m3, dbar3, tAlt, del9, del10]; norm_num at this ⊢; linarith
    · have := diag_ge_7; simp only [m3, dbar3, tAlt, del9, del10]; norm_num at this ⊢; linarith
    · have := diag_ge_8; simp only [m3, dbar3, tAlt, del9, del10]; norm_num at this ⊢; linarith
  · rw [dEntry_natAbs k, neg_one_zpow_natAbs k]
    generalize k.natAbs = n at h8 ⊢
    rw [not_le] at h8
    by_cases h16 : n ≤ 16
    · interval_cases n
      · have := diag_ge_9; simp only [dbar3, tAlt, del9, del10]; norm_num at this ⊢; linarith
      · have := diag_ge_10; simp only [dbar3, tAlt, del9, del10]; norm_num at this ⊢; linarith
      · have := diag_ge_11; simp only [dbar3, tAlt, del9, del10]; norm_num at this ⊢; linarith
      · have := diag_ge_12; simp only [dbar3, tAlt, del9, del10]; norm_num at this ⊢; linarith
      · have := diag_ge_13; simp only [dbar3, tAlt, del9, del10]; norm_num at this ⊢; linarith
      · have := diag_ge_14; simp only [dbar3, tAlt, del9, del10]; norm_num at this ⊢; linarith
      · have := diag_ge_15; simp only [dbar3, tAlt, del9, del10]; norm_num at this ⊢; linarith
      · have := diag_ge_16; simp only [dbar3, tAlt, del9, del10]; norm_num at this ⊢; linarith
    · have ht := dEntry_tail (k := (n : ℤ)) (by omega)
      rcases Int.even_or_odd (n : ℤ) with he | ho
      · rw [he.neg_one_zpow]; simp only [dbar3, tAlt, del9, del10]; norm_num; linarith
      · rw [ho.neg_one_zpow]; simp only [dbar3, tAlt, del9, del10]; norm_num; linarith

lemma abs_m3_le (j : ℕ) : |m3 j| ≤ 1 := by
  unfold m3; split <;> norm_num [abs_le]

lemma abs_eDiag_le (k : ℤ) : |eDiag k| ≤ |dEntry 0| + 10 := by
  unfold eDiag
  have ht : |tAlt| ≤ 1 := by unfold tAlt del9 del10; norm_num [abs_le]
  have hd : |dbar3| ≤ 1 := by unfold dbar3; norm_num [abs_le]
  split_ifs
  · calc |dEntry 0 + tAlt| ≤ |dEntry 0| + |tAlt| := abs_add_le _ _
      _ ≤ |dEntry 0| + 10 := by linarith
  · have := abs_m3_le (k.natAbs - 1)
    calc |dbar3 - m3 (k.natAbs - 1)| ≤ |dbar3| + |m3 (k.natAbs - 1)| := abs_sub _ _
      _ ≤ |dEntry 0| + 10 := by linarith [abs_nonneg (dEntry 0)]
  · linarith [abs_nonneg (dEntry 0)]

/-- **The odd sector at level 3.** Every odd vector `u` (`u (−i) = −u i`) on every `{−N, …, N}` has
`u·u/200000 ≤ u·Q_N u`, `Q = qWeil 3`. On the path: the odd sector of the door's form at level 3, pole term included. -/
theorem oddBound_three : OddBound 3 (1 / 200000) := by
  intro N u hu
  set L := Real.log 3 with hLdef
  have hL : 0 < L := Real.log_pos (by norm_num)
  have heB : ∀ k : ℤ, |eDiag k - tAlt * (-1 : ℝ) ^ k| ≤ |dEntry 0| + 11 := fun k => by
    have h1 := abs_eDiag_le k
    have ht : |tAlt| ≤ 1 := by unfold tAlt del9 del10; norm_num [abs_le]
    have h2 : |tAlt * (-1 : ℝ) ^ k| ≤ 1 := by
      rw [abs_mul, abs_zpow, abs_neg, abs_one, _root_.one_zpow, mul_one]; exact ht
    calc |eDiag k - tAlt * (-1 : ℝ) ^ k| ≤ |eDiag k| + |tAlt * (-1 : ℝ) ^ k| := abs_sub _ _
      _ ≤ |dEntry 0| + 11 := by linarith
  have H := form_three_ge' u (fun k => eDiag k - tAlt * (-1 : ℝ) ^ k) heB (fun k => by have := eDiag_le k; linarith)
  refine le_trans ?_ H
  set c := coef L u with hc
  have hsum : HasSum c ((u ⬝ᵥ u) / (2 * L)) := hasSum_coef hL u
  have halt : HasSum (fun k => c k * (-1 : ℝ) ^ k) 0 := hasSum_coef_alt hL u
  -- the finite part `f k = c_k (eDiag k − δ̄)`, supported in `[−8, 8]`
  set f : ℤ → ℝ := fun k => c k * (eDiag k - dbar3) with hf
  have hf_supp : ∀ k ∉ Finset.Icc (-8 : ℤ) 8, f k = 0 := by
    intro k hk
    have hk' : ¬ k.natAbs ≤ 8 := by
      simp only [Finset.mem_Icc, not_and_or, not_le] at hk; omega
    have hk0 : k ≠ 0 := by omega
    simp only [hf, eDiag, if_neg hk0, if_neg hk', sub_self, mul_zero]
  have hfs : Summable f := summable_of_ne_finset_zero (s := Finset.Icc (-8 : ℤ) 8) fun k hk => hf_supp k hk
  have hsplit : ∑' k, c k * (eDiag k - tAlt * (-1 : ℝ) ^ k)
      = dbar3 * ((u ⬝ᵥ u) / (2 * L)) + ∑' k, f k := by
    have e1 : (fun k => c k * (eDiag k - tAlt * (-1 : ℝ) ^ k))
        = fun k => (dbar3 * c k + f k) - tAlt * (c k * (-1 : ℝ) ^ k) := by
      funext k; simp only [hf]; ring
    rw [e1, Summable.tsum_sub ((hsum.summable.mul_left dbar3).add hfs) (halt.summable.mul_left tAlt),
      Summable.tsum_add (hsum.summable.mul_left dbar3) hfs, tsum_mul_left, tsum_mul_left, hsum.tsum_eq,
      halt.tsum_eq, mul_zero, sub_zero]
  rw [hsplit, tsum_eq_sum (s := Finset.Icc (-8 : ℤ) 8) fun k hk => hf_supp k hk]
  -- the coefficients through `ψ_k`
  set A : ℕ → ℝ := fun k => ∫ x in (0:ℝ)..L, hOdd L u x * psi L k x with hA
  have hX := low_modes3 u hu
  set X := ∑ j ∈ Finset.range 8, m3 j * (∫ x in (0:ℝ)..Real.log 3, hOdd (Real.log 3) u x * psi (Real.log 3) (j + 1) x) ^ 2
    with hXdef
  have hc0 : c 0 = 0 := coef_odd_zero hL hu
  have hcp := fun k : ℕ => (coef_odd_psi hL hu k).1
  have hcn := fun k : ℕ => (coef_odd_psi hL hu k).2
  have hfin : ∑ k ∈ Finset.Icc (-8 : ℤ) 8, f k = -X / (2 * L ^ 2) := by
    have hIcc : Finset.Icc (-8 : ℤ) 8 = {-8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8} := by decide
    rw [hIcc]
    simp only [Finset.sum_insert (by decide : (-8 : ℤ) ∉ ({-7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8} : Finset ℤ)),
      Finset.sum_insert (by decide : (-7 : ℤ) ∉ ({-6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8} : Finset ℤ)),
      Finset.sum_insert (by decide : (-6 : ℤ) ∉ ({-5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8} : Finset ℤ)),
      Finset.sum_insert (by decide : (-5 : ℤ) ∉ ({-4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8} : Finset ℤ)),
      Finset.sum_insert (by decide : (-4 : ℤ) ∉ ({-3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8} : Finset ℤ)),
      Finset.sum_insert (by decide : (-3 : ℤ) ∉ ({-2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8} : Finset ℤ)),
      Finset.sum_insert (by decide : (-2 : ℤ) ∉ ({-1, 0, 1, 2, 3, 4, 5, 6, 7, 8} : Finset ℤ)),
      Finset.sum_insert (by decide : (-1 : ℤ) ∉ ({0, 1, 2, 3, 4, 5, 6, 7, 8} : Finset ℤ)),
      Finset.sum_insert (by decide : (0 : ℤ) ∉ ({1, 2, 3, 4, 5, 6, 7, 8} : Finset ℤ)),
      Finset.sum_insert (by decide : (1 : ℤ) ∉ ({2, 3, 4, 5, 6, 7, 8} : Finset ℤ)),
      Finset.sum_insert (by decide : (2 : ℤ) ∉ ({3, 4, 5, 6, 7, 8} : Finset ℤ)),
      Finset.sum_insert (by decide : (3 : ℤ) ∉ ({4, 5, 6, 7, 8} : Finset ℤ)),
      Finset.sum_insert (by decide : (4 : ℤ) ∉ ({5, 6, 7, 8} : Finset ℤ)),
      Finset.sum_insert (by decide : (5 : ℤ) ∉ ({6, 7, 8} : Finset ℤ)),
      Finset.sum_insert (by decide : (6 : ℤ) ∉ ({7, 8} : Finset ℤ)),
      Finset.sum_insert (by decide : (7 : ℤ) ∉ ({8} : Finset ℤ)), Finset.sum_singleton]
    have q : ∀ j : ℕ, c j = A j ^ 2 / (4 * L ^ 2) ∧ c (-(j : ℤ)) = A j ^ 2 / (4 * L ^ 2) := fun j => ⟨hcp j, hcn j⟩
    have p1 := q 1; have p2 := q 2; have p3 := q 3; have p4 := q 4
    have p5 := q 5; have p6 := q 6; have p7 := q 7; have p8 := q 8
    push_cast at p1 p2 p3 p4 p5 p6 p7 p8
    simp only [hf, hc0, p1.1, p1.2, p2.1, p2.2, p3.1, p3.2, p4.1, p4.2, p5.1, p5.2, p6.1, p6.2, p7.1, p7.2, p8.1, p8.2]
    simp only [hXdef, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, eDiag, hA]
    norm_num [m3]
    field_simp
    ring
  rw [hfin]
  have huu : 0 ≤ u ⬝ᵥ u := Finset.sum_nonneg fun i _ => mul_self_nonneg (u i)
  have e1 : 4 * L * (dbar3 * ((u ⬝ᵥ u) / (2 * L)) + -X / (2 * L ^ 2)) = 2 * dbar3 * (u ⬝ᵥ u) - 2 * (X / L) := by
    field_simp; ring
  have e2 : X / L ≤ lam3 * (u ⬝ᵥ u) := by
    rw [div_le_iff₀ hL]; linarith
  rw [e1]
  have hc : (1 / 200000 : ℝ) ≤ 2 * dbar3 - 2 * lam3 := by unfold dbar3 lam3; norm_num
  nlinarith

end RH.OddThree

#print axioms RH.OddThree.form_three_ge'
#print axioms RH.OddThree.hasSum_coef_alt
#print axioms RH.OddThree.dEntry_tail
#print axioms RH.OddThree.eDiag_le
#print axioms RH.OddThree.oddBound_three
