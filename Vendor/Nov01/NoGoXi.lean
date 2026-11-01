-- VENDORED from intake/raw/plans_2026-11-01/connect_leeyang/NoGoXi.lean@ccc75e8 (whole file; namespace RH.ConnectLeeYang): the module laid out at Gate A as Plans.Nov01.NoGoXi, minus the
-- declarations frozen in [], namespaces {'ClassicalRH': 'RH.Thesis', 'RHClose': 'RH.Thesis', 'RiemannHypothesis': 'RH.Thesis', 'Framework': 'RH.Thesis.Framework', 'RicciBrandt167': 'RH.Thesis.RicciBrandt167'} applied, node theorems renamed `_vendored`.
-- Generator: scripts/pipeline/vendor.py unit23w2. Do not edit; regenerate.
import Definitions.Def_RH_LeeYangHurwitz_Stage
import Definitions.Def_RH_Thesis_Xi
import Definitions.Def_RH_PhotonRenorm_HeckePoly
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Topology.Algebra.Order.Floor

/-!
# NoGoXi — the Lee–Yang stages never converge to ξ

The stages `stage a N = ∏_{p<N} (heckePoly (a p) p)⁻¹` (with the Ramanujan–Hasse bound `a p ^ 2 ≤ 4 p`) are
uniformly bounded on the real ray `s ≥ 4` (by `exp (∑' 4 / n ^ 3)`), whereas the entire function ξ is unbounded on
the even integers (`ξ(2m) ≥ m! / π ^ m → ∞`).  Hence `stage a` cannot converge to ξ locally uniformly on `Re s > 1/2`.

`xi_eq_completed` is copied verbatim from `XiHub.lean` (that file is not a module).
-/

namespace RH.ConnectLeeYang

open Complex Filter Topology
open RH.Thesis.Xi (xi)
open RH.LeeYangHurwitz RH.PhotonRenorm

/-! ## ξ basics (verbatim from `XiHub.lean`) -/

theorem xi_eq_completed {s : ℂ} (hs0 : s ≠ 0) (hs1 : s ≠ 1) :
    xi s = s * (s - 1) / 2 * completedRiemannZeta s := by
  rw [completedRiemannZeta_eq, xi]
  have h1s : (1 : ℂ) - s ≠ 0 := sub_ne_zero.mpr (Ne.symm hs1)
  field_simp
  ring

/-! ## ξ is unbounded along the even integers -/

lemma zeta_nat_real {k : ℕ} (hk : 2 ≤ k) : ∃ z : ℝ, 1 ≤ z ∧ riemannZeta (k : ℂ) = z := by
  refine ⟨∑' n : ℕ, 1 / (n : ℝ) ^ k, ?_, ?_⟩
  · have hs : Summable (fun n : ℕ => 1 / (n : ℝ) ^ k) := Real.summable_one_div_nat_pow.2 (by omega)
    calc (1 : ℝ) = 1 / ((1 : ℕ) : ℝ) ^ k := by simp
      _ ≤ _ := hs.le_tsum 1 (fun n _ => by positivity)
  · rw [zeta_nat_eq_tsum_of_gt_one (by omega)]
    rw [Complex.ofReal_tsum]
    simp

lemma gammaR_nat (n : ℕ) :
    Gammaℝ ((2 * (n + 1) : ℕ) : ℂ) =
      (((Real.pi) ^ (-((n + 1 : ℕ) : ℝ)) * (n.factorial : ℝ) : ℝ) : ℂ) := by
  rw [Gammaℝ_def]
  have h1 : ((2 * (n + 1) : ℕ) : ℂ) / 2 = (n : ℂ) + 1 := by
    push_cast; ring
  have h2 : -((2 * (n + 1) : ℕ) : ℂ) / 2 = ((-((n + 1 : ℕ) : ℝ) : ℝ) : ℂ) := by
    push_cast; ring
  rw [h1, Complex.Gamma_nat_eq_factorial, h2, Complex.ofReal_mul,
    Complex.ofReal_cpow Real.pi_pos.le]
  push_cast
  ring

lemma xi_even_ge (n : ℕ) :
    ((n + 1).factorial : ℝ) / Real.pi ^ (n + 1) ≤ ‖xi ((2 * (n + 1) : ℕ) : ℂ)‖ := by
  set s : ℂ := ((2 * (n + 1) : ℕ) : ℂ) with hs
  have hs0 : s ≠ 0 := by rw [hs]; exact_mod_cast (by omega : 2 * (n + 1) ≠ 0)
  have hs1 : s ≠ 1 := by rw [hs]; exact_mod_cast (by omega : 2 * (n + 1) ≠ 1)
  obtain ⟨z, hz1, hz⟩ := zeta_nat_real (k := 2 * (n + 1)) (by omega)
  have hG : Gammaℝ s ≠ 0 := Gammaℝ_ne_zero_of_re_pos (by rw [hs]; simp; positivity)
  have hΛ : completedRiemannZeta s = Gammaℝ s * riemannZeta s := by
    have := riemannZeta_def_of_ne_zero hs0
    rw [eq_div_iff hG] at this
    rw [← this]; ring
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have hpow : Real.pi ^ (-((n + 1 : ℕ) : ℝ)) = (Real.pi ^ (n + 1))⁻¹ := by
    rw [Real.rpow_neg hpi.le, Real.rpow_natCast]
  have key : xi s = ((((2 * (n + 1) : ℕ) : ℝ) * (((2 * (n + 1) : ℕ) : ℝ) - 1) / 2 *
      ((Real.pi ^ (n + 1))⁻¹ * (n.factorial : ℝ)) * z : ℝ) : ℂ) := by
    rw [xi_eq_completed hs0 hs1, hΛ, hz, gammaR_nat, hpow, hs]
    push_cast
    ring
  rw [key, Complex.norm_real, Real.norm_eq_abs]
  have hf : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast n.factorial_pos
  have hpn : (0 : ℝ) < Real.pi ^ (n + 1) := by positivity
  have hm : (1 : ℝ) ≤ ((2 * (n + 1) : ℕ) : ℝ) - 1 := by push_cast; nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hm2 : ((n : ℝ) + 1) ≤ ((2 * (n + 1) : ℕ) : ℝ) * (((2 * (n + 1) : ℕ) : ℝ) - 1) / 2 := by
    push_cast at hm ⊢
    nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hpos : 0 ≤ ((2 * (n + 1) : ℕ) : ℝ) * (((2 * (n + 1) : ℕ) : ℝ) - 1) / 2 *
      ((Real.pi ^ (n + 1))⁻¹ * (n.factorial : ℝ)) * z := by
    have : (0 : ℝ) ≤ ((2 * (n + 1) : ℕ) : ℝ) * (((2 * (n + 1) : ℕ) : ℝ) - 1) / 2 := by
      push_cast at hm ⊢; nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    positivity
  rw [abs_of_nonneg hpos]
  have hfact : ((n + 1).factorial : ℝ) / Real.pi ^ (n + 1) =
      ((n : ℝ) + 1) * ((Real.pi ^ (n + 1))⁻¹ * (n.factorial : ℝ)) := by
    rw [Nat.factorial_succ]; push_cast; field_simp
  rw [hfact]
  have hq : 0 ≤ (Real.pi ^ (n + 1))⁻¹ * (n.factorial : ℝ) := by positivity
  have hM : 0 ≤ ((2 * (n + 1) : ℕ) : ℝ) * (((2 * (n + 1) : ℕ) : ℝ) - 1) / 2 := by
    push_cast at hm ⊢; nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  calc ((n : ℝ) + 1) * ((Real.pi ^ (n + 1))⁻¹ * (n.factorial : ℝ))
      ≤ (((2 * (n + 1) : ℕ) : ℝ) * (((2 * (n + 1) : ℕ) : ℝ) - 1) / 2) *
        ((Real.pi ^ (n + 1))⁻¹ * (n.factorial : ℝ)) := mul_le_mul_of_nonneg_right hm2 hq
    _ ≤ (((2 * (n + 1) : ℕ) : ℝ) * (((2 * (n + 1) : ℕ) : ℝ) - 1) / 2) *
        ((Real.pi ^ (n + 1))⁻¹ * (n.factorial : ℝ)) * z := by
        have := mul_nonneg hM hq
        nlinarith

lemma factorial_div_pow_tendsto :
    Tendsto (fun n : ℕ => ((n + 1).factorial : ℝ) / Real.pi ^ (n + 1)) atTop atTop := by
  have h0 : Tendsto (fun k : ℕ => Real.pi ^ k / (k.factorial : ℝ)) atTop (𝓝 0) :=
    FloorSemiring.tendsto_pow_div_factorial_atTop Real.pi
  have h1 : Tendsto (fun n : ℕ => Real.pi ^ (n + 1) / ((n + 1).factorial : ℝ)) atTop (𝓝 0) :=
    h0.comp (tendsto_add_atTop_nat 1)
  have h2 : Tendsto (fun n : ℕ => Real.pi ^ (n + 1) / ((n + 1).factorial : ℝ)) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨h1, Eventually.of_forall fun n => ?_⟩
    have := Real.pi_pos
    have : (0 : ℝ) < ((n + 1).factorial : ℝ) := by exact_mod_cast (n + 1).factorial_pos
    exact Set.mem_Ioi.2 (by positivity)
  have h3 := tendsto_inv_nhdsGT_zero.comp h2
  refine h3.congr fun n => ?_
  simp only [Function.comp_apply, inv_div]

/-! ## The stages are uniformly bounded on the real ray `σ ≥ 4` -/

lemma heckePoly_ofReal (a : ℝ) (p : ℕ) (σ : ℝ) :
    heckePoly a p (σ : ℂ) =
      (((1 : ℝ) - a * (p : ℝ) ^ (-σ) + (p : ℝ) * ((p : ℝ) ^ (-σ)) ^ 2 : ℝ) : ℂ) := by
  have h := Complex.ofReal_cpow (Nat.cast_nonneg (α := ℝ) p) (-σ)
  push_cast at h
  unfold heckePoly
  rw [← h]
  push_cast
  ring

lemma heckePoly_norm_ge {a : ℝ} {p : ℕ} (hp : 2 ≤ p) (ha : a ^ 2 ≤ 4 * p) {σ : ℝ} (hσ : 4 ≤ σ) :
    1 - 2 / (p : ℝ) ^ 3 ≤ ‖heckePoly a p (σ : ℂ)‖ := by
  rw [heckePoly_ofReal, Complex.norm_real, Real.norm_eq_abs]
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (by omega : 1 ≤ p)
  have hp0 : (0 : ℝ) < p := by linarith
  set t : ℝ := (p : ℝ) ^ (-σ) with ht
  have ht0 : 0 < t := Real.rpow_pos_of_pos hp0 _
  have ht4 : t ≤ 1 / (p : ℝ) ^ 4 := by
    have : t ≤ (p : ℝ) ^ (-(4 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hp1 (by linarith)
    refine this.trans (le_of_eq ?_)
    rw [Real.rpow_neg hp0.le]
    have : (p : ℝ) ^ (4 : ℝ) = (p : ℝ) ^ 4 := by exact_mod_cast Real.rpow_natCast (p : ℝ) 4
    rw [this]; simp
  have ha2 : |a| ≤ 2 * p := by
    apply abs_le_of_sq_le_sq _ (by positivity)
    nlinarith
  have h1 : a * t ≤ 2 * p * t := by
    calc a * t ≤ |a| * t := mul_le_mul_of_nonneg_right (le_abs_self a) ht0.le
      _ ≤ 2 * p * t := mul_le_mul_of_nonneg_right ha2 ht0.le
  have h2 : 2 * (p : ℝ) * t ≤ 2 / (p : ℝ) ^ 3 := by
    calc 2 * (p : ℝ) * t ≤ 2 * p * (1 / (p : ℝ) ^ 4) := by gcongr
      _ = 2 / (p : ℝ) ^ 3 := by field_simp
  have h3 : 0 ≤ (p : ℝ) * t ^ 2 := by positivity
  refine le_trans ?_ (le_abs_self _)
  linarith

lemma heckePoly_inv_norm_le {a : ℝ} {p : ℕ} (hp : 2 ≤ p) (ha : a ^ 2 ≤ 4 * p) {σ : ℝ} (hσ : 4 ≤ σ) :
    ‖(heckePoly a p (σ : ℂ))⁻¹‖ ≤ 1 + 4 / (p : ℝ) ^ 3 := by
  have hge := heckePoly_norm_ge hp ha hσ
  have hp8 : (8 : ℝ) ≤ (p : ℝ) ^ 3 := by
    have : (2 : ℝ) ≤ p := by exact_mod_cast hp
    nlinarith [sq_nonneg (p : ℝ)]
  set x : ℝ := 2 / (p : ℝ) ^ 3 with hx
  have hx0 : 0 < x := by positivity
  have hx4 : x ≤ 1 / 4 := by
    rw [hx, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hpos : 0 < 1 - x := by linarith
  rw [norm_inv]
  calc ‖heckePoly a p (σ : ℂ)‖⁻¹ ≤ (1 - x)⁻¹ := inv_anti₀ hpos hge
    _ ≤ 1 + 2 * x := by
        rw [inv_eq_one_div, div_le_iff₀ hpos]; nlinarith
    _ = 1 + 4 / (p : ℝ) ^ 3 := by rw [hx]; ring

lemma stage_norm_le {a : ℕ → ℝ} (ha : ∀ p, p.Prime → a p ^ 2 ≤ 4 * p) (N : ℕ) {σ : ℝ} (hσ : 4 ≤ σ) :
    ‖stage a N (σ : ℂ)‖ ≤ Real.exp (∑' n : ℕ, 4 / (n : ℝ) ^ 3) := by
  unfold stage
  rw [norm_prod]
  have hsum : Summable (fun n : ℕ => 4 / (n : ℝ) ^ 3) := by
    have := (Real.summable_one_div_nat_pow.2 (by norm_num : 1 < 3)).mul_left 4
    refine this.congr fun n => ?_
    ring
  calc ∏ p ∈ N.primesBelow, ‖(heckePoly (a p) p (σ : ℂ))⁻¹‖
      ≤ ∏ p ∈ N.primesBelow, (1 + 4 / (p : ℝ) ^ 3) := by
        refine Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun p hp => ?_
        have hpp := (Nat.mem_primesBelow.1 hp).2
        exact heckePoly_inv_norm_le hpp.two_le (ha p hpp) hσ
    _ ≤ Real.exp (∑ p ∈ N.primesBelow, 4 / (p : ℝ) ^ 3) :=
        Real.prod_one_add_le_exp_sum _ (fun p => by positivity)
    _ ≤ Real.exp (∑' n : ℕ, 4 / (n : ℝ) ^ 3) := by
        apply Real.exp_le_exp.2
        calc ∑ p ∈ N.primesBelow, 4 / (p : ℝ) ^ 3
            ≤ ∑ p ∈ Finset.range N, 4 / (p : ℝ) ^ 3 := by
              apply Finset.sum_le_sum_of_subset_of_nonneg
              · intro p hp; exact Finset.mem_range.2 (Nat.mem_primesBelow.1 hp).1
              · intro p _ _; positivity
          _ ≤ _ := hsum.sum_le_tsum _ (fun p _ => by positivity)

/-! ## The no-go -/

theorem stages_not_tendsto_xi_vendored (a : ℕ → ℝ) (ha : ∀ p, p.Prime → a p ^ 2 ≤ 4 * p) :
    ¬ TendstoLocallyUniformlyOn (RH.LeeYangHurwitz.stage a) RH.Thesis.Xi.xi Filter.atTop
      {s : ℂ | 1 / 2 < s.re} := by
  intro h
  set B : ℝ := Real.exp (∑' n : ℕ, 4 / (n : ℝ) ^ 3) with hB
  have hbound : ∀ n : ℕ, 1 ≤ n → ‖xi ((2 * (n + 1) : ℕ) : ℂ)‖ ≤ B := by
    intro n hn
    have hmem : ((2 * (n + 1) : ℕ) : ℂ) ∈ {s : ℂ | 1 / 2 < s.re} := by
      show (1 : ℝ) / 2 < (((2 * (n + 1) : ℕ) : ℂ)).re
      rw [Complex.natCast_re]
      have : (1 : ℝ) ≤ ((2 * (n + 1) : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * (n + 1))
      linarith
    have ht := (h.tendsto_at hmem).norm
    refine le_of_tendsto ht (Eventually.of_forall fun N => ?_)
    have hσ : (4 : ℝ) ≤ ((2 * (n + 1) : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 4 ≤ 2 * (n + 1))
    have := stage_norm_le ha N hσ
    rwa [Complex.ofReal_natCast] at this
  obtain ⟨n, hn1, hn2⟩ := ((eventually_ge_atTop 1).and
    ((tendsto_atTop.1 factorial_div_pow_tendsto) (B + 1))).exists
  have := (hn2.trans (xi_even_ge n)).trans (hbound n hn1)
  linarith

end RH.ConnectLeeYang
