-- VENDORED from intake/raw/plans_2026-11-10/coupled_nogo/CoupledNoGo.lean@8ed1505a (whole file, sealed as it is; source sha256 230f788674b2aeb0caf04761e837a2de450781b6d1a8ccd300f503c039a875ab): only the import lines are mapped to the
-- build's modules.
-- Generator: scripts/seal_whole.py. Do not edit; regenerate.
import Vendor.Nov01.NoGoXi
import Definitions.Def_RH_LeeYangDoors_PrimonFerromagnet

/-!
# Coupled prime ferromagnets do not converge to ξ

`RH.ConnectLeeYang.stages_not_tendsto_xi` shows the uncoupled Lee–Yang stages (truncated Euler products, `J = 0`) are
uniformly bounded on the real ray `σ ≥ 4` while `ξ` is unbounded on the even integers, so they never converge to `ξ` on
`Re s > 1/2`. The question left open in the Ruelle notes was whether couplings `J ≥ 0` between the primes escape that.
They do not: every Ising weight `exp(−2β cut(S))` is at most `1`, so a ferromagnet's partition function is bounded by the
uncoupled one, `‖Z_J(z)‖ ≤ ∏ (1 + ‖z_i‖)`, and with distinct integer bases `≥ 2` the fugacities `p^{1/2−σ}` sum to at most
`∑ 1/m³` on `σ ≥ 4`. What remains open on the Lee–Yang route is the normalized form (`rh_of_leeYang_ising_approximants`,
free constants `c_k`, real frequencies `ω`), which this bound does not touch.
-/

namespace RH.ConnectRuelle.CoupledNoGo

open Complex Filter Topology
open RH.Ruelle.NSpinFull RH.Ruelle.PrimonFerromagnet

/-- For `β ≥ 0` and couplings `J ≥ 0`, `‖isingZ n J β z‖ ≤ ∏ i, (1 + ‖z i‖)`: a ferromagnet's partition function is
bounded by the uncoupled one. Proof path: rh_of_primon_stages and rh_of_leeYang_ising_approximants (Lee–Yang limits of
ferromagnets) — the couplings never enlarge the partition function. -/
theorem norm_isingZ_le (n : ℕ) (J : Fin n → Fin n → ℝ) (β : ℝ) (hβ : 0 ≤ β) (hJ : ∀ i j, 0 ≤ J i j)
    (z : Fin n → ℂ) : ‖isingZ n J β z‖ ≤ ∏ i, (1 + ‖z i‖) := by
  unfold isingZ
  rw [Finset.prod_one_add, Finset.powerset_univ]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun S _ => ?_)
  rw [norm_mul, norm_prod, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have hcut : 0 ≤ S.sum fun i => (Finset.univ \ S).sum fun j => J i j :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hJ i j
  have he : Real.exp (-2 * β * (S.sum fun i => (Finset.univ \ S).sum fun j => J i j)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith)
  calc (∏ i ∈ S, ‖z i‖) * Real.exp _ ≤ (∏ i ∈ S, ‖z i‖) * 1 :=
        mul_le_mul_of_nonneg_left he (Finset.prod_nonneg fun _ _ => norm_nonneg _)
    _ = ∏ i ∈ S, ‖z i‖ := mul_one _

/-- For a natural number `m ≥ 2` and real `σ ≥ 4`, `‖m ^ (1/2 − σ)‖ ≤ 1 / m ^ 3`. Proof path: rh_of_primon_stages — the
prime fugacities are summable on the ray `σ ≥ 4`. -/
theorem norm_fugacity_le {m : ℕ} (hm : 2 ≤ m) {σ : ℝ} (hσ : 4 ≤ σ) :
    ‖((m : ℝ) : ℂ) ^ ((1 / 2 : ℂ) - (σ : ℂ))‖ ≤ 1 / (m : ℝ) ^ 3 := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hm0]
  have hre : ((1 / 2 : ℂ) - (σ : ℂ)).re = 1 / 2 - σ := by simp
  rw [hre]
  calc (m : ℝ) ^ (1 / 2 - σ) ≤ (m : ℝ) ^ (-(3 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hm1 (by linarith)
    _ = 1 / (m : ℝ) ^ 3 := by
        rw [Real.rpow_neg hm0.le, one_div]
        congr 1
        exact_mod_cast Real.rpow_natCast (m : ℝ) 3

/-- For `β ≥ 0`, couplings `J ≥ 0` and distinct natural bases `p i ≥ 2`, `‖primonZ n J β p σ‖ ≤ exp (∑' m, 1 / m ^ 3)` on
the real ray `σ ≥ 4`, whatever `n`, `J` and `β`. Proof path: rh_of_primon_stages (coupled prime-fugacity stages converging
to a limit on `Re s > 1/2`) — the stages are uniformly bounded on the ray, as the uncoupled ones are. -/
theorem norm_primonZ_le (n : ℕ) (J : Fin n → Fin n → ℝ) (β : ℝ) (hβ : 0 ≤ β) (hJ : ∀ i j, 0 ≤ J i j)
    (p : Fin n → ℕ) (hp : ∀ i, 2 ≤ p i) (hinj : Function.Injective p) {σ : ℝ} (hσ : 4 ≤ σ) :
    ‖primonZ n J β (fun i => (p i : ℝ)) (σ : ℂ)‖ ≤ Real.exp (∑' m : ℕ, 1 / (m : ℝ) ^ 3) := by
  have hsum : Summable (fun m : ℕ => 1 / (m : ℝ) ^ 3) := Real.summable_one_div_nat_pow.2 (by norm_num)
  unfold primonZ
  refine (norm_isingZ_le n J β hβ hJ _).trans ?_
  calc ∏ i, (1 + ‖primeFugacity (fun i => (p i : ℝ)) (σ : ℂ) i‖)
      ≤ ∏ i, (1 + 1 / (p i : ℝ) ^ 3) :=
        Finset.prod_le_prod (fun _ _ => by positivity) fun i _ => by
          unfold primeFugacity
          linarith [norm_fugacity_le (hp i) hσ]
    _ ≤ Real.exp (∑ i, 1 / (p i : ℝ) ^ 3) := Real.prod_one_add_le_exp_sum _ (fun i => by positivity)
    _ ≤ Real.exp (∑' m : ℕ, 1 / (m : ℝ) ^ 3) := by
        apply Real.exp_le_exp.2
        rw [← Finset.sum_image (f := fun m : ℕ => 1 / (m : ℝ) ^ 3) (fun a _ b _ h => hinj h)]
        exact hsum.sum_le_tsum _ (fun m _ => by positivity)

/-- Coupled prime-fugacity ferromagnets `primonZ (n k) (J k) (β k) (p k)` with `β k ≥ 0`, couplings `J k ≥ 0` and distinct
natural bases `p k i ≥ 2` never converge to `ξ` locally uniformly on `Re s > 1/2`. Proof path: rh_of_primon_stages — the
couplings do not escape the no-go of the uncoupled stages (stages_not_tendsto_xi): the stages stay bounded on `σ ≥ 4`
while `ξ` is unbounded on the even integers. -/
theorem coupled_primon_stages_not_tendsto_xi (n : ℕ → ℕ) (J : ∀ k, Fin (n k) → Fin (n k) → ℝ) (β : ℕ → ℝ)
    (p : ∀ k, Fin (n k) → ℕ) (hβ : ∀ k, 0 ≤ β k) (hJ : ∀ k i j, 0 ≤ J k i j) (hp : ∀ k i, 2 ≤ p k i)
    (hinj : ∀ k, Function.Injective (p k)) :
    ¬ TendstoLocallyUniformlyOn (fun k s => primonZ (n k) (J k) (β k) (fun i => (p k i : ℝ)) s)
      RH.Thesis.Xi.xi atTop {s : ℂ | 1 / 2 < s.re} := by
  intro h
  set B : ℝ := Real.exp (∑' m : ℕ, 1 / (m : ℝ) ^ 3) with hB
  have hbound : ∀ m : ℕ, 1 ≤ m → ‖RH.Thesis.Xi.xi ((2 * (m + 1) : ℕ) : ℂ)‖ ≤ B := by
    intro m _
    have hmem : ((2 * (m + 1) : ℕ) : ℂ) ∈ {s : ℂ | 1 / 2 < s.re} := by
      show (1 : ℝ) / 2 < (((2 * (m + 1) : ℕ) : ℂ)).re
      rw [Complex.natCast_re]
      have : (1 : ℝ) ≤ ((2 * (m + 1) : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * (m + 1))
      linarith
    refine le_of_tendsto (h.tendsto_at hmem).norm (Eventually.of_forall fun k => ?_)
    have hσ : (4 : ℝ) ≤ ((2 * (m + 1) : ℕ) : ℝ) := by exact_mod_cast (by omega : 4 ≤ 2 * (m + 1))
    have := norm_primonZ_le (n k) (J k) (β k) (hβ k) (hJ k) (p k) (hp k) (hinj k) hσ
    rwa [Complex.ofReal_natCast] at this
  obtain ⟨m, hm1, hm2⟩ := ((eventually_ge_atTop 1).and
    ((tendsto_atTop.1 RH.ConnectLeeYang.factorial_div_pow_tendsto) (B + 1))).exists
  have := (hm2.trans (RH.ConnectLeeYang.xi_even_ge m)).trans (hbound m hm1)
  linarith

end RH.ConnectRuelle.CoupledNoGo
