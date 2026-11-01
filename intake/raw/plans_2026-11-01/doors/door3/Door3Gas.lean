import Plans.Nov01.Ruelle.PrimonStages
import Theorems.Thm_RH_Thesis_Xi_xi_zero_iff
import Theorems.Thm_RH_Thesis_Xi_xi_differentiable
import Theorems.Thm_RH_Hurwitz_riemannHypothesis_of_zeroFree_limit
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Analysis.PSeries
import Mathlib.Topology.Algebra.Order.Floor

/-!
# Door 3, spine (2026-11-01): the COUPLED primon gas, the gauge law, and the no-go for scalar gauges

Intake, not built.  Imports the compiled intake `Plans.Nov01.Ruelle.*` (`isingZ`, `ruelle_core`, `primonZ`,
`primonZ_ne_zero_of_half_lt_re`, `rh_of_primon_stages`).  Compile:
`lake env sh -c "LEAN_PATH=$LEAN_PATH:.lake/ruelle/build lean intake/raw/plans_2026-11-01/doors/door3/Door3Gas.lean"`.

* `rh_of_coupledPrimonLimit` : the composition (ruelle_core per finite volume, sealed Hurwitz for the limit).  PROVED.
* `rh_iff_coupledPrimonLimit` : with an unrestricted zero-free gauge `c` the hypothesis is EQUIVALENT to RH.  PROVED.
* `norm_isingZ_sub_one_le`, `primonZ_real_ray`: on the real ray every ferromagnet lies in `[1, exp K]`.  PROVED.
* `no_scalar_gauge` : NO sequence of ferromagnetic prime-site gases, with any couplings `J >= 0`, any `beta > 0`,
  any distinct integer bases `>= 2`, and any constants `c_k`, converges to xi (strictly stronger than `stages_not_tendsto_xi`).  PROVED.
* `gauge_law_sharp` : for ANY fixed gauge `c`, convergence forces `‖c σ‖ <= ‖ξ σ‖ <= exp(K 2^(4-σ)) ‖c σ‖`.  PROVED.
-/

open Complex Filter Topology ClassicalRH.LeeYang.NSpinFull RHClose.PrimonFerromagnet RH.ConnectRuelle

namespace RH.Door3Gas

noncomputable section

-- xi facts copied from the intake `NoGoXi.lean` (the vendored module is not imported: its names clash with `RealZeroDoor`).
section XiGrowth
open RH.ConnectLeeYang
open RH.Thesis.Xi (xi)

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
end XiGrowth

theorem isingWeight_nonneg_le_one (n : ℕ) (J : Fin n → Fin n → ℝ) (β : ℝ) (hβ : 0 < β)
    (hJ : ∀ i j, 0 ≤ J i j) (S : Finset (Fin n)) :
    0 ≤ Real.exp (-2 * β * (S.sum fun i => (Finset.univ \ S).sum fun j => J i j)) ∧
    Real.exp (-2 * β * (S.sum fun i => (Finset.univ \ S).sum fun j => J i j)) ≤ 1 := by
  refine ⟨(Real.exp_pos _).le, ?_⟩
  rw [Real.exp_le_one_iff]
  have : 0 ≤ S.sum fun i => (Finset.univ \ S).sum fun j => J i j :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hJ i j
  nlinarith

theorem isingZ_empty_term (n : ℕ) (J : Fin n → Fin n → ℝ) (β : ℝ) :
    ((∅ : Finset (Fin n)).prod fun i => (1:ℂ)) *
      ↑(Real.exp (-2 * β * ((∅ : Finset (Fin n)).sum fun i => (Finset.univ \ ∅).sum fun j => J i j))) = 1 := by
  simp

/-- **Perturbative bound**: `‖Z - 1‖ ≤ ∏(1+‖z_i‖) - 1` for any ferromagnet. -/
theorem norm_isingZ_sub_one_le (n : ℕ) (J : Fin n → Fin n → ℝ) (β : ℝ) (hβ : 0 < β)
    (hJ : ∀ i j, 0 ≤ J i j) (z : Fin n → ℂ) :
    ‖isingZ n J β z - 1‖ ≤ ∏ i, (1 + ‖z i‖) - 1 := by
  have h1 : ∏ i, (1 + ‖z i‖) = ∑ S : Finset (Fin n), ∏ i ∈ S, ‖z i‖ := by
    rw [Finset.prod_one_add, Finset.powerset_univ]
  have hempty : isingZ n J β z = 1 + ∑ S ∈ (Finset.univ : Finset (Finset (Fin n))).erase ∅,
      (S.prod fun i => z i) * ↑(Real.exp (-2 * β * (S.sum fun i => (Finset.univ \ S).sum fun j => J i j))) := by
    unfold isingZ
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ∅)]
    simp
  have h2 : ∏ i, (1 + ‖z i‖) - 1 = ∑ S ∈ (Finset.univ : Finset (Finset (Fin n))).erase ∅, ∏ i ∈ S, ‖z i‖ := by
    rw [h1, ← Finset.add_sum_erase _ _ (Finset.mem_univ ∅)]
    simp
  rw [hempty, add_sub_cancel_left, h2]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun S _ => ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_prod]
  obtain ⟨h0, h1'⟩ := isingWeight_nonneg_le_one n J β hβ hJ S
  rw [abs_of_nonneg h0]
  exact mul_le_of_le_one_right (Finset.prod_nonneg fun i _ => norm_nonneg _) h1'

/-- For nonnegative real fugacities the ferromagnet is `≥ 1`. -/
theorem one_le_isingZ_of_nonneg (n : ℕ) (J : Fin n → Fin n → ℝ) (β : ℝ) (hβ : 0 < β)
    (hJ : ∀ i j, 0 ≤ J i j) (z : Fin n → ℝ) (hz : ∀ i, 0 ≤ z i) :
    isingZ n J β (fun i => (z i : ℂ)) = ((∑ S : Finset (Fin n), (∏ i ∈ S, z i) *
      Real.exp (-2 * β * (S.sum fun i => (Finset.univ \ S).sum fun j => J i j)) : ℝ) : ℂ) ∧
    1 ≤ ∑ S : Finset (Fin n), (∏ i ∈ S, z i) *
      Real.exp (-2 * β * (S.sum fun i => (Finset.univ \ S).sum fun j => J i j)) := by
  constructor
  · unfold isingZ; push_cast; rfl
  · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ∅)]
    simp only [Finset.prod_empty, Finset.sum_empty, mul_zero, Real.exp_zero, one_mul]
    have : 0 ≤ ∑ S ∈ (Finset.univ : Finset (Finset (Fin n))).erase ∅, (∏ i ∈ S, z i) *
      Real.exp (-2 * β * (S.sum fun i => (Finset.univ \ S).sum fun j => J i j)) :=
      Finset.sum_nonneg fun S _ => mul_nonneg (Finset.prod_nonneg fun i _ => hz i) (Real.exp_pos _).le
    linarith

theorem primeFugacity_real {n : ℕ} (p : Fin n → ℝ) (hp : ∀ i, 0 < p i) (σ : ℝ) :
    primeFugacity p (σ : ℂ) = fun i => (((p i) ^ (1 / 2 - σ) : ℝ) : ℂ) := by
  funext i
  unfold primeFugacity
  rw [show ((1 / 2 : ℂ) - (σ : ℂ)) = (((1 / 2 - σ : ℝ)) : ℂ) by push_cast; ring,
    ← Complex.ofReal_cpow (hp i).le]

/-- the summable majorant constant. -/
def Kgas : ℝ := ∑' m : ℕ, (m : ℝ) ^ (-(7 / 2 : ℝ))

theorem summable_Kgas : Summable (fun m : ℕ => (m : ℝ) ^ (-(7 / 2 : ℝ))) :=
  Real.summable_nat_rpow.2 (by norm_num)

theorem sum_fug_le {n : ℕ} (q : Fin n → ℕ) (hq : ∀ i, 2 ≤ q i) (hinj : Function.Injective q)
    {σ : ℝ} (hσ : 4 ≤ σ) :
    ∑ i, ((q i : ℝ)) ^ (1 / 2 - σ) ≤ Kgas := by
  have h1 : ∀ i, ((q i : ℝ)) ^ (1 / 2 - σ) ≤ ((q i : ℝ)) ^ (-(7 / 2 : ℝ)) := fun i =>
    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by linarith [hq i] : 1 ≤ q i)) (by linarith)
  calc ∑ i, ((q i : ℝ)) ^ (1 / 2 - σ) ≤ ∑ i, ((q i : ℝ)) ^ (-(7 / 2 : ℝ)) := Finset.sum_le_sum fun i _ => h1 i
    _ = ∑ m ∈ Finset.univ.image q, (m : ℝ) ^ (-(7 / 2 : ℝ)) := by
        rw [Finset.sum_image (fun a _ b _ h => hinj h)]
    _ ≤ Kgas := summable_Kgas.sum_le_tsum _ (fun m _ => Real.rpow_nonneg (Nat.cast_nonneg m) _)

theorem prod_one_add_le_exp {n : ℕ} (f : Fin n → ℝ) (hf : ∀ i, 0 ≤ f i) :
    ∏ i, (1 + f i) ≤ Real.exp (∑ i, f i) := by
  rw [Real.exp_sum]
  refine Finset.prod_le_prod (fun i _ => by linarith [hf i]) fun i _ => ?_
  linarith [Real.add_one_le_exp (f i)]

/-- On the real ray `σ ≥ 4` every prime ferromagnet is real, `≥ 1`, and `≤ exp K`. -/
theorem primonZ_real_ray {n : ℕ} (J : Fin n → Fin n → ℝ) (β : ℝ) (hβ : 0 < β) (hJ : ∀ i j, 0 ≤ J i j)
    (q : Fin n → ℕ) (hq : ∀ i, 2 ≤ q i) (hinj : Function.Injective q) {σ : ℝ} (hσ : 4 ≤ σ) :
    1 ≤ ‖primonZ n J β (fun i => (q i : ℝ)) (σ : ℂ)‖ ∧
    ‖primonZ n J β (fun i => (q i : ℝ)) (σ : ℂ)‖ ≤ Real.exp Kgas := by
  have hp : ∀ i, 0 < (q i : ℝ) := fun i => by exact_mod_cast (by linarith [hq i] : 0 < q i)
  unfold primonZ
  rw [primeFugacity_real _ hp]
  have hz : ∀ i, 0 ≤ ((q i : ℝ)) ^ (1 / 2 - σ) := fun i => Real.rpow_nonneg (hp i).le _
  obtain ⟨he, hge⟩ := one_le_isingZ_of_nonneg n J β hβ hJ (fun i => ((q i : ℝ)) ^ (1 / 2 - σ)) hz
  rw [he, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
  refine ⟨hge, ?_⟩
  have hA := norm_isingZ_sub_one_le n J β hβ hJ (fun i => (((((q i : ℝ)) ^ (1 / 2 - σ) : ℝ)) : ℂ))
  rw [he] at hA
  have hnorm : ∀ i, ‖(((((q i : ℝ)) ^ (1 / 2 - σ) : ℝ)) : ℂ)‖ = ((q i : ℝ)) ^ (1 / 2 - σ) := fun i => by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hz i)]
  simp only [hnorm] at hA
  rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by linarith)] at hA
  have hp1 := prod_one_add_le_exp (fun i => ((q i : ℝ)) ^ (1 / 2 - σ)) hz
  have hp2 := sum_fug_le q hq hinj hσ
  have : ∑ S : Finset (Fin n), (∏ i ∈ S, ((q i : ℝ)) ^ (1 / 2 - σ)) *
      Real.exp (-2 * β * (S.sum fun i => (Finset.univ \ S).sum fun j => J i j)) ≤ ∏ i, (1 + ((q i : ℝ)) ^ (1 / 2 - σ)) := by
    linarith
  exact this.trans (hp1.trans (Real.exp_le_exp.mpr hp2))

/-- ξ is unbounded on the even integers (from the vendored NoGoXi lemmas). -/
theorem xi_unbounded (B : ℝ) : ∃ m : ℕ, 4 ≤ m ∧ B < ‖RH.Thesis.Xi.xi (m : ℂ)‖ := by
  obtain ⟨n, hn1, hn2⟩ := ((eventually_ge_atTop 1).and
    ((tendsto_atTop.1 factorial_div_pow_tendsto) (B + 1))).exists
  refine ⟨2 * (n + 1), by omega, ?_⟩
  have := hn2.trans (xi_even_ge n)
  linarith

theorem strip_mem_of_ge {σ : ℝ} (h : 4 ≤ σ) : (σ : ℂ) ∈ {s : ℂ | 1 / 2 < s.re} := by
  show (1 : ℝ) / 2 < (σ : ℂ).re
  rw [Complex.ofReal_re]; linarith

/-- **NG (scalar gauge).**  No sequence of ferromagnetic prime-site partition functions, with arbitrary couplings
`J ≥ 0`, arbitrary `β > 0`, arbitrary (distinct, `≥ 2`) site bases and ARBITRARY constants `c_k`, converges to ξ. -/
theorem no_scalar_gauge (n : ℕ → ℕ) (J : ∀ k, Fin (n k) → Fin (n k) → ℝ) (β : ℕ → ℝ)
    (q : ∀ k, Fin (n k) → ℕ) (hβ : ∀ k, 0 < β k) (hJ : ∀ k i j, 0 ≤ J k i j)
    (hq : ∀ k i, 2 ≤ q k i) (hinj : ∀ k, Function.Injective (q k)) (c : ℕ → ℂ) :
    ¬ TendstoLocallyUniformlyOn (fun k s => c k * primonZ (n k) (J k) (β k) (fun i => (q k i : ℝ)) s)
        RH.Thesis.Xi.xi atTop {s : ℂ | 1 / 2 < s.re} := by
  intro h
  have hpt : ∀ σ : ℝ, 4 ≤ σ → Tendsto (fun k => ‖c k‖ * ‖primonZ (n k) (J k) (β k) (fun i => (q k i : ℝ)) (σ : ℂ)‖)
      atTop (𝓝 ‖RH.Thesis.Xi.xi (σ : ℂ)‖) := fun σ hσ => by
    have := (h.tendsto_at (strip_mem_of_ge hσ)).norm
    simpa [norm_mul] using this
  -- the constants are bounded
  have hM : ∀ᶠ k in atTop, ‖c k‖ ≤ ‖RH.Thesis.Xi.xi ((4 : ℝ) : ℂ)‖ + 1 := by
    have := (hpt 4 le_rfl).eventually (gt_mem_nhds (lt_add_one ‖RH.Thesis.Xi.xi ((4 : ℝ) : ℂ)‖))
    filter_upwards [this] with k hk
    have h1 := (primonZ_real_ray (J k) (β k) (hβ k) (hJ k) (q k) (hq k) (hinj k) (le_refl (4:ℝ))).1
    nlinarith [norm_nonneg (c k)]
  obtain ⟨m, hm4, hm⟩ := xi_unbounded (((‖RH.Thesis.Xi.xi ((4 : ℝ) : ℂ)‖ + 1) * Real.exp Kgas))
  have hσ : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm4
  have hle : ‖RH.Thesis.Xi.xi ((m : ℝ) : ℂ)‖ ≤ (‖RH.Thesis.Xi.xi ((4 : ℝ) : ℂ)‖ + 1) * Real.exp Kgas := by
    refine le_of_tendsto (hpt m hσ) ?_
    filter_upwards [hM] with k hk
    have h2 := (primonZ_real_ray (J k) (β k) (hβ k) (hJ k) (q k) (hq k) (hinj k) hσ).2
    exact mul_le_mul hk h2 (norm_nonneg _) (by positivity)
  rw [Complex.ofReal_natCast] at hle
  linarith

/-- **NG (gauge law).**  If `c · Z_k → ξ` for ANY fixed gauge `c` and any ferromagnetic prime-site `Z_k`, then on the
real ray `σ ≥ 4`: `‖c σ‖ ≤ ‖ξ σ‖ ≤ e^K ‖c σ‖`. -/
theorem gauge_law (n : ℕ → ℕ) (J : ∀ k, Fin (n k) → Fin (n k) → ℝ) (β : ℕ → ℝ)
    (q : ∀ k, Fin (n k) → ℕ) (hβ : ∀ k, 0 < β k) (hJ : ∀ k i j, 0 ≤ J k i j)
    (hq : ∀ k i, 2 ≤ q k i) (hinj : ∀ k, Function.Injective (q k)) (c : ℂ → ℂ)
    (h : TendstoLocallyUniformlyOn (fun k s => c s * primonZ (n k) (J k) (β k) (fun i => (q k i : ℝ)) s)
        RH.Thesis.Xi.xi atTop {s : ℂ | 1 / 2 < s.re}) {σ : ℝ} (hσ : 4 ≤ σ) :
    ‖c σ‖ ≤ ‖RH.Thesis.Xi.xi σ‖ ∧ ‖RH.Thesis.Xi.xi σ‖ ≤ Real.exp Kgas * ‖c σ‖ := by
  have hpt : Tendsto (fun k => ‖c σ‖ * ‖primonZ (n k) (J k) (β k) (fun i => (q k i : ℝ)) (σ : ℂ)‖)
      atTop (𝓝 ‖RH.Thesis.Xi.xi (σ : ℂ)‖) := by
    have := (h.tendsto_at (strip_mem_of_ge hσ)).norm
    simpa [norm_mul] using this
  constructor
  · refine ge_of_tendsto hpt (Eventually.of_forall fun k => ?_)
    have h1 := (primonZ_real_ray (J k) (β k) (hβ k) (hJ k) (q k) (hq k) (hinj k) hσ).1
    nlinarith [norm_nonneg (c σ)]
  · refine le_of_tendsto hpt (Eventually.of_forall fun k => ?_)
    have h2 := (primonZ_real_ray (J k) (β k) (hβ k) (hJ k) (q k) (hq k) (hinj k) hσ).2
    nlinarith [norm_nonneg (c σ)]

theorem sum_fug_le' {n : ℕ} (q : Fin n → ℕ) (hq : ∀ i, 2 ≤ q i) (hinj : Function.Injective q)
    {σ : ℝ} (hσ : 4 ≤ σ) :
    ∑ i, ((q i : ℝ)) ^ (1 / 2 - σ) ≤ (2 : ℝ) ^ (4 - σ) * Kgas := by
  have h1 : ∀ i, ((q i : ℝ)) ^ (1 / 2 - σ) ≤ (2 : ℝ) ^ (4 - σ) * ((q i : ℝ)) ^ (-(7 / 2 : ℝ)) := fun i => by
    have hqi : (2 : ℝ) ≤ q i := by exact_mod_cast hq i
    have e : ((q i : ℝ)) ^ (1 / 2 - σ) = ((q i : ℝ)) ^ (4 - σ) * ((q i : ℝ)) ^ (-(7 / 2 : ℝ)) := by
      rw [← Real.rpow_add (by linarith)]; congr 1; ring
    rw [e]
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (by linarith) _)
    exact Real.rpow_le_rpow_of_nonpos (by norm_num) hqi (by linarith)
  calc ∑ i, ((q i : ℝ)) ^ (1 / 2 - σ) ≤ ∑ i, (2 : ℝ) ^ (4 - σ) * ((q i : ℝ)) ^ (-(7 / 2 : ℝ)) :=
        Finset.sum_le_sum fun i _ => h1 i
    _ = (2 : ℝ) ^ (4 - σ) * ∑ m ∈ Finset.univ.image q, (m : ℝ) ^ (-(7 / 2 : ℝ)) := by
        rw [← Finset.mul_sum, Finset.sum_image (fun a _ b _ h => hinj h)]
    _ ≤ (2 : ℝ) ^ (4 - σ) * Kgas := by
        gcongr
        exact summable_Kgas.sum_le_tsum _ (fun m _ => Real.rpow_nonneg (Nat.cast_nonneg m) _)

/-- On the real ray `σ ≥ 4` every prime ferromagnet is real, `≥ 1`, and `≤ exp K`. -/
theorem primonZ_real_ray' {n : ℕ} (J : Fin n → Fin n → ℝ) (β : ℝ) (hβ : 0 < β) (hJ : ∀ i j, 0 ≤ J i j)
    (q : Fin n → ℕ) (hq : ∀ i, 2 ≤ q i) (hinj : Function.Injective q) {σ : ℝ} (hσ : 4 ≤ σ) :
    1 ≤ ‖primonZ n J β (fun i => (q i : ℝ)) (σ : ℂ)‖ ∧
    ‖primonZ n J β (fun i => (q i : ℝ)) (σ : ℂ)‖ ≤ Real.exp ((2 : ℝ) ^ (4 - σ) * Kgas) := by
  have hp : ∀ i, 0 < (q i : ℝ) := fun i => by exact_mod_cast (by linarith [hq i] : 0 < q i)
  unfold primonZ
  rw [primeFugacity_real _ hp]
  have hz : ∀ i, 0 ≤ ((q i : ℝ)) ^ (1 / 2 - σ) := fun i => Real.rpow_nonneg (hp i).le _
  obtain ⟨he, hge⟩ := one_le_isingZ_of_nonneg n J β hβ hJ (fun i => ((q i : ℝ)) ^ (1 / 2 - σ)) hz
  rw [he, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
  refine ⟨hge, ?_⟩
  have hA := norm_isingZ_sub_one_le n J β hβ hJ (fun i => (((((q i : ℝ)) ^ (1 / 2 - σ) : ℝ)) : ℂ))
  rw [he] at hA
  have hnorm : ∀ i, ‖(((((q i : ℝ)) ^ (1 / 2 - σ) : ℝ)) : ℂ)‖ = ((q i : ℝ)) ^ (1 / 2 - σ) := fun i => by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hz i)]
  simp only [hnorm] at hA
  rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by linarith)] at hA
  have hp1 := prod_one_add_le_exp (fun i => ((q i : ℝ)) ^ (1 / 2 - σ)) hz
  have hp2 := sum_fug_le' q hq hinj hσ
  have : ∑ S : Finset (Fin n), (∏ i ∈ S, ((q i : ℝ)) ^ (1 / 2 - σ)) *
      Real.exp (-2 * β * (S.sum fun i => (Finset.univ \ S).sum fun j => J i j)) ≤ ∏ i, (1 + ((q i : ℝ)) ^ (1 / 2 - σ)) := by
    linarith
  exact this.trans (hp1.trans (Real.exp_le_exp.mpr hp2))


/-- **NG (sharp gauge law).**  The gauge must equal ξ on the real ray up to a factor `exp(K 2^{4-σ}) → 1`. -/
theorem gauge_law_sharp (n : ℕ → ℕ) (J : ∀ k, Fin (n k) → Fin (n k) → ℝ) (β : ℕ → ℝ)
    (q : ∀ k, Fin (n k) → ℕ) (hβ : ∀ k, 0 < β k) (hJ : ∀ k i j, 0 ≤ J k i j)
    (hq : ∀ k i, 2 ≤ q k i) (hinj : ∀ k, Function.Injective (q k)) (c : ℂ → ℂ)
    (h : TendstoLocallyUniformlyOn (fun k s => c s * primonZ (n k) (J k) (β k) (fun i => (q k i : ℝ)) s)
        RH.Thesis.Xi.xi atTop {s : ℂ | 1 / 2 < s.re}) {σ : ℝ} (hσ : 4 ≤ σ) :
    ‖c σ‖ ≤ ‖RH.Thesis.Xi.xi σ‖ ∧
      ‖RH.Thesis.Xi.xi σ‖ ≤ Real.exp ((2 : ℝ) ^ (4 - σ) * Kgas) * ‖c σ‖ := by
  have hpt : Tendsto (fun k => ‖c σ‖ * ‖primonZ (n k) (J k) (β k) (fun i => (q k i : ℝ)) (σ : ℂ)‖)
      atTop (𝓝 ‖RH.Thesis.Xi.xi (σ : ℂ)‖) := by
    have := (h.tendsto_at (strip_mem_of_ge hσ)).norm
    simpa [norm_mul] using this
  constructor
  · refine ge_of_tendsto hpt (Eventually.of_forall fun k => ?_)
    have h1 := (primonZ_real_ray' (J k) (β k) (hβ k) (hJ k) (q k) (hq k) (hinj k) hσ).1
    nlinarith [norm_nonneg (c σ)]
  · refine le_of_tendsto hpt (Eventually.of_forall fun k => ?_)
    have h2 := (primonZ_real_ray' (J k) (β k) (hβ k) (hJ k) (q k) (hq k) (hinj k) hσ).2
    nlinarith [norm_nonneg (c σ)]


/-! ## The spine: coupled prime gas -> RH -/

/-- the open right half-plane `Re s > 1/2` -/
abbrev Strip : Set ℂ := {s : ℂ | 1 / 2 < s.re}

/-- A **gauge**: an analytic, nowhere-vanishing factor on the strip, independent of the volume `k`. -/
def IsGauge (c : ℂ → ℂ) : Prop := AnalyticOnNhd ℂ c Strip ∧ ∀ s ∈ Strip, c s ≠ 0

/-- **The core hypothesis (Tom, 2026-11-01: "is that lee-yang now").**  Ferromagnetic couplings `J_pq >= 0` between
prime sites with fugacities `p^(1/2-s)`, inverse temperatures `β > 0`, and a gauge `c`, such that the coupled finite
partition functions `c(s) * Z_k(s)` converge locally uniformly to ξ on `Re s > 1/2`. -/
def CoupledPrimonLimit : Prop :=
  ∃ (c : ℂ → ℂ) (n : ℕ → ℕ) (J : ∀ k, Fin (n k) → Fin (n k) → ℝ) (β : ℕ → ℝ) (q : ∀ k, Fin (n k) → ℕ),
    IsGauge c ∧ (∀ k, 0 < β k) ∧ (∀ k i j, 0 ≤ J k i j) ∧ (∀ k i j, J k i j = J k j i) ∧
    (∀ k i, (q k i).Prime) ∧ (∀ k, Function.Injective (q k)) ∧
    TendstoLocallyUniformlyOn (fun k s => c s * primonZ (n k) (J k) (β k) (fun i => (q k i : ℝ)) s)
      RH.Thesis.Xi.xi atTop Strip

/-- **Composition (PROVED).**  `ruelle_core` makes each `c * Z_k` zero-free on the strip, the sealed Hurwitz door carries the
limit.  Everything except `CoupledPrimonLimit` is filled. -/
theorem rh_of_coupledPrimonLimit (h : CoupledPrimonLimit) : _root_.RiemannHypothesis := by
  obtain ⟨c, n, J, β, q, hc, hβ, hJ, hJs, hq, hinj, hconv⟩ := h
  have hp : ∀ k i, (1 : ℝ) < (q k i : ℝ) := fun k i => by
    exact_mod_cast (hq k i).one_lt
  refine RH.Hurwitz.riemannHypothesis_of_zeroFree_limit RH.Thesis.Xi.xi
    (fun s _ => RH.Thesis.Xi.xi_differentiable.analyticAt s) ?_ ?_
    (fun k s => c s * primonZ (n k) (J k) (β k) (fun i => (q k i : ℝ)) s) ?_ ?_ hconv
  · rw [Ne, RH.Thesis.Xi.xi_zero_iff]
    rintro ⟨-, -, h⟩
    norm_num at h
  · intro s hs _ hz
    rw [RH.Thesis.Xi.xi_zero_iff]
    refine ⟨hz, by linarith, ?_⟩
    by_contra hh
    push_neg at hh
    exact riemannZeta_ne_zero_of_one_le_re hh hz
  · intro k
    have hd := primonZ_differentiable (n k) (J k) (β k) (fun i => (q k i : ℝ))
      (fun i => zero_lt_one.trans (hp k i))
    exact (hc.1.differentiableOn).mul hd.differentiableOn
  · intro k s hs
    exact mul_ne_zero (hc.2 s hs)
      (primonZ_ne_zero_of_half_lt_re (n k) (J k) (β k) (hβ k) (hJ k) (hJs k) _ (hp k) s hs)

/-- **Equivalence (PROVED): with an unrestricted gauge the core hypothesis IS RH.**  (Take `n k = 0`, `Z_k = 1`,
`c = ξ`, which is a gauge exactly when ξ is zero-free on the strip.)  So all the content is in the gauge. -/
theorem rh_iff_coupledPrimonLimit : _root_.RiemannHypothesis ↔ CoupledPrimonLimit := by
  refine ⟨fun hRH => ?_, rh_of_coupledPrimonLimit⟩
  refine ⟨RH.Thesis.Xi.xi, fun _ => 0, fun _ => (fun _ _ => 0), fun _ => 1, fun k => Fin.elim0, ⟨?_, ?_⟩,
    fun _ => one_pos, fun _ _ _ => le_refl _, fun _ _ _ => rfl, fun k i => i.elim0,
    fun k a b h => (a.elim0), ?_⟩
  · exact fun s _ => RH.Thesis.Xi.xi_differentiable.analyticAt s
  · intro s hs hz
    rw [RH.Thesis.Xi.xi_zero_iff] at hz
    obtain ⟨hζ, hre0, hre1⟩ := hz
    have := hRH s hζ (fun ⟨m, hm⟩ => by
      have : s.re = -2 * ((m : ℝ) + 1) := by rw [hm]; simp
      have h2 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      linarith) (by rintro rfl; norm_num at hre1)
    have hs' : (1 : ℝ) / 2 < s.re := hs
    linarith
  · have hz : ∀ (J : Fin 0 → Fin 0 → ℝ) (β : ℝ) (p : Fin 0 → ℝ) (s : ℂ), primonZ 0 J β p s = 1 := by
      intro J β p s
      unfold primonZ isingZ
      have hu : (Finset.univ : Finset (Finset (Fin 0))) = {∅} := by
        ext S; simp [Finset.eq_empty_of_isEmpty]
      rw [hu]; simp
    have hfun : (fun (k : ℕ) (s : ℂ) => RH.Thesis.Xi.xi s * primonZ ((fun _ => 0) k) ((fun _ _ _ => (0 : ℝ)) k)
        ((fun _ => (1 : ℝ)) k) (fun i : Fin ((fun _ => 0) k) => ((Fin.elim0 i : ℕ) : ℝ)) s) =
        fun _ s => RH.Thesis.Xi.xi s := by
      funext k s
      rw [hz]; ring
    rw [hfun]
    exact TendstoUniformlyOn.tendstoLocallyUniformlyOn fun u hu =>
      Eventually.of_forall fun _ x _ => refl_mem_uniformity hu

/-- **CORE SORRY (RH-STRENGTH).**  By `rh_iff_coupledPrimonLimit` this is equivalent to RH, so it cannot be "proved
independently"; the sharp gauge law `gauge_law_sharp` pins what a witness must look like (`c σ = ξ σ (1 + O(2^-σ))`
on the real ray, so no constant and, by hand, no Gamma-times-rational gauge). -/
theorem coupledPrimonLimit_core : CoupledPrimonLimit := by
  sorry

/-- **Door 3, the Lee-Yang spine**: RH from the core sorry (ruelle_core per finite volume + sealed Hurwitz). -/
theorem door3_leeYang_spine : _root_.RiemannHypothesis := rh_of_coupledPrimonLimit coupledPrimonLimit_core

end

end RH.Door3Gas
