-- VENDORED from intake/raw/plans_2026-11-19/block4_kernel/KernelBlock4/XExpand.lean@ed6cca6b5 (whole file, sealed as it is; source sha256 9bc9cf6f349b3c9070ceec32b685832abde3497fa1e6fe39a26369566d9859ce): only the import lines are mapped to the
-- build's modules.
-- Generator: scripts/seal_whole.py. Do not edit; regenerate.
import Vendor.Whole.Nov19.KernelBlock4.Expand
import Vendor.Whole.Nov19.KernelBlock4.Glue

/-!
# XExpand — the τ-part of the block as a finite sum of moments (level 4, cutoff `130`; ported from the level-3 `XExpand`)

`X_{ik} = ∫_0^{130} Ĉ_i(aτ) Ĉ_k(aτ) ℓ(τ) dτ` is, up to a remainder bounded through `Expand.cosQ_expand`, the finite sum
`Σ_{n,m<N} (−1)^{n+m} kc_{in} kc_{km} a^{2(n+m)} μ_{n+m}` of the moments `μ_s = ∫_0^{130} τ^{2s} ℓ` (`blockX_expand`). The kernel
evaluates that sum; the remainder is `130 · sup|ℓ| · (ε_i Π_k + Π_i ε_k + ε_i ε_k)` with `ε_i = epsC_i (70a)^{2N}` and
`Π_i = Σ_n |kc_{in}| (70a)^{2n}`.
-/

namespace RH.LevelFour.KernelBlock

open MeasureTheory Finset

/-- The Taylor polynomial `P_i(σ) = Σ_{n<N} (−1)^n kc_{in} σ^{2n}`. -/
noncomputable def cosP (i N : ℕ) (σ : ℝ) : ℝ := ∑ n ∈ range N, (-1 : ℝ) ^ n * ((kc i n : ℚ) : ℝ) * σ ^ (2 * n)

/-- `Π_i = Σ_n |kc_{in}| s^{2n}`. -/
noncomputable def cosPi (i N : ℕ) (s : ℝ) : ℝ := ∑ n ∈ range N, |((kc i n : ℚ) : ℝ)| * s ^ (2 * n)

theorem continuous_cosP (i N : ℕ) : Continuous (cosP i N) := by
  unfold cosP
  fun_prop

theorem abs_cosP_le (i N : ℕ) {σ s : ℝ} (h0 : 0 ≤ σ) (hs : σ ≤ s) : |cosP i N σ| ≤ cosPi i N s := by
  unfold cosP cosPi
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun n _ => ?_)
  rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg (pow_nonneg h0 _)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 hs _) (abs_nonneg _)

/-- `P_i(aτ) P_k(aτ) = Σ_{n,m} (−1)^{n+m} kc kc a^{2(n+m)} τ^{2(n+m)}`. -/
theorem cosP_mul_cosP (i k N : ℕ) (a τ : ℝ) :
    cosP i N (a * τ) * cosP k N (a * τ)
      = ∑ n ∈ range N, ∑ m ∈ range N, ((-1 : ℝ) ^ n * ((kc i n : ℚ) : ℝ)) * ((-1 : ℝ) ^ m * ((kc k m : ℚ) : ℝ))
          * a ^ (2 * (n + m)) * τ ^ (2 * (n + m)) := by
  unfold cosP
  rw [Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun m _ => ?_
  rw [mul_pow, mul_pow, show 2 * (n + m) = 2 * n + 2 * m by ring, pow_add, pow_add]
  ring

/-- **The τ-part as a finite sum of moments.** -/
theorem blockX_expand {ℓ : ℝ → ℝ} {a L : ℝ} (ha : 0 ≤ a) (μ : ℕ → ℝ) (N : ℕ)
    (hint : IntegrableOn ℓ (Set.Ioc (0 : ℝ) 130)) (hsup : ∀ τ ∈ Set.Ioc (0 : ℝ) 130, |ℓ τ| ≤ L)
    (hμ : ∀ s, s < 2 * N → ∫ τ in (0 : ℝ)..130, τ ^ (2 * s) * ℓ τ = μ s) (i k : ℕ) :
    |blockX ℓ a i k - ∑ n ∈ range N, ∑ m ∈ range N,
        ((-1 : ℝ) ^ n * ((kc i n : ℚ) : ℝ)) * ((-1 : ℝ) ^ m * ((kc k m : ℚ) : ℝ)) * a ^ (2 * (n + m)) * μ (n + m)|
      ≤ 130 * L * (((epsC i N : ℚ) : ℝ) * (130 * a) ^ (2 * N) * cosPi k N (130 * a)
          + cosPi i N (130 * a) * (((epsC k N : ℚ) : ℝ) * (130 * a) ^ (2 * N))
          + ((epsC i N : ℚ) : ℝ) * (130 * a) ^ (2 * N) * (((epsC k N : ℚ) : ℝ) * (130 * a) ^ (2 * N))) := by
  have hcosQ : ∀ j : ℕ, Continuous fun τ : ℝ => cosQ j (a * τ) :=
    fun j => (continuous_cosQ j).comp (continuous_const.mul continuous_id)
  have hcP : ∀ j : ℕ, Continuous fun τ : ℝ => cosP j N (a * τ) :=
    fun j => (continuous_cosP j N).comp (continuous_const.mul continuous_id)
  have hii : ∀ {g : ℝ → ℝ}, Continuous g → IntervalIntegrable (fun τ => g τ * ℓ τ) volume 0 130 := by
    intro g hg
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)]
    exact IntegrableOn.continuousOn_mul_of_subset hg.continuousOn hint isCompact_Icc measurableSet_Ioc
      Set.Ioc_subset_Icc_self
  -- the main part is the moment sum
  have hmain : ∫ τ in (0 : ℝ)..130, cosP i N (a * τ) * cosP k N (a * τ) * ℓ τ
      = ∑ n ∈ range N, ∑ m ∈ range N,
        ((-1 : ℝ) ^ n * ((kc i n : ℚ) : ℝ)) * ((-1 : ℝ) ^ m * ((kc k m : ℚ) : ℝ)) * a ^ (2 * (n + m)) * μ (n + m) := by
    simp_rw [cosP_mul_cosP, Finset.sum_mul]
    rw [intervalIntegral.integral_finsetSum]
    · refine Finset.sum_congr rfl fun n hn => ?_
      rw [intervalIntegral.integral_finsetSum]
      · refine Finset.sum_congr rfl fun m hm => ?_
        have hs : n + m < 2 * N := by
          simp only [Finset.mem_range] at hn hm
          omega
        rw [← hμ (n + m) hs, ← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun τ _ => by ring
      · intro m _
        have h := hii (g := fun τ => ((-1 : ℝ) ^ n * ((kc i n : ℚ) : ℝ)) * ((-1 : ℝ) ^ m * ((kc k m : ℚ) : ℝ))
          * a ^ (2 * (n + m)) * τ ^ (2 * (n + m))) (by fun_prop)
        exact h
    · intro n _
      have h := hii (g := fun τ => ∑ m ∈ range N, ((-1 : ℝ) ^ n * ((kc i n : ℚ) : ℝ))
          * ((-1 : ℝ) ^ m * ((kc k m : ℚ) : ℝ)) * a ^ (2 * (n + m)) * τ ^ (2 * (n + m))) (by fun_prop)
      refine h.congr fun τ _ => ?_
      simp only [Finset.sum_mul]
  rw [← hmain]
  unfold blockX
  rw [← intervalIntegral.integral_sub (hii (g := fun τ => cosQ i (a * τ) * cosQ k (a * τ)) ((hcosQ i).mul (hcosQ k)))
    (hii (g := fun τ => cosP i N (a * τ) * cosP k N (a * τ)) ((hcP i).mul (hcP k)))]
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 130)
    (f := fun τ => cosQ i (a * τ) * cosQ k (a * τ) * ℓ τ - cosP i N (a * τ) * cosP k N (a * τ) * ℓ τ)
    (C := L * (((epsC i N : ℚ) : ℝ) * (130 * a) ^ (2 * N) * cosPi k N (130 * a)
          + cosPi i N (130 * a) * (((epsC k N : ℚ) : ℝ) * (130 * a) ^ (2 * N))
          + ((epsC i N : ℚ) : ℝ) * (130 * a) ^ (2 * N) * (((epsC k N : ℚ) : ℝ) * (130 * a) ^ (2 * N)))) ?_
  · rw [Real.norm_eq_abs] at hb
    calc _ ≤ _ := hb
      _ = _ := by rw [show |(130 : ℝ) - 0| = 130 by norm_num]; ring
  · intro τ hτ
    rw [Set.uIoc_of_le (by norm_num)] at hτ
    have h0 : 0 ≤ a * τ := mul_nonneg ha hτ.1.le
    have h70 : a * τ ≤ 130 * a := by nlinarith [hτ.2]
    have hpow : (a * τ) ^ (2 * N) ≤ (130 * a) ^ (2 * N) := pow_le_pow_left₀ h0 h70 _
    have hepsi : 0 ≤ ((epsC i N : ℚ) : ℝ) := by
      have : (0 : ℚ) ≤ epsC i N := by unfold epsC; positivity
      exact_mod_cast this
    have hepsk : 0 ≤ ((epsC k N : ℚ) : ℝ) := by
      have : (0 : ℚ) ≤ epsC k N := by unfold epsC; positivity
      exact_mod_cast this
    have ei : |cosQ i (a * τ) - cosP i N (a * τ)| ≤ ((epsC i N : ℚ) : ℝ) * (130 * a) ^ (2 * N) := by
      have := cosQ_expand i N (a * τ)
      rw [abs_of_nonneg h0] at this
      exact this.trans (mul_le_mul_of_nonneg_left hpow hepsi)
    have ek : |cosQ k (a * τ) - cosP k N (a * τ)| ≤ ((epsC k N : ℚ) : ℝ) * (130 * a) ^ (2 * N) := by
      have := cosQ_expand k N (a * τ)
      rw [abs_of_nonneg h0] at this
      exact this.trans (mul_le_mul_of_nonneg_left hpow hepsk)
    have pi_ := abs_cosP_le i N h0 h70
    have pk := abs_cosP_le k N h0 h70
    have hQk : |cosQ k (a * τ)| ≤ cosPi k N (130 * a) + ((epsC k N : ℚ) : ℝ) * (130 * a) ^ (2 * N) := by
      have := abs_sub_abs_le_abs_sub (cosQ k (a * τ)) (cosP k N (a * τ))
      linarith
    have hl := hsup τ hτ
    have hL : 0 ≤ L := (abs_nonneg _).trans hl
    rw [Real.norm_eq_abs, ← sub_mul, abs_mul]
    have hdiff : |cosQ i (a * τ) * cosQ k (a * τ) - cosP i N (a * τ) * cosP k N (a * τ)|
        ≤ ((epsC i N : ℚ) : ℝ) * (130 * a) ^ (2 * N) * cosPi k N (130 * a)
          + cosPi i N (130 * a) * (((epsC k N : ℚ) : ℝ) * (130 * a) ^ (2 * N))
          + ((epsC i N : ℚ) : ℝ) * (130 * a) ^ (2 * N) * (((epsC k N : ℚ) : ℝ) * (130 * a) ^ (2 * N)) := by
      have e : cosQ i (a * τ) * cosQ k (a * τ) - cosP i N (a * τ) * cosP k N (a * τ)
          = (cosQ i (a * τ) - cosP i N (a * τ)) * cosQ k (a * τ)
            + cosP i N (a * τ) * (cosQ k (a * τ) - cosP k N (a * τ)) := by ring
      rw [e]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul]
      have t1 : |cosQ i (a * τ) - cosP i N (a * τ)| * |cosQ k (a * τ)|
          ≤ ((epsC i N : ℚ) : ℝ) * (130 * a) ^ (2 * N)
            * (cosPi k N (130 * a) + ((epsC k N : ℚ) : ℝ) * (130 * a) ^ (2 * N)) :=
        mul_le_mul ei hQk (abs_nonneg _) (by positivity)
      have t2 : |cosP i N (a * τ)| * |cosQ k (a * τ) - cosP k N (a * τ)|
          ≤ cosPi i N (130 * a) * (((epsC k N : ℚ) : ℝ) * (130 * a) ^ (2 * N)) :=
        mul_le_mul pi_ ek (abs_nonneg _) ((abs_nonneg _).trans pi_)
      nlinarith [t1, t2]
    calc |cosQ i (a * τ) * cosQ k (a * τ) - cosP i N (a * τ) * cosP k N (a * τ)| * |ℓ τ|
        ≤ (((epsC i N : ℚ) : ℝ) * (130 * a) ^ (2 * N) * cosPi k N (130 * a)
          + cosPi i N (130 * a) * (((epsC k N : ℚ) : ℝ) * (130 * a) ^ (2 * N))
          + ((epsC i N : ℚ) : ℝ) * (130 * a) ^ (2 * N) * (((epsC k N : ℚ) : ℝ) * (130 * a) ^ (2 * N))) * L :=
          mul_le_mul hdiff hl (abs_nonneg _) ((abs_nonneg _).trans hdiff)
      _ = _ := by ring

end RH.LevelFour.KernelBlock
