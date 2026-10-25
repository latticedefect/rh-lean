import RHClose.CosTransformDeriv
import RHClose.ArchKernelDerivBounds
import RHClose.MNode
import RHClose.CertifiedTermK45
import RHClose.BandHypotheses299

/-!
# Brick 4d: the integrand `gᵢ gₗ (m − μ)` is smooth, with explicit bounds on every derivative

* `gᵢ(τ) = ⟪legLp a i, cos(τ·)⟫` is `C^∞` (`contDiff_g`: its iterated derivatives are `CosTransformDeriv.ψ`) and
  `|gᵢ^{(k)}| ≤ 2a^{k+1}` (`abs_iteratedDeriv_g_le'`, from `√(2a/(4i+1))·√(2a^{2k+1}/(2k+1)) ≤ 2a^{k+1}`).
* `archKernel` is `C^∞` (`contDiff_archKernel`: `contDiff_infty_iff_deriv`, the derivative series by `contDiff_tsum`
  with the bounds of `ArchKernelDerivBounds`).
* `m − μ = (archKernel(τ) − archKernel(45)) + κ(1 − cos(τ log 2))` (`MNode.mmu_eq`) is `C^∞`, and for `k ≥ 1`
  `|(m − μ)^{(k)}| ≤ k!(4^{k+1}+2)/2^k + κ (log 2)^k` (`abs_iteratedDeriv_mmu_le`).
-/

namespace RHClose.IntegrandBounds

open RiemannHypothesis RiemannHypothesis.WindowL2 RHClose.LegendreBlock RHClose.CosTransformDeriv
open RHClose.TermKDerivBounds RHClose.ArchKernelDerivBounds RHClose.MNode
open scoped RealInnerProductSpace Nat

noncomputable section

/-- `gᵢ(τ) = ⟪legLp a i, cos(τ·)⟫`. -/
def gfun (a : ℝ) (i : ℕ) (τ : ℝ) : ℝ := ⟪legLp a i, cosLp a τ⟫

theorem iteratedDeriv_gfun (a : ℝ) (i k : ℕ) : iteratedDeriv k (gfun a i) = ψ (legLp a i) k :=
  iteratedDeriv_inner_cosLp (legLp a i) k

theorem contDiff_g (a : ℝ) (i : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (gfun a i) :=
  contDiff_of_differentiable_iteratedDeriv fun m _ => by
    rw [iteratedDeriv_gfun]; exact fun τ => (hasDerivAt_ψ (legLp a i) m τ).differentiableAt

theorem abs_iteratedDeriv_g_le' {a : ℝ} (ha : 0 < a) (i k : ℕ) (τ : ℝ) :
    |iteratedDeriv k (gfun a i) τ| ≤ 2 * a ^ (k + 1) := by
  have h := abs_iteratedDeriv_g_le ha i k τ
  unfold gfun
  refine h.trans ?_
  have h1 : Real.sqrt (2 * a / (4 * (i : ℝ) + 1)) ≤ Real.sqrt (2 * a) := by
    apply Real.sqrt_le_sqrt
    exact div_le_self (by positivity) (by linarith [(i.cast_nonneg : (0 : ℝ) ≤ i)])
  have h2 : Real.sqrt (2 * a ^ (2 * k + 1) / (2 * (k : ℝ) + 1)) ≤ Real.sqrt (2 * a ^ (2 * k + 1)) := by
    apply Real.sqrt_le_sqrt
    exact div_le_self (by positivity) (by linarith [(k.cast_nonneg : (0 : ℝ) ≤ k)])
  calc Real.sqrt (2 * a / (4 * (i : ℝ) + 1)) * Real.sqrt (2 * a ^ (2 * k + 1) / (2 * (k : ℝ) + 1))
      ≤ Real.sqrt (2 * a) * Real.sqrt (2 * a ^ (2 * k + 1)) :=
        mul_le_mul h1 h2 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    _ = 2 * a ^ (k + 1) := by
        rw [← Real.sqrt_mul (by positivity)]
        rw [show 2 * a * (2 * a ^ (2 * k + 1)) = (2 * a ^ (k + 1)) ^ 2 by ring]
        exact Real.sqrt_sq (by positivity)

/-- The derivative series of `archKernel` is `C^∞`. -/
theorem contDiff_deriv_archKernel : ContDiff ℝ (⊤ : ℕ∞) (deriv archKernel) := by
  rw [deriv_archKernel]
  refine contDiff_tsum (v := fun j n => ((j + 1)! : ℝ) / 2 ^ (j + 1) * (1 / α n ^ (j + 2)))
    (fun n => (contDiff_f n 1).neg) (fun j _ => (summable_α_pow j).mul_left _) ?_
  intro j n x _
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_fun_neg, iteratedDeriv_f_shift,
    norm_neg, Real.norm_eq_abs, show 1 + j = j + 1 by ring]
  have := abs_f_le (α_pos n) (j + 1) x
  have hα := α_pos n
  calc |f (α n) (j + 1) x| ≤ (j + 1)! / (2 ^ (j + 1) * α n ^ (j + 1 + 1)) := this
    _ = ((j + 1)! : ℝ) / 2 ^ (j + 1) * (1 / α n ^ (j + 2)) := by field_simp

theorem differentiable_archKernel : Differentiable ℝ archKernel := by
  have hA : archKernel = fun τ => archKernel 0 + ∑' n : ℕ, LevyEnergy.termK n τ :=
    funext LevyEnergy.archKernel_series
  have hs : Summable fun n : ℕ => 1 / 2 * (1 / α n ^ 2) := (summable_α_pow 0).mul_left _
  intro τ
  have hT := hasDerivAt_tsum hs (fun n y => hasDerivAt_termK n y) (fun n y => abs_f_one_le n y)
    (LevyEnergy.summable_termK 0) τ
  rw [hA]
  exact (hT.const_add (archKernel 0)).differentiableAt

theorem contDiff_archKernel : ContDiff ℝ (⊤ : ℕ∞) archKernel := by
  rw [contDiff_infty_iff_deriv]
  exact ⟨differentiable_archKernel, contDiff_deriv_archKernel⟩

/-- `cos(τ w)` has `k`-th derivative `kern k τ w`. -/
theorem iteratedDeriv_cos_mul (w : ℝ) (k : ℕ) :
    iteratedDeriv k (fun τ => Real.cos (τ * w)) = fun τ => kern k τ w := by
  induction k with
  | zero => funext τ; simp [kern]
  | succ k ih =>
    rw [iteratedDeriv_succ, ih]
    funext τ
    exact (hasDerivAt_kern k w τ).deriv

theorem abs_kern_le' (k : ℕ) (τ w : ℝ) : |kern k τ w| ≤ |w| ^ k := by
  unfold kern
  rw [abs_mul, abs_pow]
  have := Real.abs_cos_le_one (τ * w + k * (Real.pi / 2))
  have h0 : 0 ≤ |w| ^ k := by positivity
  nlinarith [abs_nonneg (Real.cos (τ * w + k * (Real.pi / 2)))]

/-- `m − μ` as a function. -/
theorem mmu_fun : mmu = fun τ => (archKernel τ - archKernel 45) +
    Real.sqrt 2 * Real.log 2 * (1 - Real.cos (τ * Real.log 2)) := funext mmu_eq

theorem contDiff_mmu : ContDiff ℝ (⊤ : ℕ∞) mmu := by
  rw [mmu_fun]
  exact (contDiff_archKernel.sub contDiff_const).add
    (contDiff_const.mul (contDiff_const.sub (Real.contDiff_cos.comp (contDiff_id.mul contDiff_const))))

theorem abs_iteratedDeriv_mmu_le (k : ℕ) (τ : ℝ) :
    |iteratedDeriv (k + 1) mmu τ| ≤ (k + 1)! * (4 ^ (k + 2) + 2) / 2 ^ (k + 1) +
      Real.sqrt 2 * Real.log 2 * Real.log 2 ^ (k + 1) := by
  have hA : ContDiff ℝ (⊤ : ℕ∞) (fun τ => archKernel τ - archKernel 45) := contDiff_archKernel.sub contDiff_const
  have hC : ContDiff ℝ (⊤ : ℕ∞) (fun τ => Real.sqrt 2 * Real.log 2 * (1 - Real.cos (τ * Real.log 2))) :=
    contDiff_const.mul (contDiff_const.sub (Real.contDiff_cos.comp (contDiff_id.mul contDiff_const)))
  rw [mmu_fun, iteratedDeriv_fun_add (hA.contDiffAt.of_le (by exact_mod_cast le_top))
    (hC.contDiffAt.of_le (by exact_mod_cast le_top))]
  have e1 : iteratedDeriv (k + 1) (fun τ => archKernel τ - archKernel 45) τ = iteratedDeriv (k + 1) archKernel τ := by
    rw [show (fun τ => archKernel τ - archKernel 45) = fun τ => -archKernel 45 + archKernel τ by
      funext τ; ring]
    exact iteratedDeriv_const_add (by omega) _
  have e2 : iteratedDeriv (k + 1) (fun τ => Real.sqrt 2 * Real.log 2 * (1 - Real.cos (τ * Real.log 2))) τ =
      -(Real.sqrt 2 * Real.log 2 * kern (k + 1) τ (Real.log 2)) := by
    have hcos : ContDiff ℝ (⊤ : ℕ∞) (fun τ => 1 - Real.cos (τ * Real.log 2)) :=
      contDiff_const.sub (Real.contDiff_cos.comp (contDiff_id.mul contDiff_const))
    rw [iteratedDeriv_const_mul _ (hcos.contDiffAt.of_le (by exact_mod_cast le_top))]
    rw [iteratedDeriv_const_sub (f := fun τ => Real.cos (τ * Real.log 2)) (by omega) (1 : ℝ)]
    have : iteratedDeriv (k + 1) (-fun τ => Real.cos (τ * Real.log 2)) τ =
        -iteratedDeriv (k + 1) (fun τ => Real.cos (τ * Real.log 2)) τ := iteratedDeriv_neg _ _ _
    rw [this, iteratedDeriv_cos_mul]
    ring
  rw [e1, e2]
  refine (abs_add_le _ _).trans (add_le_add (abs_iteratedDeriv_archKernel_le k τ) ?_)
  rw [abs_neg, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < Real.sqrt 2 * Real.log 2)]
  have hl : |Real.log 2| = Real.log 2 := abs_of_pos (Real.log_pos (by norm_num))
  have := abs_kern_le' (k + 1) τ (Real.log 2)
  rw [hl] at this
  exact mul_le_mul_of_nonneg_left this (by positivity)

theorem termK_le_termK45 (n : ℕ) {τ : ℝ} (h0 : 0 ≤ τ) (h45 : τ ≤ 45) :
    LevyEnergy.termK n τ ≤ LevyEnergy.termK n 45 := by
  unfold LevyEnergy.termK
  have hα : (0 : ℝ) < (n : ℝ) + 1 / 4 := by positivity
  have hc : (τ / 2) ^ 2 ≤ (45 / 2) ^ 2 := by nlinarith
  have : ((n : ℝ) + 1 / 4) / (((n : ℝ) + 1 / 4) ^ 2 + (45 / 2) ^ 2) ≤
      ((n : ℝ) + 1 / 4) / (((n : ℝ) + 1 / 4) ^ 2 + (τ / 2) ^ 2) :=
    div_le_div_of_nonneg_left hα.le (by positivity) (by linarith)
  linarith

/-- **`|m − μ| ≤ 15/2` on `[0, 45]`.** -/
theorem abs_mmu_le {τ : ℝ} (h0 : 0 ≤ τ) (h45 : τ ≤ 45) : |mmu τ| ≤ 15 / 2 := by
  rw [mmu_eq, LevyEnergy.archKernel_series τ, LevyEnergy.archKernel_series 45, add_sub_add_left_eq_sub]
  have hs1 := LevyEnergy.summable_termK τ
  have hs2 := LevyEnergy.summable_termK 45
  have ht0 : 0 ≤ ∑' n : ℕ, LevyEnergy.termK n τ := tsum_nonneg fun n => LevyEnergy.termK_nonneg n τ
  have ht1 : ∑' n : ℕ, LevyEnergy.termK n τ ≤ ∑' n : ℕ, LevyEnergy.termK n 45 :=
    hs1.tsum_le_tsum (fun n => termK_le_termK45 n h0 h45) hs2
  obtain ⟨-, ht2⟩ := RHClose.CertifiedTermK45.termK45_tsum_bounds
  have hκ := RHClose.ArchKernel45.sqrt2_mul_log2_lt
  have hκ0 : 0 ≤ Real.sqrt 2 * Real.log 2 := by
    have := Real.log_pos (by norm_num : (1 : ℝ) < 2); positivity
  have hc := Real.cos_le_one (τ * Real.log 2)
  have hc' := Real.neg_one_le_cos (τ * Real.log 2)
  have hw0 : 0 ≤ 1 - Real.cos (τ * Real.log 2) := by linarith
  have hw2 : 1 - Real.cos (τ * Real.log 2) ≤ 2 := by linarith
  have hp1 : 0 ≤ Real.sqrt 2 * Real.log 2 * (1 - Real.cos (τ * Real.log 2)) := mul_nonneg hκ0 hw0
  have hp2 : Real.sqrt 2 * Real.log 2 * (1 - Real.cos (τ * Real.log 2)) ≤ 1.04 * 2 :=
    mul_le_mul hκ.le hw2 hw0 (by norm_num)
  rw [abs_le]; constructor <;> norm_num at ht2 hp2 ⊢ <;> linarith

/-- Rational bounds for `|(m − μ)^{(c)}|` on `[0, 45]`. -/
def Mb (c : ℕ) : ℝ := if c = 0 then 15 / 2 else (c ! : ℝ) * (4 ^ (c + 1) + 2) / 2 ^ c + 26 / 25 * (7 / 10) ^ c

theorem abs_iteratedDeriv_mmu_le_Mb (c : ℕ) {τ : ℝ} (h0 : 0 ≤ τ) (h45 : τ ≤ 45) :
    |iteratedDeriv c mmu τ| ≤ Mb c := by
  rcases c with _ | k
  · simpa [Mb] using abs_mmu_le h0 h45
  · have h := abs_iteratedDeriv_mmu_le k τ
    have hκ := RHClose.ArchKernel45.sqrt2_mul_log2_lt
    obtain ⟨-, hl2⟩ := RHClose.CertifiedConstants24.log_two_bounds
    have hl0 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hl7 : Real.log 2 ≤ 7 / 10 := by norm_num at hl2 ⊢; linarith
    have hpow : Real.log 2 ^ (k + 1) ≤ (7 / 10) ^ (k + 1) := pow_le_pow_left₀ hl0.le hl7 _
    have hκ0 : 0 ≤ Real.sqrt 2 * Real.log 2 := by positivity
    have : Real.sqrt 2 * Real.log 2 * Real.log 2 ^ (k + 1) ≤ 26 / 25 * (7 / 10) ^ (k + 1) :=
      mul_le_mul (by norm_num at hκ ⊢; linarith) hpow (by positivity) (by norm_num)
    simp only [Mb, Nat.succ_ne_zero, if_false]
    push_cast at h ⊢
    linarith

/-- `B_k` for the integrand. -/
def BF (k : ℕ) : ℝ := ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * (121 / 100 * (11 / 10) ^ j) * Mb (k - j)

theorem abs_iteratedDeriv_gg_le {a : ℝ} (ha : 0 < a) (ha' : a ≤ 11 / 20) (i l j : ℕ) (τ : ℝ) :
    |iteratedDeriv j (gfun a i * gfun a l) τ| ≤ 121 / 100 * (11 / 10) ^ j := by
  rw [iteratedDeriv_mul ((contDiff_g a i).contDiffAt.of_le (by exact_mod_cast le_top))
    ((contDiff_g a l).contDiffAt.of_le (by exact_mod_cast le_top))]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm : ∀ m ∈ Finset.range (j + 1), |(j.choose m : ℝ) * iteratedDeriv m (gfun a i) τ *
      iteratedDeriv (j - m) (gfun a l) τ| ≤ (j.choose m : ℝ) * (4 * a ^ (j + 2)) := by
    intro m hm
    have hmj : m ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    rw [abs_mul, abs_mul, Nat.abs_cast]
    have h1 := abs_iteratedDeriv_g_le' ha i m τ
    have h2 := abs_iteratedDeriv_g_le' ha l (j - m) τ
    have e : 2 * a ^ (m + 1) * (2 * a ^ (j - m + 1)) = 4 * a ^ (j + 2) := by
      rw [show 4 * a ^ (j + 2) = 4 * (a ^ (m + 1) * a ^ (j - m + 1)) by
        rw [← pow_add]; congr 2; omega]
      ring
    calc (j.choose m : ℝ) * |iteratedDeriv m (gfun a i) τ| * |iteratedDeriv (j - m) (gfun a l) τ|
        ≤ (j.choose m : ℝ) * (2 * a ^ (m + 1)) * (2 * a ^ (j - m + 1)) := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left h1 (by positivity)) h2 (abs_nonneg _) (by positivity)
      _ = (j.choose m : ℝ) * (4 * a ^ (j + 2)) := by rw [mul_assoc, e]
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.sum_mul]
  have hsum : ∑ m ∈ Finset.range (j + 1), (j.choose m : ℝ) = 2 ^ j := by
    have := Nat.sum_range_choose j
    exact_mod_cast this
  rw [hsum]
  have hapow : a ^ (j + 2) ≤ (11 / 20) ^ (j + 2) := pow_le_pow_left₀ ha.le ha' _
  calc (2 : ℝ) ^ j * (4 * a ^ (j + 2)) ≤ 2 ^ j * (4 * (11 / 20) ^ (j + 2)) := by gcongr
    _ = 121 / 100 * (11 / 10) ^ j := by
        rw [show (11 / 10 : ℝ) ^ j = 2 ^ j * (11 / 20) ^ j by rw [← mul_pow]; norm_num, pow_add]
        ring

/-- **Every derivative of the integrand `gᵢ gₗ (m − μ)` on `[0, 45]`.** -/
theorem abs_iteratedDeriv_F_le {a : ℝ} (ha : 0 < a) (ha' : a ≤ 11 / 20) (i l k : ℕ) {τ : ℝ}
    (h0 : 0 ≤ τ) (h45 : τ ≤ 45) :
    |iteratedDeriv k (gfun a i * gfun a l * mmu) τ| ≤ BF k := by
  have hgg : ContDiff ℝ (⊤ : ℕ∞) (gfun a i * gfun a l) := (contDiff_g a i).mul (contDiff_g a l)
  rw [iteratedDeriv_mul (hgg.contDiffAt.of_le (by exact_mod_cast le_top))
    (contDiff_mmu.contDiffAt.of_le (by exact_mod_cast le_top))]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [abs_mul, abs_mul, Nat.abs_cast]
  apply mul_le_mul (mul_le_mul_of_nonneg_left (abs_iteratedDeriv_gg_le ha ha' i l j τ) (by positivity))
    (abs_iteratedDeriv_mmu_le_Mb (k - j) h0 h45) (abs_nonneg _) (by positivity)

end
end RHClose.IntegrandBounds

#print axioms RHClose.IntegrandBounds.contDiff_g
#print axioms RHClose.IntegrandBounds.abs_iteratedDeriv_g_le'
#print axioms RHClose.IntegrandBounds.contDiff_archKernel
#print axioms RHClose.IntegrandBounds.contDiff_mmu
#print axioms RHClose.IntegrandBounds.abs_iteratedDeriv_mmu_le
#print axioms RHClose.IntegrandBounds.abs_mmu_le
#print axioms RHClose.IntegrandBounds.abs_iteratedDeriv_mmu_le_Mb
#print axioms RHClose.IntegrandBounds.abs_iteratedDeriv_gg_le
#print axioms RHClose.IntegrandBounds.abs_iteratedDeriv_F_le
