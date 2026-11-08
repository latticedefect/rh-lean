import FullConvolutionPrefixes

/-! The logarithmic derivation for the unchanged arithmetic convolution. -/
noncomputable section
open Finset ArithmeticFunction
namespace DesertTargetAudit.V295

def D (f : ArithmeticFunction ℝ) : ArithmeticFunction ℝ := ArithmeticFunction.log.pmul f
def Lr : ArithmeticFunction ℝ := vonMangoldt.pmul r

@[simp] theorem D_apply (f : ArithmeticFunction ℝ) (n : ℕ) :
    D f n = Real.log n * f n := rfl

theorem D_mul (f g : ArithmeticFunction ℝ) : D (f * g) = D f * g + f * D g := by
  ext n
  simp only [D_apply, ArithmeticFunction.mul_apply, ArithmeticFunction.add_apply,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p hp
  obtain ⟨hp, hn⟩ := Nat.mem_divisorsAntidiagonal.mp hp
  have hp0 : p.1 ≠ 0 ∧ p.2 ≠ 0 := by
    constructor <;> intro h <;> apply hn <;> rw [← hp, h] <;> simp
  rw [← hp, Nat.cast_mul, Real.log_mul (by exact_mod_cast hp0.1) (by exact_mod_cast hp0.2)]
  ring

theorem D_sub (f g : ArithmeticFunction ℝ) : D (f - g) = D f - D g := by
  ext n
  change Real.log n * (f n - g n) = Real.log n * f n - Real.log n * g n
  ring

theorem D_scale (t : ℝ) (f : ArithmeticFunction ℝ) : D (scale t f) = scale t (D f) := by
  ext n
  simp only [D_apply, scale_apply]
  ring

theorem scale_mul (t : ℝ) (f g : ArithmeticFunction ℝ) :
    scale t (f * g) = scale t f * g := by
  ext n
  simp only [scale_apply, ArithmeticFunction.mul_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  ring

theorem D_zeta : D zetaAF = zetaAF * vonMangoldt := by
  rw [zetaAF, ArithmeticFunction.zeta_mul_vonMangoldt]
  ext n
  by_cases hn : n = 0
  · simp [hn]
  · simp [D_apply, ArithmeticFunction.zeta_apply_ne hn]

theorem D_mu : D muAF = -(muAF * vonMangoldt) := by
  have hz : D muAF * zetaAF = -vonMangoldt := by
    ext n
    change (D muAF * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) n = -vonMangoldt n
    rw [ArithmeticFunction.coe_mul_zeta_apply]
    simpa only [D_apply, muAF, ArithmeticFunction.log_apply, mul_comm] using
      (ArithmeticFunction.sum_moebius_mul_log_eq (n := n))
  calc
    D muAF = (D muAF * zetaAF) * muAF := by rw [mul_assoc, mul_comm zetaAF, muAF_mul_zetaAF, mul_one]
    _ = -(muAF * vonMangoldt) := by rw [hz]; ring

theorem D_u : D u = -(u * Lr) := by
  rw [u, Lr, twist_mul]
  have hd := D_mu
  ext n
  have hd' := congrArg (fun f : ArithmeticFunction ℝ => f n) hd
  simp only [D_apply, ArithmeticFunction.neg_apply] at hd'
  simp only [D_apply, ArithmeticFunction.pmul_apply, ArithmeticFunction.neg_apply]
  rw [← mul_assoc, hd']
  ring

theorem D_P : D P = P * vonMangoldt - P * Lr := by
  rw [P, D_mul, D_u, D_zeta]
  ring

theorem D_F : D F = F * vonMangoldt - (F + scale lambda zetaAF) * Lr := by
  rw [F, D_sub, D_scale, D_scale, D_P, D_zeta, scale_sub,
    scale_mul, scale_mul, scale_mul]
  ring

/-- Exact CONV: the logarithmic identity keeps every prime power and the
literal finite truncation of the inverse. -/
theorem full_convolution_identity (e : ℕ) :
    vonMangoldt * F_E e = D (F_E e) - D (c_E e) * F +
      (F_E e + scale lambda (G_E e)) * Lr := by
  rw [F_E, D_mul, D_F, G_E, ← mul_scale]
  ring

end DesertTargetAudit.V295
