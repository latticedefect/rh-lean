import Mathlib

/-!
V295 arithmetic objects for the full-convolution identity.
Multiplication of arithmetic functions is Dirichlet convolution. `pmul`
and `scale` below are explicitly pointwise operations.
-/

noncomputable section

open Finset ArithmeticFunction

namespace DesertTargetAudit.V295

def zetaAF : ArithmeticFunction ℝ := ArithmeticFunction.zeta
def muAF : ArithmeticFunction ℝ := ArithmeticFunction.moebius
def Z3 : ℝ := (riemannZeta (3 : ℂ)).re
def a : ℝ := 1 / Z3
def K : ℝ := 1 / (1 - a)
def lambda : ℝ := K - 1

/-- Pointwise real scalar multiplication, not convolution by a coefficient. -/
def scale (t : ℝ) (f : ArithmeticFunction ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n => t * f n, by simp⟩

def r : ArithmeticFunction ℝ := ⟨fun n => 1 / (n : ℝ)^2, by simp⟩
def u : ArithmeticFunction ℝ := muAF.pmul r
def P : ArithmeticFunction ℝ := u * zetaAF
def F : ArithmeticFunction ℝ := scale K P - scale lambda zetaAF
def R : ArithmeticFunction ℝ := r - 1
/-- The renewal prefactor uses convolution, unlike `u`. -/
def h : ArithmeticFunction ℝ := muAF * r

@[simp] theorem scale_apply (t : ℝ) (f : ArithmeticFunction ℝ) (n : ℕ) :
    scale t f n = t * f n := rfl

@[simp] theorem r_apply (n : ℕ) : r n = 1 / (n : ℝ)^2 := rfl

@[simp] theorem r_one : r 1 = 1 := by simp

theorem r_mul (m n : ℕ) : r (m * n) = r m * r n := by
  simp [r_apply, Nat.cast_mul, mul_pow, one_div, mul_comm]

@[simp] theorem zetaAF_apply {n : ℕ} (hn : n ≠ 0) : zetaAF n = 1 := by
  simp [zetaAF, ArithmeticFunction.zeta_apply_ne hn]

@[simp] theorem muAF_one : muAF 1 = 1 := by simp [muAF]

@[simp] theorem u_one : u 1 = 1 := by simp [u]

@[simp] theorem P_one : P 1 = 1 := by
  simp [P]

@[simp] theorem F_one : F 1 = 1 := by
  change K * P 1 - lambda * zetaAF 1 = 1
  simp [lambda]

/-- Twisting by the completely multiplicative `r` commutes with convolution. -/
theorem twist_mul (f g : ArithmeticFunction ℝ) :
    (f.pmul r) * (g.pmul r) = (f * g).pmul r := by
  ext n
  simp only [ArithmeticFunction.mul_apply, ArithmeticFunction.pmul_apply]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro p hp
  have hp' := (Nat.mem_divisorsAntidiagonal.mp hp).1
  rw [← hp', r_mul]
  ring

@[simp] theorem one_pmul_r : (1 : ArithmeticFunction ℝ).pmul r = 1 := by
  ext n
  by_cases hn : n = 1
  · subst n; simp
  · simp [hn]

@[simp] theorem muAF_mul_zetaAF : muAF * zetaAF = 1 := by
  exact ArithmeticFunction.coe_moebius_mul_coe_zeta

theorem u_mul_r : u * r = 1 := by
  have ht := twist_mul muAF zetaAF
  simpa [u, zetaAF, muAF] using ht

theorem r_mul_u : r * u = 1 := by rw [mul_comm, u_mul_r]

theorem P_mul_r : P * r = zetaAF := by
  rw [P, mul_right_comm u zetaAF r, u_mul_r, one_mul]

end DesertTargetAudit.V295
