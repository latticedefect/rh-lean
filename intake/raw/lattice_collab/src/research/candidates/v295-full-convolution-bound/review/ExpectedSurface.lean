import FullConvolutionBound

/-! Independent literal intended-object and hypothesis checks; no new mathematics. -/
noncomputable section
open Finset ArithmeticFunction
open DesertTargetAudit
open DesertTargetAudit.V295
namespace V295Review

theorem zeta_definition : zetaAF = (ArithmeticFunction.zeta : ArithmeticFunction ℝ) := rfl
theorem mu_definition : muAF = (ArithmeticFunction.moebius : ArithmeticFunction ℝ) := rfl
theorem r_definition (n : ℕ) : r n = 1 / (n : ℝ)^2 := rfl
theorem K_definition : K = 1 / (1 - 1 / (riemannZeta (3 : ℂ)).re) := rfl
theorem lambda_definition : lambda = K - 1 := rfl
theorem u_definition : u = muAF.pmul r := rfl
theorem h_definition : h = muAF * r := rfl
theorem P_definition : P = u * zetaAF := rfl
theorem F_definition (n : ℕ) : F n = K * P n - lambda * zetaAF n := rfl
theorem c_definition (n : ℕ) : c n = inverseCoeff n := rfl
theorem c_recursion {n : ℕ} (hn0 : n ≠ 0) (hn1 : n ≠ 1) :
    c n = -∑ d ∈ n.properDivisors, c d * F (n / d) := c_recurrence hn0 hn1
theorem c_at_zero : c 0 = 0 := ArithmeticFunction.map_zero
theorem c_at_one : c 1 = 1 := c_one
theorem inverse_left : c * F = 1 := c_mul_F
theorem inverse_right : F * c = 1 := F_mul_c
theorem inverse_identification (b : ArithmeticFunction ℝ) (hb : b * F = 1) : b = c :=
  inverse_unique b hb
theorem cutoff_definition (e n : ℕ) : c_E e n = if n ≤ e then c n else 0 := rfl
theorem F_E_definition (e : ℕ) : F_E e = c_E e * F := rfl
theorem G_E_definition (e : ℕ) : G_E e = c_E e * zetaAF := rfl
theorem C_E_definition (e : ℕ) : C_E e = ∑ d ∈ Icc 1 e, |c d| := rfl
theorem E_definition (x : ℝ) : E x = ⌊Real.sqrt x⌋₊ := rfl
theorem Q_definition (x w : ℝ) :
    Q x w = ⌈w * x / (((⌊Real.sqrt x⌋₊ : ℕ) : ℝ) + 1)⌉₊ - 1 := rfl
theorem block_definition (x w : ℝ) : V282.blk x w = Ico ⌈x⌉₊ ⌈w * x⌉₊ := rfl
theorem kernel_definition (x w : ℝ) (n : ℕ) :
    V282.kW x w n = ((∑ a ∈ Ico ⌈x⌉₊ ⌈w * x⌉₊, (a : ℝ) ^ (-(1 / 2 : ℝ))) -
      Real.sqrt n * (∑ a ∈ Ico ⌈x⌉₊ ⌈w * x⌉₊, (1 : ℝ) / a)) / n := rfl
theorem reader_definition (x w : ℝ) (g : ℕ → ℝ) :
    V282.deltaW x w g = ∑ n ∈ Ico ⌈x⌉₊ ⌈w * x⌉₊, V282.kW x w n * g n := rfl
theorem lower_definition (x w : ℝ) (q : ℕ) :
    lowerColumn x w q = ∑ m ∈ Ico (⌊Real.sqrt x⌋₊ + 1) ⌈w * x⌉₊
      with q * m ∈ V282.blk x w, V282.kW x w (q * m) * (c_E ⌊Real.sqrt x⌋₊ * F) m := rfl
theorem full_definition (x w : ℝ) :
    fullWeighted x w = V282.deltaW x w (fun n =>
      (vonMangoldt * (c_E ⌊Real.sqrt x⌋₊ * F)) n) := rfl
theorem lower_complete (x w : ℝ) {q : ℕ} (hq : 1 ≤ q) :
    {m : ℕ | E x < m ∧ q * m ∈ V282.blk x w} =
      ↑((Ico (E x + 1) ⌈w * x⌉₊).filter (fun m => q * m ∈ V282.blk x w)) :=
  lower_support_exact x w hq
theorem cutoff_zero {e n : ℕ} (hn2 : 2 ≤ n) (hne : n ≤ e) : F_E e n = 0 :=
  F_E_zero_range hn2 hne
theorem actual_product {n : ℕ} (hn : n ≠ 0) :
    F n = K * (∏ p ∈ n.primeFactors, (1 - 1 / (p : ℝ)^2)) - (K - 1) :=
  F_eq_prime_product hn
theorem actual_zeta : Z3 = ∑' n : ℕ, 1 / (n : ℝ)^3 := Z3_eq_tsum
theorem actual_moebius_mean : (∑' n : ℕ, muAF n / (n : ℝ)^3) = 1 / (riemannZeta (3 : ℂ)).re :=
  mu_cubic_mean
theorem actual_renewal (e : ℕ) : C_E e ≤ (e : ℝ) * ((1 + Nat.log2 e : ℕ) : ℝ) :=
  C_E_le_mul_J e
theorem actual_signed_prefix (T : ℝ) (hT : 0 ≤ T) :
    |∑ n ∈ Icc 1 ⌊T⌋₊, F n| ≤ 5 := prefix_F_abs_le T hT
theorem actual_truncated_prefix (e : ℕ) (T : ℝ) (hT : 0 ≤ T) :
    |∑ n ∈ Icc 1 ⌊T⌋₊, F_E e n| ≤ 5 * ∑ d ∈ Icc 1 e, |c d| :=
  prefix_F_E_abs_le e T hT
theorem derivative_definition (f : ArithmeticFunction ℝ) (n : ℕ) :
    D f n = Real.log n * f n := rfl
theorem Mangoldt_weight (n : ℕ) : Lr n = vonMangoldt n / (n : ℝ)^2 := Lr_apply n
theorem CONV (e : ℕ) : vonMangoldt * F_E e = D (F_E e) - D (c_E e) * F +
    (F_E e + scale lambda (G_E e)) * Lr := full_convolution_identity e
theorem DESCENT {x : ℝ} (w : ℝ) (hx : 256 ≤ x) :
    V282.deltaW x w vonMangoldt + ∑ q ∈ Icc 2 (Q x w), vonMangoldt q * lowerColumn x w q =
      fullWeighted x w := exact_descent w hx
theorem strict_descent {x w : ℝ} (hx : 256 ≤ x) (hw : w = 2 ∨ w = 4) :
    (Q x w : ℝ) < 4 * Real.sqrt x ∧ 4 * Real.sqrt x < x := strict_descent_support hx hw
theorem kernel_bound {x w : ℝ} (hx : 128 ≤ x) (hw : w = 2 ∨ w = 4)
    {n : ℕ} (hn : n ∈ V282.blk x w) : |V282.kW x w n| ≤ 7 / Real.sqrt x :=
  V291.kW_abs_le hx hw hn
theorem full630 {x w : ℝ} (hx : 256 ≤ x) (hw : w = 2 ∨ w = 4) :
    |fullWeighted x w| ≤ 630 * (1 + Real.log (4 * x))^2 := fullWeighted_abs_le hx hw
theorem full630_literal {x w : ℝ} (hx : 256 ≤ x) (hw : w = 2 ∨ w = 4) :
    |∑ n ∈ Ico ⌈x⌉₊ ⌈w * x⌉₊, V282.kW x w n *
      (vonMangoldt * (c_E ⌊Real.sqrt x⌋₊ * F)) n| ≤ 630 * (1 + Real.log (4 * x))^2 :=
  fullWeighted_abs_le hx hw
theorem combined630 {x w : ℝ} (hx : 256 ≤ x) (hw : w = 2 ∨ w = 4) :
    |V282.deltaW x w vonMangoldt + ∑ q ∈ Icc 2 (Q x w), vonMangoldt q * lowerColumn x w q| ≤
      630 * (1 + Real.log (4 * x))^2 := combined_reader_abs_le hx hw
theorem compensated630 {x w : ℝ} (hx : 256 ≤ x) (hw : w = 2 ∨ w = 4) :
    |V282.deltaW x w (fun n => vonMangoldt n - 1) +
      ∑ q ∈ Icc 2 (Q x w), vonMangoldt q * lowerColumn x w q| ≤
      630 * (1 + Real.log (4 * x))^2 := compensated_combined_reader_abs_le hx hw

end V295Review
