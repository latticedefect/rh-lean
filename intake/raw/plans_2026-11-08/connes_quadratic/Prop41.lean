import Mathlib
import Definitions.Def_RH_DoorsMisc_ConnesVSFull

/-!
# Connes–van Suijlekom, Proposition 4.1: the matrix of the form of a distribution on `[0, L]`

Tom: "okkay formalize and see how they compare to the sealed and intake", "we have the lean mcp".

Reference: A. Connes, W. D. van Suijlekom, *Quadratic forms, real zeros and echoes of the spectral action*,
arXiv:2511.23257 (`literature/papers/connes2025quadraticforms.pdf`), §4 and §4.1, equations (5)–(10), p. 7.

For `L > 0`, `U_n(x) = L^{-1/2} exp(2πinx/L)` on `[0, L]` and zero outside, `f*(x) = conj f(−x)` and
`(f* ∗ g)(y) = ∫ conj f(x − y) g(x) dx`, a real distribution `D` on `[0, L]` gives the form `(7)` with matrix
`q_{mn} = ∫₀^L ((U_m* ∗ U_n)(y) + (U_m* ∗ U_n)(−y)) D(y) dy`. Proposition 4.1: with
`ψ(x) = (1/π) ∫₀^L sin(2πx(1 − y/L)) D(y) dy`, `q_{mn} = (ψ(m) − ψ(n))/(m − n)` for `m ≠ n` and `q_{nn} = ψ'(n)`.

Here: the reduction of the full-line convolution to an interval, equations (8) and (9), Proposition 4.1 for a
Dirac mass `δ_y` with `y ∈ [0, L]`, and the sealed `RH.ConnesVS.SpecialQ` (the hypothesis `hq` of
`RH.ConnesVS.theorem_6_1`) for a finite real combination of Dirac masses in `[0, L]` and for an integrable real
density on `[0, L]`; then, with `L = log x`, for the pole density `2 cosh(y/2)`, the prime comb
`−Σ_{1 ≤ k ≤ ⌊x⌋} Λ(k) k^{−1/2} δ_{log k}` and their sum. The archimedean part of the Weil kernel, a distribution
with a logarithmic singularity at `0`, is neither of the two types and is not covered.

Intake (not built). Compile from the repository root: `lake env lean intake/raw/plans_2026-11-08/connes_quadratic/Prop41.lean`.
-/

namespace RH.ConnesVSQuad

open MeasureTheory Real Complex

/-- The basis vector `U_n(x) = L^{-1/2} exp(2πinx/L)` on `[0, L]`, extended by zero to `ℝ`. -/
noncomputable def Ub (L : ℝ) (n : ℤ) : ℝ → ℂ :=
  Set.indicator (Set.Icc 0 L)
    (fun x => ((L ^ (-(1/2:ℝ)) : ℝ) : ℂ) * Complex.exp (2 * π * Complex.I * n * x / L))

/-- The convolution `(f* ∗ g)(y) = ∫ conj f(x − y) g(x) dx` over the whole line, with `f*(x) = conj f(−x)`. -/
noncomputable def convStar (f g : ℝ → ℂ) (y : ℝ) : ℂ := ∫ x, star (f (x - y)) * g x

/-- The point kernel `(U_m* ∗ U_n)(y) + (U_m* ∗ U_n)(−y)`. -/
noncomputable def qPt (L y : ℝ) (m n : ℤ) : ℂ :=
  convStar (Ub L m) (Ub L n) y + convStar (Ub L m) (Ub L n) (-y)

lemma star_mul_exp {L : ℝ} (hL : 0 < L) (m n : ℤ) (x y : ℝ) :
    star (((L ^ (-(1/2:ℝ)) : ℝ) : ℂ) * Complex.exp (2 * π * Complex.I * m * ((x - y : ℝ) : ℂ) / L)) *
      (((L ^ (-(1/2:ℝ)) : ℝ) : ℂ) * Complex.exp (2 * π * Complex.I * n * x / L)) =
    ((1 / L : ℝ) : ℂ) * Complex.exp (2 * π * Complex.I * m * (y - x) / L + 2 * π * Complex.I * n * x / L) := by
  have h1 : (L ^ (-(1/2:ℝ)) : ℝ) * L ^ (-(1/2:ℝ)) = 1 / L := by
    rw [← Real.rpow_add hL]; norm_num; rw [Real.rpow_neg_one]
  rw [star_mul', Complex.star_def, ← Complex.exp_conj, Complex.conj_ofReal]
  rw [mul_mul_mul_comm, ← Complex.ofReal_mul, h1, ← Complex.exp_add]
  congr 2
  simp only [map_div₀, map_mul, map_sub, Complex.conj_ofReal, Complex.conj_I, map_intCast,
    map_ofNat, Complex.ofReal_sub]
  ring

lemma integrand_pos {L y : ℝ} (hL : 0 < L) (hy0 : 0 ≤ y) (m n : ℤ) (x : ℝ) :
    star (Ub L m (x - y)) * Ub L n x =
      Set.indicator (Set.Icc y L) (fun x => ((1 / L : ℝ) : ℂ) *
        Complex.exp (2 * π * Complex.I * m * (y - x) / L + 2 * π * Complex.I * n * x / L)) x := by
  by_cases hx : x ∈ Set.Icc y L
  · rw [Set.indicator_of_mem hx]
    have h1 : x - y ∈ Set.Icc 0 L := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have h2 : x ∈ Set.Icc 0 L := ⟨by linarith [hx.1], hx.2⟩
    simp only [Ub, Set.indicator_of_mem h1, Set.indicator_of_mem h2]
    exact star_mul_exp hL m n x y
  · rw [Set.indicator_of_notMem hx]
    simp only [Set.mem_Icc, not_and_or, not_le] at hx
    rcases hx with hx | hx
    · have : x - y ∉ Set.Icc 0 L := fun h => by linarith [h.1]
      simp [Ub, Set.indicator_of_notMem this]
    · have : x ∉ Set.Icc 0 L := fun h => by linarith [h.2]
      simp [Ub, Set.indicator_of_notMem this]

lemma integrand_neg {L y : ℝ} (hL : 0 < L) (hy0 : 0 ≤ y) (m n : ℤ) (x : ℝ) :
    star (Ub L m (x - -y)) * Ub L n x =
      Set.indicator (Set.Icc 0 (L - y)) (fun x => ((1 / L : ℝ) : ℂ) *
        Complex.exp (2 * π * Complex.I * m * (-y - x) / L + 2 * π * Complex.I * n * x / L)) x := by
  by_cases hx : x ∈ Set.Icc 0 (L - y)
  · rw [Set.indicator_of_mem hx]
    have h1 : x - -y ∈ Set.Icc 0 L := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have h2 : x ∈ Set.Icc 0 L := ⟨hx.1, by linarith [hx.2]⟩
    simp only [Ub, Set.indicator_of_mem h1, Set.indicator_of_mem h2]
    rw [star_mul_exp hL m n x (-y)]
    push_cast
    ring_nf
  · rw [Set.indicator_of_notMem hx]
    simp only [Set.mem_Icc, not_and_or, not_le] at hx
    rcases hx with hx | hx
    · have : x ∉ Set.Icc 0 L := fun h => by linarith [h.1]
      simp [Ub, Set.indicator_of_notMem this]
    · have : x - -y ∉ Set.Icc 0 L := fun h => by linarith [h.2]
      simp only [Ub, Set.indicator_of_notMem this, star_zero, zero_mul]

/-- For `0 ≤ y ≤ L`, the full-line convolution `(U_m* ∗ U_n)(y)` is the integral over `[y, L]` of
`L⁻¹ exp(2πim(y − x)/L + 2πinx/L)`: the supports of `x ↦ U_m(x − y)` and `U_n` meet in `[y, L]`.
This is the first step of the computation of the matrix of the form in Proposition 4.1. -/
theorem convStar_Ub_pos {L y : ℝ} (hL : 0 < L) (hy0 : 0 ≤ y) (hyL : y ≤ L) (m n : ℤ) :
    convStar (Ub L m) (Ub L n) y =
      ∫ x in y..L, ((1 / L : ℝ) : ℂ) *
        Complex.exp (2 * π * Complex.I * m * (y - x) / L + 2 * π * Complex.I * n * x / L) := by
  unfold convStar
  simp_rw [integrand_pos hL hy0 m n]
  rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hyL]

/-- For `0 ≤ y ≤ L`, the full-line convolution `(U_m* ∗ U_n)(−y)` is the integral over `[0, L − y]` of
`L⁻¹ exp(2πim(−y − x)/L + 2πinx/L)`: the supports of `x ↦ U_m(x + y)` and `U_n` meet in `[0, L − y]`.
This is the reflected half of the computation of the matrix of the form in Proposition 4.1. -/
theorem convStar_Ub_neg {L y : ℝ} (hL : 0 < L) (hy0 : 0 ≤ y) (hyL : y ≤ L) (m n : ℤ) :
    convStar (Ub L m) (Ub L n) (-y) =
      ∫ x in (0:ℝ)..(L - y), ((1 / L : ℝ) : ℂ) *
        Complex.exp (2 * π * Complex.I * m * (-y - x) / L + 2 * π * Complex.I * n * x / L) := by
  unfold convStar
  simp_rw [integrand_neg hL hy0 m n]
  rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith)]

/-- `(f* ∗ g)(−y) = conj ((g* ∗ f)(y))`. -/
theorem convStar_neg (f g : ℝ → ℂ) (y : ℝ) : convStar f g (-y) = star (convStar g f y) := by
  unfold convStar
  rw [← integral_sub_right_eq_self (fun x => star (f (x - -y)) * g x) y]
  rw [Complex.star_def, ← integral_conj]
  congr 1
  funext x
  simp [mul_comm]

/-- For `0 ≤ y ≤ L` and `m ≠ n`: `(U_m* ∗ U_n)(y) = (exp(2πimy/L) − exp(2πiny/L))/(2πi(n − m))`. -/
theorem convStar_Ub_off {L y : ℝ} (hL : 0 < L) (hy0 : 0 ≤ y) (hyL : y ≤ L) {m n : ℤ}
    (hmn : m ≠ n) :
    convStar (Ub L m) (Ub L n) y =
      (Complex.exp (2 * π * Complex.I * m * y / L) - Complex.exp (2 * π * Complex.I * n * y / L)) /
        (2 * π * Complex.I * (n - m)) := by
  rw [convStar_Ub_pos hL hy0 hyL]
  set c : ℂ := 2 * π * Complex.I * (n - m) / L with hc
  have hL' : (L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
  have hnm : ((n : ℂ) - m) ≠ 0 := by
    rw [sub_ne_zero]; exact_mod_cast hmn.symm
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hc0 : c ≠ 0 := by
    rw [hc]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hpi) Complex.I_ne_zero)
      hnm) hL'
  have hint : ∀ x : ℝ, ((1 / L : ℝ) : ℂ) *
      Complex.exp (2 * π * Complex.I * m * (y - x) / L + 2 * π * Complex.I * n * x / L)
      = ((1 / L : ℝ) : ℂ) * (Complex.exp (2 * π * Complex.I * m * y / L) *
          Complex.exp (c * x)) := by
    intro x
    rw [← Complex.exp_add]
    congr 2
    rw [hc]; ring
  simp_rw [hint]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_exp_mul_complex hc0, ← mul_assoc]
  have hcL : Complex.exp (c * L) = 1 := by
    have : c * L = ((n - m : ℤ) : ℂ) * (2 * π * Complex.I) := by
      rw [hc]; push_cast; field_simp
    rw [this, Complex.exp_int_mul_two_pi_mul_I]
  have hcy : Complex.exp (2 * π * Complex.I * m * y / L) * Complex.exp (c * y) =
      Complex.exp (2 * π * Complex.I * n * y / L) := by
    rw [← Complex.exp_add]; congr 1; rw [hc]; field_simp; ring
  have key : (((1 / L : ℝ) : ℂ) * Complex.exp (2 * π * Complex.I * m * y / L)) *
      ((Complex.exp (c * L) - Complex.exp (c * y)) / c) =
      ((1 / L : ℝ) : ℂ) * (Complex.exp (2 * π * Complex.I * m * y / L) -
        Complex.exp (2 * π * Complex.I * m * y / L) * Complex.exp (c * y)) / c := by
    rw [hcL]; ring
  rw [key, hcy, hc]
  push_cast
  field_simp

/-- For `0 ≤ y ≤ L`: `(U_n* ∗ U_n)(y) = (1 − y/L) exp(2πiny/L)`. -/
theorem convStar_Ub_diag {L y : ℝ} (hL : 0 < L) (hy0 : 0 ≤ y) (hyL : y ≤ L) (n : ℤ) :
    convStar (Ub L n) (Ub L n) y = ((1 - y / L : ℝ) : ℂ) * Complex.exp (2 * π * Complex.I * n * y / L) := by
  rw [convStar_Ub_pos hL hy0 hyL]
  have hint : ∀ x : ℝ, ((1 / L : ℝ) : ℂ) *
      Complex.exp (2 * π * Complex.I * n * (y - x) / L + 2 * π * Complex.I * n * x / L)
      = ((1 / L : ℝ) : ℂ) * Complex.exp (2 * π * Complex.I * n * y / L) := by
    intro x
    congr 2
    ring
  simp_rw [hint]
  rw [intervalIntegral.integral_const]
  have hL' : (L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
  rw [Complex.real_smul]
  push_cast
  field_simp

lemma exp_arg (L y : ℝ) (n : ℤ) :
    Complex.exp (2 * π * Complex.I * n * y / L) =
      (Real.cos (2 * π * n * y / L) : ℂ) + (Real.sin (2 * π * n * y / L) : ℂ) * Complex.I := by
  have h : 2 * π * Complex.I * n * y / L = ((2 * π * n * y / L : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]

/-- **Equation (8).** For `0 ≤ y ≤ L` and `n ≠ m`:
`(U_m* ∗ U_n)(y) + (U_m* ∗ U_n)(−y) = (sin(2πmy/L) − sin(2πny/L))/(π(n − m))`.
This is the off-diagonal kernel of Proposition 4.1, from which the special form of `SpecialQ` follows. -/
theorem qPt_off {L y : ℝ} (hL : 0 < L) (hy0 : 0 ≤ y) (hyL : y ≤ L) {m n : ℤ} (hmn : m ≠ n) :
    qPt L y m n =
      (((Real.sin (2 * π * m * y / L) - Real.sin (2 * π * n * y / L)) / (π * (n - m)) : ℝ) : ℂ) := by
  unfold qPt
  rw [convStar_neg, convStar_Ub_off hL hy0 hyL hmn, convStar_Ub_off hL hy0 hyL hmn.symm,
    exp_arg, exp_arg]
  have hnm : ((n : ℂ) - m) ≠ 0 := by
    rw [sub_ne_zero]; exact_mod_cast hmn.symm
  have hmn' : ((m : ℂ) - n) ≠ 0 := by
    rw [sub_ne_zero]; exact_mod_cast hmn
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  simp only [Complex.star_def, map_div₀, map_sub, map_add, map_mul, Complex.conj_ofReal,
    Complex.conj_I, map_intCast, map_ofNat]
  push_cast
  field_simp
  ring

/-- **Equation (9).** For `0 ≤ y ≤ L`:
`(U_n* ∗ U_n)(y) + (U_n* ∗ U_n)(−y) = 2(1 − y/L) cos(2πny/L)`.
This is the diagonal kernel of Proposition 4.1, from which the diagonal of `SpecialQ` follows. -/
theorem qPt_diag {L y : ℝ} (hL : 0 < L) (hy0 : 0 ≤ y) (hyL : y ≤ L) (n : ℤ) :
    qPt L y n n = ((2 * (1 - y / L) * Real.cos (2 * π * n * y / L) : ℝ) : ℂ) := by
  unfold qPt
  rw [convStar_neg, convStar_Ub_diag hL hy0 hyL, exp_arg]
  simp only [Complex.star_def, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

/-- For `0 ≤ y ≤ L` the point kernel is real, so taking its real part loses nothing. -/
theorem qPt_re {L y : ℝ} (hL : 0 < L) (hy0 : 0 ≤ y) (hyL : y ≤ L) (m n : ℤ) :
    ((qPt L y m n).re : ℂ) = qPt L y m n := by
  rcases eq_or_ne m n with rfl | hmn
  · rw [qPt_diag hL hy0 hyL, Complex.ofReal_re]
  · rw [qPt_off hL hy0 hyL hmn, Complex.ofReal_re]

/-! ## Proposition 4.1 for a Dirac mass -/

/-- `ψ_y(x) = (1/π) sin(2πx(1 − y/L))`, the function `ψ` of Proposition 4.1 for `D = δ_y`. -/
noncomputable def psiDirac (L y : ℝ) (x : ℝ) : ℝ := (1 / π) * Real.sin (2 * π * x * (1 - y / L))

lemma psiDirac_int (L y : ℝ) (n : ℤ) :
    psiDirac L y n = -(1 / π) * Real.sin (2 * π * n * y / L) := by
  unfold psiDirac
  rw [show 2 * π * (n : ℝ) * (1 - y / L) = (n : ℝ) * (2 * π) - 2 * π * n * y / L by ring,
    Real.sin_int_mul_two_pi_sub]
  ring

lemma hasDerivAt_psiDirac (L y x : ℝ) :
    HasDerivAt (psiDirac L y) (2 * (1 - y / L) * Real.cos (2 * π * x * (1 - y / L))) x := by
  have h1 : HasDerivAt (fun x => 2 * π * x * (1 - y / L)) (2 * π * (1 - y / L)) x := by
    simpa using ((hasDerivAt_id x).const_mul (2 * π)).mul_const (1 - y / L)
  refine (h1.sin.const_mul (1 / π)).congr_deriv ?_
  field_simp

lemma deriv_psiDirac_int (L y : ℝ) (n : ℤ) :
    deriv (psiDirac L y) n = 2 * (1 - y / L) * Real.cos (2 * π * n * y / L) := by
  rw [(hasDerivAt_psiDirac L y n).deriv,
    show 2 * π * (n : ℝ) * (1 - y / L) = (n : ℝ) * (2 * π) - 2 * π * n * y / L by ring,
    Real.cos_int_mul_two_pi_sub]

lemma psiDirac_neg (L y x : ℝ) : psiDirac L y (-x) = -psiDirac L y x := by
  unfold psiDirac
  rw [show 2 * π * (-x) * (1 - y / L) = -(2 * π * x * (1 - y / L)) by ring, Real.sin_neg]
  ring

lemma deriv_psiDirac_neg (L y x : ℝ) : deriv (psiDirac L y) (-x) = deriv (psiDirac L y) x := by
  rw [(hasDerivAt_psiDirac L y (-x)).deriv, (hasDerivAt_psiDirac L y x).deriv,
    show 2 * π * (-x) * (1 - y / L) = -(2 * π * x * (1 - y / L)) by ring, Real.cos_neg]

/-- **Proposition 4.1, off-diagonal, for `D = δ_y`.** For `0 ≤ y ≤ L` and `m ≠ n`, the point kernel is
the divided difference `(ψ_y(m) − ψ_y(n))/(m − n)`. This is the `off` field of `SpecialQ`. -/
theorem qPt_off_psi {L y : ℝ} (hL : 0 < L) (hy0 : 0 ≤ y) (hyL : y ≤ L) {m n : ℤ} (hmn : m ≠ n) :
    qPt L y m n = (((psiDirac L y m - psiDirac L y n) / ((m : ℝ) - n) : ℝ) : ℂ) := by
  rw [qPt_off hL hy0 hyL hmn, psiDirac_int, psiDirac_int]
  have h1 : (m : ℝ) - n ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hmn)
  have h2 : (n : ℝ) - m ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hmn.symm)
  congr 1
  field_simp
  rw [show (n : ℝ) - m = -((m : ℝ) - n) by ring]
  ring

/-- **Proposition 4.1, diagonal, for `D = δ_y`.** For `0 ≤ y ≤ L`, the point kernel on the diagonal is
`ψ_y'(n)`. This is the `diag` field of `SpecialQ`. -/
theorem qPt_diag_psi {L y : ℝ} (hL : 0 < L) (hy0 : 0 ≤ y) (hyL : y ≤ L) (n : ℤ) :
    qPt L y n n = ((deriv (psiDirac L y) n : ℝ) : ℂ) := by
  rw [qPt_diag hL hy0 hyL, deriv_psiDirac_int]

/-- `D = δ_0` gives twice the inner product: the point kernel at `y = 0` is `2` on the diagonal and `0` off it.
On the path: adding `c δ_0` to `D` adds `2c` to `a` and leaves `b`, the paper's normalisation of the lowest
eigenvalue of `Q`. -/
theorem qPt_zero {L : ℝ} (hL : 0 < L) (m n : ℤ) : qPt L 0 m n = if m = n then 2 else 0 := by
  split_ifs with h
  · subst h; rw [qPt_diag hL le_rfl hL.le]; simp
  · rw [qPt_off hL le_rfl hL.le h]; simp

/-! ## The special form for finite combinations of Dirac masses -/

/-- `SpecialQ` is additive: the sum of two kernels of the special form is of the special form. -/
theorem specialQ_add {q q' : ℤ → ℤ → ℝ} {a a' b b' : ℤ → ℝ} (h : RH.ConnesVS.SpecialQ q a b)
    (h' : RH.ConnesVS.SpecialQ q' a' b') :
    RH.ConnesVS.SpecialQ (fun m n => q m n + q' m n) (fun n => a n + a' n) (fun n => b n + b' n) := by
  refine ⟨fun n => by rw [h.diag, h'.diag], fun m n hmn => ?_, fun n => by rw [h.a_even, h'.a_even],
    fun n => by rw [h.b_odd, h'.b_odd]; ring⟩
  rw [h.off m n hmn, h'.off m n hmn, ← add_div]
  ring

/-- The matrix `q_{mn} = Σ_{k∈s} w_k ((U_m* ∗ U_n)(y_k) + (U_m* ∗ U_n)(−y_k))` of the form `(7)` for
`D = Σ_{k∈s} w_k δ_{y_k}`. -/
noncomputable def qDirac {ι : Type*} (L : ℝ) (s : Finset ι) (w y : ι → ℝ) (m n : ℤ) : ℝ :=
  ∑ k ∈ s, w k * (qPt L (y k) m n).re

/-- `ψ(x) = (1/π) Σ_{k∈s} w_k sin(2πx(1 − y_k/L))`, the function `ψ` of Proposition 4.1 for
`D = Σ_{k∈s} w_k δ_{y_k}`. -/
noncomputable def psiDiracComb {ι : Type*} (L : ℝ) (s : Finset ι) (w y : ι → ℝ) (x : ℝ) : ℝ :=
  ∑ k ∈ s, w k * psiDirac L (y k) x

lemma deriv_psiDiracComb {ι : Type*} (L : ℝ) (s : Finset ι) (w y : ι → ℝ) (x : ℝ) :
    deriv (psiDiracComb L s w y) x = ∑ k ∈ s, w k * deriv (psiDirac L (y k)) x := by
  have h := HasDerivAt.fun_sum (u := s) (A := fun k x => w k * psiDirac L (y k) x)
    (fun k _ => (hasDerivAt_psiDirac L (y k) x).const_mul (w k))
  rw [show psiDiracComb L s w y = fun x => ∑ k ∈ s, w k * psiDirac L (y k) x from rfl, h.deriv]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [(hasDerivAt_psiDirac L (y k) x).deriv]

/-- **Proposition 4.1 for `D = Σ_k w_k δ_{y_k}`.** For a finite real combination of Dirac masses at points
`y_k ∈ [0, L]`, the matrix of the form satisfies `SpecialQ` with `b n = ψ(n)` and `a n = ψ'(n)`.
This discharges the `SpecialQ` hypothesis of `theorem_6_1` for such kernels, the prime part of the Weil
kernel among them. -/
theorem specialQ_dirac {ι : Type*} {L : ℝ} (hL : 0 < L) (s : Finset ι) (w y : ι → ℝ)
    (hy : ∀ k ∈ s, y k ∈ Set.Icc 0 L) :
    RH.ConnesVS.SpecialQ (qDirac L s w y) (fun n => deriv (psiDiracComb L s w y) n)
      (fun n => psiDiracComb L s w y n) := by
  refine ⟨fun n => ?_, fun m n hmn => ?_, fun n => ?_, fun n => ?_⟩
  · rw [deriv_psiDiracComb]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [qPt_diag_psi hL (hy k hk).1 (hy k hk).2, Complex.ofReal_re]
  · rw [qDirac, psiDiracComb, psiDiracComb, ← Finset.sum_sub_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [qPt_off_psi hL (hy k hk).1 (hy k hk).2 hmn, Complex.ofReal_re]
    ring
  · rw [deriv_psiDiracComb, deriv_psiDiracComb]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Int.cast_neg, deriv_psiDirac_neg]
  · rw [psiDiracComb, psiDiracComb, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Int.cast_neg, psiDirac_neg]
    ring

/-! ## The special form for an integrable density -/

/-- The matrix `q_{mn} = ∫₀^L D(y) ((U_m* ∗ U_n)(y) + (U_m* ∗ U_n)(−y)) dy` of the form `(7)` for a density `D`. -/
noncomputable def qDensity (L : ℝ) (D : ℝ → ℝ) (m n : ℤ) : ℝ :=
  ∫ y in (0:ℝ)..L, D y * (qPt L y m n).re

/-- `ψ(x) = (1/π) ∫₀^L sin(2πx(1 − y/L)) D(y) dy`, the function `ψ` of Proposition 4.1 for a density `D`. -/
noncomputable def psiDensity (L : ℝ) (D : ℝ → ℝ) (x : ℝ) : ℝ :=
  (1 / π) * ∫ y in (0:ℝ)..L, Real.sin (2 * π * x * (1 - y / L)) * D y

lemma psiDensity_eq (L : ℝ) (D : ℝ → ℝ) (x : ℝ) :
    psiDensity L D x = ∫ y in (0:ℝ)..L, psiDirac L y x * D y := by
  unfold psiDensity psiDirac
  rw [← intervalIntegral.integral_const_mul]
  congr 1; funext y; ring

lemma continuous_psiDirac_left (L x : ℝ) : Continuous fun y => psiDirac L y x := by
  unfold psiDirac; fun_prop

lemma intervalIntegrable_psiDirac_mul {L : ℝ} {D : ℝ → ℝ} (hD : IntervalIntegrable D volume 0 L)
    (x : ℝ) : IntervalIntegrable (fun y => psiDirac L y x * D y) volume 0 L :=
  hD.continuousOn_mul (continuous_psiDirac_left L x).continuousOn

/-- Differentiation under the integral sign: `ψ'(x) = 2 ∫₀^L (1 − y/L) cos(2πx(1 − y/L)) D(y) dy` for an
integrable density `D`. This identifies the diagonal `a n = ψ'(n)` of `SpecialQ` with the integral of `(9)`. -/
theorem hasDerivAt_psiDensity {L : ℝ} (hL : 0 < L) {D : ℝ → ℝ} (hD : IntervalIntegrable D volume 0 L)
    (x : ℝ) :
    HasDerivAt (psiDensity L D)
      (∫ y in (0:ℝ)..L, 2 * (1 - y / L) * Real.cos (2 * π * x * (1 - y / L)) * D y) x := by
  have hfun : psiDensity L D = fun x => ∫ y in (0:ℝ)..L, psiDirac L y x * D y :=
    funext (psiDensity_eq L D)
  rw [hfun]
  have hbound : ∀ᵐ t ∂(volume : Measure ℝ), t ∈ Set.uIoc 0 L → ∀ x' ∈ (Set.univ : Set ℝ),
      ‖2 * (1 - t / L) * Real.cos (2 * π * x' * (1 - t / L)) * D t‖ ≤ 2 * ‖D t‖ := by
    refine Filter.Eventually.of_forall fun t ht x' _ => ?_
    rw [Set.uIoc_of_le hL.le] at ht
    have h1 : 0 ≤ 1 - t / L := by rw [sub_nonneg, div_le_one hL]; exact ht.2
    have h2 : 1 - t / L ≤ 1 := by have := div_nonneg ht.1.le hL.le; linarith
    have hc := Real.abs_cos_le_one (2 * π * x' * (1 - t / L))
    simp only [Real.norm_eq_abs, abs_mul, abs_two, abs_of_nonneg h1]
    calc 2 * (1 - t / L) * |Real.cos (2 * π * x' * (1 - t / L))| * |D t|
        ≤ 2 * 1 * 1 * |D t| := by gcongr
      _ = 2 * |D t| := by ring
  have key := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜 := ℝ)
    (μ := volume) (a := 0) (b := L) (F := fun x y => psiDirac L y x * D y)
    (F' := fun x y => 2 * (1 - y / L) * Real.cos (2 * π * x * (1 - y / L)) * D y)
    (x₀ := x) (s := Set.univ) (bound := fun y => 2 * ‖D y‖) Filter.univ_mem
    (Filter.Eventually.of_forall fun x' =>
      (intervalIntegrable_psiDirac_mul hD x').def'.aestronglyMeasurable)
    (intervalIntegrable_psiDirac_mul hD x)
    ((hD.continuousOn_mul (g := fun y => 2 * (1 - y / L) * Real.cos (2 * π * x * (1 - y / L)))
      (by fun_prop)).def'.aestronglyMeasurable)
    hbound (hD.norm.const_mul 2)
    (Filter.Eventually.of_forall fun t _ x' _ => (hasDerivAt_psiDirac L t x').mul_const (D t))
  exact key.2

/-- **Proposition 4.1 for a density.** For an integrable real density `D` on `[0, L]`, the matrix
`q_{mn} = ∫₀^L D(y) ((U_m* ∗ U_n)(y) + (U_m* ∗ U_n)(−y)) dy` satisfies `SpecialQ` with
`b n = ψ(n) = (1/π) ∫₀^L sin(2πn(1 − y/L)) D(y) dy` and `a n = ψ'(n)`. This discharges the `SpecialQ`
hypothesis of `theorem_6_1` for such kernels, the pole part of the Weil kernel among them. -/
theorem specialQ_density {L : ℝ} (hL : 0 < L) {D : ℝ → ℝ} (hD : IntervalIntegrable D volume 0 L) :
    RH.ConnesVS.SpecialQ (qDensity L D) (fun n => deriv (psiDensity L D) n)
      (fun n => psiDensity L D n) := by
  have hderiv : ∀ x : ℝ, deriv (psiDensity L D) x =
      ∫ y in (0:ℝ)..L, 2 * (1 - y / L) * Real.cos (2 * π * x * (1 - y / L)) * D y :=
    fun x => (hasDerivAt_psiDensity hL hD x).deriv
  have hIcc : Set.uIcc 0 L = Set.Icc 0 L := Set.uIcc_of_le hL.le
  refine ⟨fun n => ?_, fun m n hmn => ?_, fun n => ?_, fun n => ?_⟩
  · rw [qDensity, hderiv]
    refine intervalIntegral.integral_congr fun y hy => ?_
    rw [hIcc] at hy
    rw [qPt_diag_psi hL hy.1 hy.2, Complex.ofReal_re, (hasDerivAt_psiDirac L y n).deriv]
    ring
  · rw [qDensity, psiDensity_eq, psiDensity_eq,
      ← intervalIntegral.integral_sub (intervalIntegrable_psiDirac_mul hD _)
        (intervalIntegrable_psiDirac_mul hD _), ← intervalIntegral.integral_div]
    refine intervalIntegral.integral_congr fun y hy => ?_
    rw [hIcc] at hy
    rw [qPt_off_psi hL hy.1 hy.2 hmn, Complex.ofReal_re]
    ring
  · rw [hderiv, hderiv]
    refine intervalIntegral.integral_congr fun y _ => ?_
    rw [Int.cast_neg, show 2 * π * (-(n : ℝ)) * (1 - y / L) = -(2 * π * n * (1 - y / L)) by ring,
      Real.cos_neg]
  · rw [psiDensity_eq, psiDensity_eq, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun y _ => ?_
    rw [Int.cast_neg, psiDirac_neg]
    ring

/-- **Proposition 4.1 for a continuous density.** The case of `specialQ_density` with `D` continuous on `[0, L]`. -/
theorem specialQ_continuousOn {L : ℝ} (hL : 0 < L) {D : ℝ → ℝ} (hD : ContinuousOn D (Set.Icc 0 L)) :
    RH.ConnesVS.SpecialQ (qDensity L D) (fun n => deriv (psiDensity L D) n)
      (fun n => psiDensity L D n) :=
  specialQ_density hL (hD.intervalIntegrable_of_Icc hL.le)

/-! ## The pole and prime parts of the Weil kernel at level `x`, with `L = log x` -/

/-- **The pole density.** `D(y) = 2 cosh(y/2)` on `[0, L]` gives a matrix satisfying `SpecialQ`.
On the path: the `SpecialQ` hypothesis of `theorem_6_1` for this density, the kernel shape of the Weil form's pole
term `2 M₀(g)²` on even windows (that identification is not part of the statement). -/
theorem specialQ_pole {L : ℝ} (hL : 0 < L) :
    RH.ConnesVS.SpecialQ (qDensity L fun y => 2 * Real.cosh (y / 2))
      (fun n => deriv (psiDensity L fun y => 2 * Real.cosh (y / 2)) n)
      (fun n => psiDensity L (fun y => 2 * Real.cosh (y / 2)) n) :=
  specialQ_density hL ((by fun_prop : Continuous fun y : ℝ => 2 * Real.cosh (y / 2)).intervalIntegrable 0 L)

open scoped ArithmeticFunction in
/-- **The prime comb.** For `x > 1` and `L = log x`, the Dirac combination
`D = −Σ_{1 ≤ k ≤ ⌊x⌋} Λ(k) k^{−1/2} δ_{log k}` has its points in `[0, L]`, so its matrix satisfies `SpecialQ`.
On the path: the `SpecialQ` hypothesis of `theorem_6_1` for this combination, the kernel shape of the Weil form's
prime term `−2 Σ_{n ≤ x} Λ(n) n^{−1/2} A_g(log n)` at level `x` (that identification is not part of the statement). -/
theorem specialQ_primeComb {x : ℝ} (hx : 1 < x) :
    RH.ConnesVS.SpecialQ
      (qDirac (Real.log x) (Finset.Icc 1 ⌊x⌋₊) (fun k => -(Λ k / Real.sqrt k)) (fun k => Real.log k))
      (fun n => deriv (psiDiracComb (Real.log x) (Finset.Icc 1 ⌊x⌋₊) (fun k => -(Λ k / Real.sqrt k))
        (fun k => Real.log k)) n)
      (fun n => psiDiracComb (Real.log x) (Finset.Icc 1 ⌊x⌋₊) (fun k => -(Λ k / Real.sqrt k))
        (fun k => Real.log k) n) := by
  refine specialQ_dirac (Real.log_pos hx) _ _ _ fun k hk => ?_
  rw [Finset.mem_Icc] at hk
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk.1
  have hkx : (k : ℝ) ≤ x := (Nat.le_floor_iff (by linarith)).mp hk.2
  exact ⟨Real.log_nonneg hk1, Real.log_le_log (by linarith) hkx⟩

open scoped ArithmeticFunction in
/-- **Pole plus primes.** For `x > 1` and `L = log x`, the sum of the pole density `2 cosh(y/2)` and the prime
comb `−Σ_{1 ≤ k ≤ ⌊x⌋} Λ(k) k^{−1/2} δ_{log k}` gives a matrix satisfying `SpecialQ`.
On the path: the `SpecialQ` hypothesis of `theorem_6_1` for the kernel shape of the Weil form at level `x` without its
archimedean part (that identification is not part of the statement). -/
theorem specialQ_pole_primeComb {x : ℝ} (hx : 1 < x) :
    RH.ConnesVS.SpecialQ
      (fun m n => qDensity (Real.log x) (fun y => 2 * Real.cosh (y / 2)) m n +
        qDirac (Real.log x) (Finset.Icc 1 ⌊x⌋₊) (fun k => -(Λ k / Real.sqrt k)) (fun k => Real.log k) m n)
      (fun n => deriv (psiDensity (Real.log x) fun y => 2 * Real.cosh (y / 2)) n +
        deriv (psiDiracComb (Real.log x) (Finset.Icc 1 ⌊x⌋₊) (fun k => -(Λ k / Real.sqrt k))
          (fun k => Real.log k)) n)
      (fun n => psiDensity (Real.log x) (fun y => 2 * Real.cosh (y / 2)) n +
        psiDiracComb (Real.log x) (Finset.Icc 1 ⌊x⌋₊) (fun k => -(Λ k / Real.sqrt k))
          (fun k => Real.log k) n) :=
  specialQ_add (specialQ_pole (Real.log_pos hx)) (specialQ_primeComb hx)

end RH.ConnesVSQuad
