import Mathlib
import Definitions.Def_RH_DoorsMisc_ConnesVSFull
import Definitions.Def_RH_Thesis_WeilForm
import Definitions.Def_RH_Thesis_LevyEnergy
import Theorems.Thm_RH_ConnesVS_theorem_6_1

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
`−Σ_{1 ≤ k ≤ ⌊x⌋} Λ(k) k^{−1/2} δ_{log k}` and their sum. The archimedean part of the Weil kernel is neither a Dirac
combination nor an integrable density: it is the finite-part distribution `c_L δ₀ + ½ FP_w`,
`FP_w(φ) = ∫₀ᴸ w(y)(φ(0) − φ(y)) dy` with the Lévy weight `w(u) = 2e^{−u/2}/(1 − e^{−2u}) ~ 1/u` (`archPair`); the last
section proves `SpecialQ` for any finite part with `y·w(y)` integrable (`specialQ_FP`), for the archimedean pairing
(`specialQ_arch`), and for the whole Weil kernel at level `x` (`specialQ_weilKernel`).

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

/-! ## The archimedean part: a finite-part distribution -/

/-- `SpecialQ` is stable under multiplying the kernel by a real constant. -/
theorem specialQ_smul (c : ℝ) {q : ℤ → ℤ → ℝ} {a b : ℤ → ℝ} (h : RH.ConnesVS.SpecialQ q a b) :
    RH.ConnesVS.SpecialQ (fun m n => c * q m n) (fun n => c * a n) (fun n => c * b n) := by
  refine ⟨fun n => by rw [h.diag], fun m n hmn => ?_, fun n => by rw [h.a_even],
    fun n => by rw [h.b_odd]; ring⟩
  rw [h.off m n hmn]
  ring

/-- `SpecialQ` transported along pointwise equalities of `q`, `a` and `b`. -/
theorem specialQ_congr {q q' : ℤ → ℤ → ℝ} {a a' b b' : ℤ → ℝ} (h : RH.ConnesVS.SpecialQ q a b)
    (hq : ∀ m n, q m n = q' m n) (ha : ∀ n, a n = a' n) (hb : ∀ n, b n = b' n) :
    RH.ConnesVS.SpecialQ q' a' b' := by
  obtain rfl : q = q' := funext fun m => funext fun n => hq m n
  obtain rfl : a = a' := funext ha
  obtain rfl : b = b' := funext hb
  exact h

/-- **Proposition 4.1 for one Dirac mass.** For `y ∈ [0, L]` the matrix `q_{mn} = (U_m* ∗ U_n)(y) + (U_m* ∗ U_n)(−y)`
of `D = δ_y` satisfies `SpecialQ` with `a n = ψ_y'(n)` and `b n = ψ_y(n)`. At `y = 0` this is the `δ₀` part of the
archimedean kernel. -/
theorem specialQ_delta {L y : ℝ} (hL : 0 < L) (hy0 : 0 ≤ y) (hyL : y ≤ L) :
    RH.ConnesVS.SpecialQ (fun m n => (qPt L y m n).re) (fun n => deriv (psiDirac L y) n)
      (fun n => psiDirac L y n) := by
  refine ⟨fun n => ?_, fun m n hmn => ?_, fun n => ?_, fun n => ?_⟩
  · rw [qPt_diag_psi hL hy0 hyL, Complex.ofReal_re]
  · rw [qPt_off_psi hL hy0 hyL hmn, Complex.ofReal_re]
  · rw [Int.cast_neg, deriv_psiDirac_neg]
  · rw [Int.cast_neg, psiDirac_neg]

/-- The matrix of the finite-part distribution `FP_w(φ) = ∫₀ᴸ w(y)(φ(0) − φ(y)) dy` in the basis `U_n`:
`q_{mn} = ∫₀ᴸ w(y) (k_{mn}(0) − k_{mn}(y)) dy` with `k_{mn}(y) = (U_m* ∗ U_n)(y) + (U_m* ∗ U_n)(−y)`. -/
noncomputable def qFP (L : ℝ) (w : ℝ → ℝ) (m n : ℤ) : ℝ :=
  ∫ y in (0:ℝ)..L, w y * ((qPt L 0 m n).re - (qPt L y m n).re)

/-- `ψ(x) = FP_w(y ↦ ψ_y(x)) = ∫₀ᴸ w(y)(ψ_0(x) − ψ_y(x)) dy`, the function `ψ` of Proposition 4.1 for `FP_w`. -/
noncomputable def psiFP (L : ℝ) (w : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ y in (0:ℝ)..L, w y * (psiDirac L 0 x - psiDirac L y x)

lemma aestronglyMeasurable_of_mul {L : ℝ} (hL : 0 < L) {w : ℝ → ℝ}
    (hw : IntervalIntegrable (fun y => y * w y) volume 0 L) :
    AEStronglyMeasurable w (volume.restrict (Set.Ioc 0 L)) := by
  have h1 := hw.def'.aestronglyMeasurable
  rw [Set.uIoc_of_le hL.le] at h1
  have h2 : AEStronglyMeasurable (fun y : ℝ => y⁻¹ * (y * w y)) (volume.restrict (Set.Ioc 0 L)) :=
    measurable_inv.aestronglyMeasurable.mul h1
  refine h2.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
  rw [← mul_assoc, inv_mul_cancel₀ hy.1.ne', one_mul]

lemma abs_psiDirac_sub_le {L y : ℝ} (hL : 0 < L) (hy0 : 0 ≤ y) (x : ℝ) :
    |psiDirac L 0 x - psiDirac L y x| ≤ 2 * |x| / L * y := by
  unfold psiDirac
  rw [← mul_sub, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 1 / π)]
  calc 1 / π * |Real.sin (2 * π * x * (1 - 0 / L)) - Real.sin (2 * π * x * (1 - y / L))|
      ≤ 1 / π * |2 * π * x * (1 - 0 / L) - 2 * π * x * (1 - y / L)| :=
        mul_le_mul_of_nonneg_left (Real.abs_sin_sub_sin_le _ _) (by positivity)
    _ = 2 * |x| / L * y := by
        rw [show 2 * π * x * (1 - 0 / L) - 2 * π * x * (1 - y / L) = (2 * π * y / L) * x by
          field_simp; ring, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * π * y / L)]
        field_simp

lemma abs_derivPsi_sub_le {L y : ℝ} (hL : 0 < L) (hy0 : 0 ≤ y) (x : ℝ) :
    |2 * Real.cos (2 * π * x) - 2 * (1 - y / L) * Real.cos (2 * π * x * (1 - y / L))|
      ≤ 2 * (2 * π * |x| + 1) / L * y := by
  have h1 := Real.abs_cos_sub_cos_le (2 * π * x) (2 * π * x * (1 - y / L))
  have h2 := Real.abs_cos_le_one (2 * π * x * (1 - y / L))
  have hd : 2 * π * x - 2 * π * x * (1 - y / L) = (2 * π * y / L) * x := by field_simp; ring
  rw [hd, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * π * y / L)] at h1
  have hyL : 0 ≤ y / L := by positivity
  rw [show 2 * Real.cos (2 * π * x) - 2 * (1 - y / L) * Real.cos (2 * π * x * (1 - y / L)) =
      2 * (Real.cos (2 * π * x) - Real.cos (2 * π * x * (1 - y / L))) +
        2 * (y / L) * Real.cos (2 * π * x * (1 - y / L)) by ring]
  calc |2 * (Real.cos (2 * π * x) - Real.cos (2 * π * x * (1 - y / L))) +
        2 * (y / L) * Real.cos (2 * π * x * (1 - y / L))|
      ≤ |2 * (Real.cos (2 * π * x) - Real.cos (2 * π * x * (1 - y / L)))| +
        |2 * (y / L) * Real.cos (2 * π * x * (1 - y / L))| := abs_add_le _ _
    _ = 2 * |Real.cos (2 * π * x) - Real.cos (2 * π * x * (1 - y / L))| +
        2 * (y / L) * |Real.cos (2 * π * x * (1 - y / L))| := by
        rw [abs_mul, abs_mul, abs_mul, abs_two, abs_of_nonneg hyL]
    _ ≤ 2 * (2 * π * y / L * |x|) + 2 * (y / L) * 1 := by gcongr
    _ = 2 * (2 * π * |x| + 1) / L * y := by ring

lemma intervalIntegrable_FP {L : ℝ} (hL : 0 < L) {w : ℝ → ℝ}
    (hw : IntervalIntegrable (fun y => y * w y) volume 0 L) (x : ℝ) :
    IntervalIntegrable (fun y => w y * (psiDirac L 0 x - psiDirac L y x)) volume 0 L := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hL.le]
  have hwi := hw.def'
  rw [Set.uIoc_of_le hL.le] at hwi
  refine Integrable.mono' (hwi.norm.const_mul (2 * |x| / L))
    ((aestronglyMeasurable_of_mul hL hw).mul
      (by unfold psiDirac; fun_prop : Continuous fun y => psiDirac L 0 x - psiDirac L y x).aestronglyMeasurable)
    ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hy.1]
  calc |w y| * |psiDirac L 0 x - psiDirac L y x| ≤ |w y| * (2 * |x| / L * y) := by
        gcongr; exact abs_psiDirac_sub_le hL hy.1.le x
    _ = 2 * |x| / L * (y * |w y|) := by ring

/-- Differentiation under the integral sign for the finite part:
`ψ'(x) = ∫₀ᴸ w(y)(2 cos(2πx) − 2(1 − y/L) cos(2πx(1 − y/L))) dy` when `y ↦ y w(y)` is integrable on `[0, L]`.
This identifies the diagonal `a n = ψ'(n)` of `SpecialQ` for `FP_w` with the integral of `(9)`. -/
theorem hasDerivAt_psiFP {L : ℝ} (hL : 0 < L) {w : ℝ → ℝ}
    (hw : IntervalIntegrable (fun y => y * w y) volume 0 L) (x₀ : ℝ) :
    HasDerivAt (psiFP L w)
      (∫ y in (0:ℝ)..L, w y * (2 * Real.cos (2 * π * x₀) -
        2 * (1 - y / L) * Real.cos (2 * π * x₀ * (1 - y / L)))) x₀ := by
  have hwm := aestronglyMeasurable_of_mul hL hw
  rw [← Set.uIoc_of_le hL.le] at hwm
  set C : ℝ := 2 * (2 * π * (|x₀| + 1) + 1) / L with hC
  have hbound : ∀ᵐ t ∂(volume : Measure ℝ), t ∈ Set.uIoc 0 L → ∀ x ∈ Metric.ball x₀ 1,
      ‖w t * (2 * Real.cos (2 * π * x) - 2 * (1 - t / L) * Real.cos (2 * π * x * (1 - t / L)))‖
        ≤ C * ‖t * w t‖ := by
    refine Filter.Eventually.of_forall fun t ht x hx => ?_
    rw [Set.uIoc_of_le hL.le] at ht
    have hxx : |x| ≤ |x₀| + 1 := by
      have := abs_sub_abs_le_abs_sub x x₀
      rw [Metric.mem_ball, Real.dist_eq] at hx
      linarith
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos ht.1]
    calc |w t| * |2 * Real.cos (2 * π * x) - 2 * (1 - t / L) * Real.cos (2 * π * x * (1 - t / L))|
        ≤ |w t| * (2 * (2 * π * |x| + 1) / L * t) := by
          gcongr; exact abs_derivPsi_sub_le hL ht.1.le x
      _ ≤ |w t| * (2 * (2 * π * (|x₀| + 1) + 1) / L * t) := by
          have := ht.1.le
          gcongr
      _ = C * (t * |w t|) := by rw [hC]; ring
  have key := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜 := ℝ)
    (μ := volume) (a := 0) (b := L) (F := fun x y => w y * (psiDirac L 0 x - psiDirac L y x))
    (F' := fun x y => w y * (2 * Real.cos (2 * π * x) -
      2 * (1 - y / L) * Real.cos (2 * π * x * (1 - y / L))))
    (x₀ := x₀) (s := Metric.ball x₀ 1) (bound := fun t => C * ‖t * w t‖)
    (Metric.ball_mem_nhds x₀ one_pos)
    (Filter.Eventually.of_forall fun x => (intervalIntegrable_FP hL hw x).def'.aestronglyMeasurable)
    (intervalIntegrable_FP hL hw x₀)
    (hwm.mul (by fun_prop : Continuous fun y : ℝ => 2 * Real.cos (2 * π * x₀) -
      2 * (1 - y / L) * Real.cos (2 * π * x₀ * (1 - y / L))).aestronglyMeasurable)
    hbound (hw.norm.const_mul C)
    (Filter.Eventually.of_forall fun t _ x _ =>
      (((hasDerivAt_psiDirac L 0 x).sub (hasDerivAt_psiDirac L t x)).const_mul (w t)).congr_deriv
        (by simp))
  exact key.2

/-- **Proposition 4.1 for a finite part.** If `y ↦ y w(y)` is integrable on `[0, L]`, the matrix of
`FP_w(φ) = ∫₀ᴸ w(y)(φ(0) − φ(y)) dy` satisfies `SpecialQ` with `b n = ψ(n)` and `a n = ψ'(n)` for
`ψ(x) = FP_w(y ↦ ψ_y(x))`. This covers weights `w` that are not integrable at `0`, as the Lévy weight of the
archimedean kernel. -/
theorem specialQ_FP {L : ℝ} (hL : 0 < L) {w : ℝ → ℝ}
    (hw : IntervalIntegrable (fun y => y * w y) volume 0 L) :
    RH.ConnesVS.SpecialQ (qFP L w) (fun n => deriv (psiFP L w) n) (fun n => psiFP L w n) := by
  have hderiv : ∀ x : ℝ, deriv (psiFP L w) x = ∫ y in (0:ℝ)..L, w y * (2 * Real.cos (2 * π * x) -
      2 * (1 - y / L) * Real.cos (2 * π * x * (1 - y / L))) :=
    fun x => (hasDerivAt_psiFP hL hw x).deriv
  have hIcc : Set.uIcc 0 L = Set.Icc 0 L := Set.uIcc_of_le hL.le
  refine ⟨fun n => ?_, fun m n hmn => ?_, fun n => ?_, fun n => ?_⟩
  · rw [qFP, hderiv]
    refine intervalIntegral.integral_congr fun y hy => ?_
    rw [hIcc] at hy
    rw [qPt_diag_psi hL le_rfl hL.le, qPt_diag_psi hL hy.1 hy.2, Complex.ofReal_re, Complex.ofReal_re,
      (hasDerivAt_psiDirac L 0 n).deriv, (hasDerivAt_psiDirac L y n).deriv]
    simp
  · rw [qFP, psiFP, psiFP,
      ← intervalIntegral.integral_sub (intervalIntegrable_FP hL hw _) (intervalIntegrable_FP hL hw _),
      ← intervalIntegral.integral_div]
    refine intervalIntegral.integral_congr fun y hy => ?_
    rw [hIcc] at hy
    rw [qPt_off_psi hL le_rfl hL.le hmn, qPt_off_psi hL hy.1 hy.2 hmn, Complex.ofReal_re,
      Complex.ofReal_re]
    ring
  · rw [hderiv, hderiv]
    refine intervalIntegral.integral_congr fun y _ => ?_
    simp only [Int.cast_neg, mul_neg, neg_mul, Real.cos_neg]
  · rw [psiFP, psiFP, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun y _ => ?_
    simp only [Int.cast_neg, psiDirac_neg]
    ring

/-- The Lévy weight `w(u) = 2e^{−u/2}/(1 − e^{−2u})`, equal to `Σ_n 2e^{−(2n+½)u}` for `u > 0`. -/
noncomputable def levyW (u : ℝ) : ℝ := 2 * Real.exp (-u / 2) / (1 - Real.exp (-2 * u))

/-- The archimedean pairing on `[0, L]`: `c_L φ(0) + ½ ∫₀ᴸ w(y)(φ(0) − φ(y)) dy`, `c_L = (k(0) + ∫_L^∞ w)/2`. -/
noncomputable def archPair (L : ℝ) (φ : ℝ → ℝ) : ℝ :=
  (RH.Thesis.archKernel 0 + ∫ u in Set.Ioi L, levyW u) / 2 * φ 0
    + (1 / 2) * ∫ y in (0:ℝ)..L, levyW y * (φ 0 - φ y)

lemma measurable_levyW : Measurable levyW := by
  unfold levyW; fun_prop

lemma levyW_nonneg {u : ℝ} (hu : 0 < u) : 0 ≤ levyW u := by
  unfold levyW
  have : Real.exp (-2 * u) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have : 0 < Real.exp (-u / 2) := Real.exp_pos _
  positivity

lemma abs_mul_levyW_le {y : ℝ} (hy : 0 < y) : |y * levyW y| ≤ 1 + 2 * y := by
  have he2 : Real.exp (-2 * y) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hd : 0 < 1 - Real.exp (-2 * y) := by linarith
  have he1 : Real.exp (-y / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have he1' : 0 < Real.exp (-y / 2) := Real.exp_pos _
  have h3 : (1 + 2 * y) * Real.exp (-2 * y) ≤ 1 := by
    have h := Real.add_one_le_exp (2 * y)
    have hm := mul_le_mul_of_nonneg_right h (Real.exp_pos (-2 * y)).le
    rw [← Real.exp_add, show 2 * y + -2 * y = 0 by ring, Real.exp_zero] at hm
    linarith
  rw [abs_of_nonneg (mul_nonneg hy.le (levyW_nonneg hy)), levyW, mul_div_assoc', div_le_iff₀ hd]
  nlinarith

/-- `y ↦ y w(y)` is integrable on `[0, L]` for the Lévy weight: the hypothesis of `specialQ_FP`. -/
theorem intervalIntegrable_mul_levyW {L : ℝ} (hL : 0 < L) :
    IntervalIntegrable (fun y => y * levyW y) volume 0 L := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hL.le]
  refine Measure.integrableOn_of_bounded (M := 1 + 2 * L) measure_Ioc_lt_top.ne
    (measurable_id.mul measurable_levyW).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
  rw [Real.norm_eq_abs]
  exact (abs_mul_levyW_le hy.1).trans (by linarith [hy.2])

/-- The Lévy weight is integrable on `(L, ∞)` for `L > 0`, so the constant `c_L` of `archPair` is a genuine
integral. -/
theorem integrableOn_levyW_Ioi {L : ℝ} (hL : 0 < L) : IntegrableOn levyW (Set.Ioi L) := by
  have he : Real.exp (-2 * L) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hd : 0 < 1 - Real.exp (-2 * L) := by linarith
  refine Integrable.mono' ((exp_neg_integrableOn_Ioi L (b := 1 / 2) (by norm_num)).const_mul
    (2 / (1 - Real.exp (-2 * L)))) measurable_levyW.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  have hu0 : 0 < u := hL.trans hu
  have hdu : 1 - Real.exp (-2 * L) ≤ 1 - Real.exp (-2 * u) := by
    have hu' : L < u := hu
    have : Real.exp (-2 * u) ≤ Real.exp (-2 * L) := Real.exp_le_exp.mpr (by linarith)
    linarith
  rw [Real.norm_eq_abs, abs_of_nonneg (levyW_nonneg hu0), levyW,
    show -(1 / 2) * u = -u / 2 by ring, div_mul_eq_mul_div, mul_comm (2 : ℝ)]
  exact div_le_div_of_nonneg_left (by positivity) hd hdu

/-- The matrix of the archimedean pairing in the basis `U_n`: `q_{mn} = archPair L k_{mn}` with
`k_{mn}(y) = (U_m* ∗ U_n)(y) + (U_m* ∗ U_n)(−y)`. -/
noncomputable def qArch (L : ℝ) (m n : ℤ) : ℝ := archPair L (fun y => (qPt L y m n).re)

/-- `ψ(x) = archPair L (y ↦ ψ_y(x))`, the function `ψ` of Proposition 4.1 for the archimedean pairing. -/
noncomputable def psiArch (L : ℝ) (x : ℝ) : ℝ := archPair L (fun y => psiDirac L y x)

/-- **Proposition 4.1 for the archimedean pairing.** For `L > 0`, the matrix of
`φ ↦ c_L φ(0) + ½ ∫₀ᴸ w(y)(φ(0) − φ(y)) dy` (Lévy weight `w`) satisfies `SpecialQ` with `b n = ψ(n)` and
`a n = ψ'(n)` for `ψ(x) = archPair L (y ↦ ψ_y(x))`.
On the path: the `SpecialQ` hypothesis of `theorem_6_1` for the kernel of the archimedean term of the Weil form,
read through the Lévy form of that term (the identification is not part of the statement). -/
theorem specialQ_arch {L : ℝ} (hL : 0 < L) :
    RH.ConnesVS.SpecialQ (qArch L) (fun n => deriv (psiArch L) n) (fun n => psiArch L n) := by
  set c : ℝ := (RH.Thesis.archKernel 0 + ∫ u in Set.Ioi L, levyW u) / 2 with hc
  have hw := intervalIntegrable_mul_levyW hL
  have h := specialQ_add (specialQ_smul c (specialQ_delta hL le_rfl hL.le))
    (specialQ_smul (1 / 2) (specialQ_FP hL hw))
  refine specialQ_congr h (fun m n => rfl) (fun n => ?_) (fun n => rfl)
  have hd : HasDerivAt (psiArch L)
      (c * deriv (psiDirac L 0) n + 1 / 2 * deriv (psiFP L levyW) n) n :=
    ((hasDerivAt_psiDirac L 0 n).differentiableAt.hasDerivAt.const_mul c).add
      ((hasDerivAt_psiFP hL hw n).differentiableAt.hasDerivAt.const_mul (1 / 2))
  rw [hd.deriv]

open scoped ArithmeticFunction in
/-- **The Weil kernel at level `x`.** For `x > 1` and `L = log x`, the sum of the archimedean pairing, the pole
density `2 cosh(y/2)` and the prime comb `−Σ_{1 ≤ k ≤ ⌊x⌋} Λ(k) k^{−1/2} δ_{log k}` gives a matrix satisfying
`SpecialQ`. On the path: the `SpecialQ` hypothesis of `theorem_6_1` for the kernel shape of the whole Weil form at
level `x` (that identification is not part of the statement). -/
theorem specialQ_weilKernel {x : ℝ} (hx : 1 < x) :
    RH.ConnesVS.SpecialQ
      (fun m n => qArch (Real.log x) m n +
        (qDensity (Real.log x) (fun y => 2 * Real.cosh (y / 2)) m n +
          qDirac (Real.log x) (Finset.Icc 1 ⌊x⌋₊) (fun k => -(Λ k / Real.sqrt k)) (fun k => Real.log k) m n))
      (fun n => deriv (psiArch (Real.log x)) n +
        (deriv (psiDensity (Real.log x) fun y => 2 * Real.cosh (y / 2)) n +
          deriv (psiDiracComb (Real.log x) (Finset.Icc 1 ⌊x⌋₊) (fun k => -(Λ k / Real.sqrt k))
            (fun k => Real.log k)) n))
      (fun n => psiArch (Real.log x) n +
        (psiDensity (Real.log x) (fun y => 2 * Real.cosh (y / 2)) n +
          psiDiracComb (Real.log x) (Finset.Icc 1 ⌊x⌋₊) (fun k => -(Λ k / Real.sqrt k))
            (fun k => Real.log k) n)) :=
  specialQ_add (specialQ_arch (Real.log_pos hx)) (specialQ_pole_primeComb hx)

/-! ## H1: the Weil matrix is bounded below

For real `v` on `{-N, …, N}`, `f = Σ_k v_k U_k` and `Φ(y) = Σ_{m,n} v_m v_n k_{mn}(y)`, where
`k_{mn}(y) = (U_m* ∗ U_n)(y) + (U_m* ∗ U_n)(−y)`: `Φ(y) = Re((f* ∗ f)(y) + (f* ∗ f)(−y))`, `Φ(0) = 2 v·v` and
`|Φ(y)| ≤ Φ(0)` for `y ≥ 0`. The quadratic form of the Weil matrix on `v` is the Weil pairing of `Φ`, which gives the
explicit lower bound `lamWeil x`, then H1 of `theorem_6_1` at `λ* = inf` of the Rayleigh quotients. The hypothesis `hU`
of `theorem_6_1` is kept here: its derivation from `ξ ≠ 0` is in `Gaps.lean`, which this file does not import. -/

open Matrix
open scoped ArithmeticFunction

/-- The quadratic form `Σ_{i,j} v_i v_j q_{ij}` of a kernel `q` on a vector `v` on `{-N, …, N}`. -/
noncomputable def qForm {N : ℕ} (q : ℤ → ℤ → ℝ) (v : RH.ConnesVS.Idx N → ℝ) : ℝ :=
  ∑ i, ∑ j, v i * v j * q i.1 j.1

lemma dotProduct_trunc {N : ℕ} (q : ℤ → ℤ → ℝ) (v : RH.ConnesVS.Idx N → ℝ) :
    v ⬝ᵥ RH.ConnesVS.trunc q N *ᵥ v = qForm q v := by
  simp only [dotProduct, mulVec, RH.ConnesVS.trunc, qForm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

lemma qForm_add {N : ℕ} (q q' : ℤ → ℤ → ℝ) (v : RH.ConnesVS.Idx N → ℝ) :
    qForm (fun m n => q m n + q' m n) v = qForm q v + qForm q' v := by
  simp only [qForm, mul_add, Finset.sum_add_distrib]

/-- `Φ(y) = Σ_{m,n} v_m v_n k_{mn}(y)`: the point kernel paired with `v ⊗ v`. -/
noncomputable def phiV (L : ℝ) {N : ℕ} (v : RH.ConnesVS.Idx N → ℝ) (y : ℝ) : ℝ :=
  ∑ i, ∑ j, v i * v j * (qPt L y i.1 j.1).re

/-- `f = Σ_k v_k U_k`. -/
noncomputable def fV (L : ℝ) {N : ℕ} (v : RH.ConnesVS.Idx N → ℝ) (x : ℝ) : ℂ :=
  ∑ i, (v i : ℂ) * Ub L i.1 x

/-- `Φ(0) = 2 v·v`, from `qPt_zero`. -/
theorem phiV_zero {L : ℝ} (hL : 0 < L) {N : ℕ} (v : RH.ConnesVS.Idx N → ℝ) :
    phiV L v 0 = 2 * (v ⬝ᵥ v) := by
  rw [dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i]
  · rw [qPt_zero hL, if_pos rfl]; simp; ring
  · intro j _ hji
    rw [qPt_zero hL, if_neg (fun h => hji (Subtype.ext h).symm)]
    simp
  · simp

lemma integrable_Ub_pos {L y : ℝ} (hL : 0 < L) (hy0 : 0 ≤ y) (m n : ℤ) :
    Integrable (fun x => star (Ub L m (x - y)) * Ub L n x) := by
  rw [show (fun x => star (Ub L m (x - y)) * Ub L n x) = Set.indicator (Set.Icc y L)
      (fun x => ((1 / L : ℝ) : ℂ) *
        Complex.exp (2 * π * Complex.I * m * (y - x) / L + 2 * π * Complex.I * n * x / L)) from
    funext (integrand_pos hL hy0 m n)]
  exact (Continuous.integrableOn_Icc (by fun_prop)).integrable_indicator measurableSet_Icc

lemma integrable_Ub_neg {L y : ℝ} (hL : 0 < L) (hy0 : 0 ≤ y) (m n : ℤ) :
    Integrable (fun x => star (Ub L m (x - -y)) * Ub L n x) := by
  rw [show (fun x => star (Ub L m (x - -y)) * Ub L n x) = Set.indicator (Set.Icc 0 (L - y))
      (fun x => ((1 / L : ℝ) : ℂ) *
        Complex.exp (2 * π * Complex.I * m * (-y - x) / L + 2 * π * Complex.I * n * x / L)) from
    funext (integrand_neg hL hy0 m n)]
  exact (Continuous.integrableOn_Icc (by fun_prop)).integrable_indicator measurableSet_Icc

lemma star_fV_mul (L : ℝ) {N : ℕ} (v : RH.ConnesVS.Idx N → ℝ) (x y : ℝ) :
    star (fV L v (x - y)) * fV L v x =
      ∑ i, ∑ j, ((v i * v j : ℝ) : ℂ) * (star (Ub L i.1 (x - y)) * Ub L j.1 x) := by
  rw [fV, fV, star_sum, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [star_mul', Complex.star_def, Complex.conj_ofReal]
  push_cast
  ring

lemma convStar_fV (L : ℝ) {N : ℕ} (v : RH.ConnesVS.Idx N → ℝ) (y : ℝ)
    (hint : ∀ m n : ℤ, Integrable (fun x => star (Ub L m (x - y)) * Ub L n x)) :
    convStar (fV L v) (fV L v) y =
      ∑ i, ∑ j, ((v i * v j : ℝ) : ℂ) * convStar (Ub L i.1) (Ub L j.1) y := by
  unfold convStar
  simp_rw [star_fV_mul L v _ y]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (hint i.1 j.1).const_mul _]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => (hint i.1 j.1).const_mul _]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_const_mul]

/-- `Φ(y) = Re((f* ∗ f)(y) + (f* ∗ f)(−y))` for `y ≥ 0`, with `f = Σ_k v_k U_k`. -/
theorem phiV_eq {L y : ℝ} (hL : 0 < L) (hy0 : 0 ≤ y) {N : ℕ} (v : RH.ConnesVS.Idx N → ℝ) :
    phiV L v y = (convStar (fV L v) (fV L v) y + convStar (fV L v) (fV L v) (-y)).re := by
  rw [convStar_fV L v y (integrable_Ub_pos hL hy0), convStar_fV L v (-y) (integrable_Ub_neg hL hy0),
    ← Finset.sum_add_distrib, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← mul_add, Complex.re_ofReal_mul]
  rfl

lemma norm_convStar_le (f : ℝ → ℂ) (hf : Integrable fun x => ‖f x‖ ^ 2) (y : ℝ) :
    ‖convStar f f y‖ ≤ ∫ x, ‖f x‖ ^ 2 := by
  unfold convStar
  calc ‖∫ x, star (f (x - y)) * f x‖ ≤ ∫ x, ‖star (f (x - y)) * f x‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ x, (‖f (x - y)‖ ^ 2 + ‖f x‖ ^ 2) / 2 := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
          (((hf.comp_sub_right y).add hf).div_const 2) (Filter.Eventually.of_forall fun x => ?_)
        dsimp only
        rw [norm_mul, norm_star]
        nlinarith [sq_nonneg (‖f (x - y)‖ - ‖f x‖)]
    _ = ∫ x, ‖f x‖ ^ 2 := by
        rw [integral_div, integral_add (hf.comp_sub_right y) hf,
          integral_sub_right_eq_self (fun x => ‖f x‖ ^ 2) y]
        ring

lemma convStar_self_zero (f : ℝ → ℂ) : convStar f f 0 = ((∫ x, ‖f x‖ ^ 2 : ℝ) : ℂ) := by
  unfold convStar
  simp_rw [sub_zero, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow]
  exact integral_ofReal

lemma integrable_normSq_fV {L : ℝ} (hL : 0 < L) {N : ℕ} (v : RH.ConnesVS.Idx N → ℝ) :
    Integrable fun x => ‖fV L v x‖ ^ 2 := by
  have h : Integrable fun x => star (fV L v (x - 0)) * fV L v x := by
    simp_rw [star_fV_mul L v _ 0]
    exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      (integrable_Ub_pos hL le_rfl i.1 j.1).const_mul _
  refine h.norm.congr (Filter.Eventually.of_forall fun x => ?_)
  simp only [sub_zero, norm_mul, norm_star, sq]

/-- `|Φ(y)| ≤ Φ(0)` for `y ≥ 0`: `|(f* ∗ f)(±y)| ≤ ∫ |f|² = (f* ∗ f)(0)` by `|ab| ≤ (|a|² + |b|²)/2` and translation
invariance. This is the positivity that bounds each part of the Weil pairing of `Φ` by a multiple of `v·v`. -/
theorem abs_phiV_le {L y : ℝ} (hL : 0 < L) (hy0 : 0 ≤ y) {N : ℕ} (v : RH.ConnesVS.Idx N → ℝ) :
    |phiV L v y| ≤ phiV L v 0 := by
  have hf := integrable_normSq_fV hL v
  have h0 : phiV L v 0 = 2 * ∫ x, ‖fV L v x‖ ^ 2 := by
    rw [phiV_eq hL le_rfl, neg_zero, convStar_self_zero, ← Complex.ofReal_add, Complex.ofReal_re]
    ring
  rw [phiV_eq hL hy0, h0]
  calc |(convStar (fV L v) (fV L v) y + convStar (fV L v) (fV L v) (-y)).re|
      ≤ ‖convStar (fV L v) (fV L v) y + convStar (fV L v) (fV L v) (-y)‖ := Complex.abs_re_le_norm _
    _ ≤ ‖convStar (fV L v) (fV L v) y‖ + ‖convStar (fV L v) (fV L v) (-y)‖ := norm_add_le _ _
    _ ≤ (∫ x, ‖fV L v x‖ ^ 2) + ∫ x, ‖fV L v x‖ ^ 2 :=
        add_le_add (norm_convStar_le _ hf y) (norm_convStar_le _ hf (-y))
    _ = 2 * ∫ x, ‖fV L v x‖ ^ 2 := by ring

/-- The point kernel on `[0, L]` in closed form, continuous in `y`. -/
noncomputable def kC (L y : ℝ) (m n : ℤ) : ℝ :=
  if m = n then 2 * (1 - y / L) * Real.cos (2 * π * n * (1 - y / L))
  else (psiDirac L y m - psiDirac L y n) / ((m : ℝ) - n)

lemma qPt_re_kC {L y : ℝ} (hL : 0 < L) (hy0 : 0 ≤ y) (hyL : y ≤ L) (m n : ℤ) :
    (qPt L y m n).re = kC L y m n := by
  by_cases h : m = n
  · subst h
    rw [kC, if_pos rfl, qPt_diag_psi hL hy0 hyL, Complex.ofReal_re, (hasDerivAt_psiDirac L y m).deriv]
  · rw [kC, if_neg h, qPt_off_psi hL hy0 hyL h, Complex.ofReal_re]

lemma continuous_kC (L : ℝ) (m n : ℤ) : Continuous fun y => kC L y m n := by
  by_cases h : m = n
  · simp only [kC, if_pos h]; fun_prop
  · simp only [kC, if_neg h, psiDirac]; fun_prop

lemma intervalIntegrable_fun_sum {a b : ℝ} {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    (h : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun y => ∑ i ∈ s, f i y) volume a b := by
  have := IntervalIntegrable.sum s h
  rwa [Finset.sum_fn] at this

lemma integral_sum_sum {a b : ℝ} {N : ℕ} (v : RH.ConnesVS.Idx N → ℝ)
    (g : RH.ConnesVS.Idx N → RH.ConnesVS.Idx N → ℝ → ℝ)
    (hg : ∀ i j, IntervalIntegrable (g i j) volume a b) :
    ∫ y in a..b, ∑ i, ∑ j, v i * v j * g i j y = ∑ i, ∑ j, v i * v j * ∫ y in a..b, g i j y := by
  rw [intervalIntegral.integral_finsetSum fun i _ => intervalIntegrable_fun_sum _ fun j _ =>
    (hg i j).const_mul _]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [intervalIntegral.integral_finsetSum fun j _ => (hg i j).const_mul _]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [intervalIntegral.integral_const_mul]

lemma intervalIntegrable_density_qPt {L : ℝ} (hL : 0 < L) {D : ℝ → ℝ}
    (hD : IntervalIntegrable D volume 0 L) (m n : ℤ) :
    IntervalIntegrable (fun y => D y * (qPt L y m n).re) volume 0 L := by
  refine (hD.mul_continuousOn (continuous_kC L m n).continuousOn).congr fun y hy => ?_
  rw [Set.uIoc_of_le hL.le] at hy
  rw [qPt_re_kC hL hy.1.le hy.2]

lemma intervalIntegrable_FPd {L : ℝ} (hL : 0 < L) {w : ℝ → ℝ}
    (hw : IntervalIntegrable (fun y => y * w y) volume 0 L) (x : ℝ) :
    IntervalIntegrable (fun y => w y * (2 * Real.cos (2 * π * x) -
      2 * (1 - y / L) * Real.cos (2 * π * x * (1 - y / L)))) volume 0 L := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hL.le]
  have hwi := hw.def'
  rw [Set.uIoc_of_le hL.le] at hwi
  refine Integrable.mono' (hwi.norm.const_mul (2 * (2 * π * |x| + 1) / L))
    ((aestronglyMeasurable_of_mul hL hw).mul
      (by fun_prop : Continuous fun y : ℝ => 2 * Real.cos (2 * π * x) -
        2 * (1 - y / L) * Real.cos (2 * π * x * (1 - y / L))).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hy.1]
  calc |w y| * |2 * Real.cos (2 * π * x) - 2 * (1 - y / L) * Real.cos (2 * π * x * (1 - y / L))|
      ≤ |w y| * (2 * (2 * π * |x| + 1) / L * y) := by
        gcongr; exact abs_derivPsi_sub_le hL hy.1.le x
    _ = 2 * (2 * π * |x| + 1) / L * (y * |w y|) := by ring

lemma intervalIntegrable_FP_qPt {L : ℝ} (hL : 0 < L) {w : ℝ → ℝ}
    (hw : IntervalIntegrable (fun y => y * w y) volume 0 L) (m n : ℤ) :
    IntervalIntegrable (fun y => w y * ((qPt L 0 m n).re - (qPt L y m n).re)) volume 0 L := by
  have hG : IntervalIntegrable (fun y => w y * (kC L 0 m n - kC L y m n)) volume 0 L := by
    by_cases h : m = n
    · subst h
      refine (intervalIntegrable_FPd hL hw m).congr fun y _ => ?_
      simp [kC]
    · refine (((intervalIntegrable_FP hL hw m).sub (intervalIntegrable_FP hL hw n)).div_const
        ((m : ℝ) - n)).congr fun y _ => ?_
      simp only [kC, if_neg h]
      ring
  refine hG.congr fun y hy => ?_
  rw [Set.uIoc_of_le hL.le] at hy
  rw [qPt_re_kC hL le_rfl hL.le, qPt_re_kC hL hy.1.le hy.2]

/-- The quadratic form of a Dirac combination: `Σ_{i,j} v_i v_j q_{ij} = Σ_k w_k Φ(y_k)`. -/
theorem qForm_qDirac {ι : Type*} (L : ℝ) (s : Finset ι) (w y : ι → ℝ) {N : ℕ}
    (v : RH.ConnesVS.Idx N → ℝ) :
    qForm (qDirac L s w y) v = ∑ k ∈ s, w k * phiV L v (y k) := by
  simp only [qForm, qDirac, phiV, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  ring

/-- The quadratic form of a density: `Σ_{i,j} v_i v_j q_{ij} = ∫₀ᴸ D(y) Φ(y) dy`. -/
theorem qForm_qDensity {L : ℝ} (hL : 0 < L) {D : ℝ → ℝ} (hD : IntervalIntegrable D volume 0 L) {N : ℕ}
    (v : RH.ConnesVS.Idx N → ℝ) :
    qForm (qDensity L D) v = ∫ y in (0:ℝ)..L, D y * phiV L v y := by
  have h : ∀ y, D y * phiV L v y = ∑ i, ∑ j, v i * v j * (D y * (qPt L y i.1 j.1).re) := by
    intro y
    simp only [phiV, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  simp_rw [h]
  rw [integral_sum_sum v (fun i j y => D y * (qPt L y i.1 j.1).re)
    fun i j => intervalIntegrable_density_qPt hL hD i.1 j.1]
  rfl

/-- The quadratic form of the archimedean pairing: `Σ_{i,j} v_i v_j q_{ij} = archPair L Φ`. -/
theorem qForm_qArch {L : ℝ} (hL : 0 < L) {N : ℕ} (v : RH.ConnesVS.Idx N → ℝ) :
    qForm (qArch L) v = archPair L (phiV L v) := by
  have hw := intervalIntegrable_mul_levyW hL
  have h : ∀ y, levyW y * (phiV L v 0 - phiV L v y) =
      ∑ i, ∑ j, v i * v j * (levyW y * ((qPt L 0 i.1 j.1).re - (qPt L y i.1 j.1).re)) := by
    intro y
    simp only [phiV, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [archPair]
  simp_rw [h]
  rw [integral_sum_sum v (fun i j y => levyW y * ((qPt L 0 i.1 j.1).re - (qPt L y i.1 j.1).re))
    fun i j => intervalIntegrable_FP_qPt hL hw i.1 j.1]
  simp only [qForm, qArch, archPair, phiV, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

lemma levyW_nonneg' {u : ℝ} (hu : 0 ≤ u) : 0 ≤ levyW u := by
  rcases hu.lt_or_eq with hu | rfl
  · exact levyW_nonneg hu
  · simp [levyW]

/-- The archimedean pairing of `Φ` is at least `c_L Φ(0)`: the weight is nonnegative and `Φ(0) − Φ(y) ≥ 0`. -/
theorem archPair_phiV_ge {L : ℝ} (hL : 0 < L) {N : ℕ} (v : RH.ConnesVS.Idx N → ℝ) :
    (RH.Thesis.archKernel 0 + ∫ u in Set.Ioi L, levyW u) / 2 * phiV L v 0 ≤ archPair L (phiV L v) := by
  have : 0 ≤ ∫ y in (0:ℝ)..L, levyW y * (phiV L v 0 - phiV L v y) :=
    intervalIntegral.integral_nonneg hL.le fun y hy =>
      mul_nonneg (levyW_nonneg' hy.1) (sub_nonneg.mpr ((le_abs_self _).trans (abs_phiV_le hL hy.1 v)))
  unfold archPair
  linarith

lemma integral_pole {L : ℝ} : ∫ y in (0:ℝ)..L, 2 * Real.cosh (y / 2) = 4 * Real.sinh (L / 2) := by
  have hd : ∀ y ∈ Set.uIcc 0 L, HasDerivAt (fun y => 4 * Real.sinh (y / 2)) (2 * Real.cosh (y / 2)) y := by
    intro y _
    have := ((Real.hasDerivAt_sinh (y / 2)).comp y ((hasDerivAt_id y).div_const 2)).const_mul 4
    exact this.congr_deriv (by ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous fun y : ℝ => 2 * Real.cosh (y / 2)).intervalIntegrable 0 L)]
  simp

/-- The pole pairing of `Φ` is at least `−4 sinh(L/2) Φ(0)`: `2 cosh(y/2) ≥ 0`, `Φ ≥ −Φ(0)` and
`∫₀ᴸ 2 cosh(y/2) dy = 4 sinh(L/2)`. -/
theorem pole_phiV_ge {L : ℝ} (hL : 0 < L) {N : ℕ} (v : RH.ConnesVS.Idx N → ℝ) :
    -(4 * Real.sinh (L / 2)) * phiV L v 0 ≤ ∫ y in (0:ℝ)..L, 2 * Real.cosh (y / 2) * phiV L v y := by
  have hD : IntervalIntegrable (fun y : ℝ => 2 * Real.cosh (y / 2)) volume 0 L :=
    (by fun_prop : Continuous fun y : ℝ => 2 * Real.cosh (y / 2)).intervalIntegrable 0 L
  have hint : IntervalIntegrable (fun y => 2 * Real.cosh (y / 2) * phiV L v y) volume 0 L := by
    have h : (fun y => 2 * Real.cosh (y / 2) * phiV L v y) =
        fun y => ∑ i, ∑ j, v i * v j * (2 * Real.cosh (y / 2) * (qPt L y i.1 j.1).re) := by
      funext y
      simp only [phiV, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [h]
    exact intervalIntegrable_fun_sum _ fun i _ => intervalIntegrable_fun_sum _ fun j _ =>
      (intervalIntegrable_density_qPt hL hD i.1 j.1).const_mul _
  have hmono := intervalIntegral.integral_mono_on hL.le (hD.mul_const (-phiV L v 0)) hint
    fun y hy => mul_le_mul_of_nonneg_left
      (neg_le_of_abs_le (abs_phiV_le hL hy.1 v)) (by positivity)
  rw [intervalIntegral.integral_mul_const, integral_pole] at hmono
  linarith

/-- The prime pairing of `Φ` is at least `−S_x Φ(0)` with `S_x = Σ_{n ≤ x} Λ(n) n^{−1/2}`: the weights are
`−Λ(k) k^{−1/2} ≤ 0` and `Φ(log k) ≤ Φ(0)`. -/
theorem primes_phiV_ge {x : ℝ} (hx : 1 < x) {N : ℕ} (v : RH.ConnesVS.Idx N → ℝ) :
    -RH.Thesis.LevyEnergy.combMass x * phiV (Real.log x) v 0 ≤
      ∑ k ∈ Finset.Icc 1 ⌊x⌋₊, -(Λ k / Real.sqrt k) * phiV (Real.log x) v (Real.log k) := by
  have hL := Real.log_pos hx
  rw [RH.Thesis.LevyEnergy.combMass, neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
  refine Finset.sum_le_sum fun k hk => ?_
  rw [Finset.mem_Icc] at hk
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk.1
  have hw : 0 ≤ Λ k / Real.sqrt k := div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.sqrt_nonneg _)
  rw [← neg_mul]
  exact mul_le_mul_of_nonpos_left
    ((le_abs_self _).trans (abs_phiV_le hL (Real.log_nonneg hk1) v)) (neg_nonpos.mpr hw)

/-- The Weil matrix at level `x`: the archimedean pairing plus the pole density plus the prime comb, `L = log x`. -/
noncomputable def qWeil (x : ℝ) (m n : ℤ) : ℝ :=
  qArch (Real.log x) m n +
    (qDensity (Real.log x) (fun y => 2 * Real.cosh (y / 2)) m n +
      qDirac (Real.log x) (Finset.Icc 1 ⌊x⌋₊) (fun k => -(Λ k / Real.sqrt k)) (fun k => Real.log k) m n)

/-- `ψ` of Proposition 4.1 for the Weil kernel at level `x`. -/
noncomputable def psiWeil (x t : ℝ) : ℝ :=
  psiArch (Real.log x) t +
    (psiDensity (Real.log x) (fun y => 2 * Real.cosh (y / 2)) t +
      psiDiracComb (Real.log x) (Finset.Icc 1 ⌊x⌋₊) (fun k => -(Λ k / Real.sqrt k)) (fun k => Real.log k) t)

lemma differentiableAt_psiArch {L : ℝ} (hL : 0 < L) (t : ℝ) : DifferentiableAt ℝ (psiArch L) t := by
  have hd : HasDerivAt (psiArch L)
      ((RH.Thesis.archKernel 0 + ∫ u in Set.Ioi L, levyW u) / 2 * deriv (psiDirac L 0) t +
        1 / 2 * deriv (psiFP L levyW) t) t :=
    ((hasDerivAt_psiDirac L 0 t).differentiableAt.hasDerivAt.const_mul _).add
      ((hasDerivAt_psiFP hL (intervalIntegrable_mul_levyW hL) t).differentiableAt.hasDerivAt.const_mul
        (1 / 2))
  exact hd.differentiableAt

lemma differentiableAt_psiDiracComb {ι : Type*} (L : ℝ) (s : Finset ι) (w y : ι → ℝ) (t : ℝ) :
    DifferentiableAt ℝ (psiDiracComb L s w y) t :=
  (HasDerivAt.fun_sum (u := s) (A := fun k x => w k * psiDirac L (y k) x)
    (fun k _ => (hasDerivAt_psiDirac L (y k) t).const_mul (w k))).differentiableAt

/-- **Proposition 4.1 for the Weil kernel.** For `x > 1`, `qWeil x` satisfies `SpecialQ` with `b n = ψ(n)` and
`a n = ψ'(n)` for `ψ = psiWeil x`. This is the hypothesis `hq` of `theorem_6_1` for the Weil matrix. -/
theorem specialQ_qWeil {x : ℝ} (hx : 1 < x) :
    RH.ConnesVS.SpecialQ (qWeil x) (fun n => deriv (psiWeil x) n) (fun n => psiWeil x n) := by
  have hL := Real.log_pos hx
  refine specialQ_congr (specialQ_weilKernel hx) (fun _ _ => rfl) (fun n => ?_) (fun _ => rfl)
  have h2 := (hasDerivAt_psiDensity hL
    ((by fun_prop : Continuous fun y : ℝ => 2 * Real.cosh (y / 2)).intervalIntegrable 0 (Real.log x))
    (n : ℝ)).differentiableAt
  have h3 := differentiableAt_psiDiracComb (Real.log x) (Finset.Icc 1 ⌊x⌋₊)
    (fun k => -(Λ k / Real.sqrt k)) (fun k => Real.log k) (n : ℝ)
  rw [show psiWeil x = psiArch (Real.log x) + (psiDensity (Real.log x) (fun y => 2 * Real.cosh (y / 2)) +
      psiDiracComb (Real.log x) (Finset.Icc 1 ⌊x⌋₊) (fun k => -(Λ k / Real.sqrt k)) (fun k => Real.log k))
      from rfl, deriv_add (differentiableAt_psiArch hL _) (h2.add h3), deriv_add h2 h3]

/-- The explicit lower bound `λ₀(x) = 2c_L − 8 sinh(L/2) − 2 S_x` with `L = log x`,
`c_L = (k(0) + ∫_L^∞ w)/2` and `S_x = Σ_{n ≤ x} Λ(n) n^{−1/2}`. -/
noncomputable def lamWeil (x : ℝ) : ℝ :=
  (RH.Thesis.archKernel 0 + ∫ u in Set.Ioi (Real.log x), levyW u) - 8 * Real.sinh (Real.log x / 2)
    - 2 * RH.Thesis.LevyEnergy.combMass x

/-- **The Weil matrix is bounded below.** For `x > 1`, every truncation of `qWeil x` satisfies
`λ₀(x) v·v ≤ v·Q_N v`. This is H1 of `theorem_6_1` for the Weil matrix at `λ = λ₀(x)`. -/
theorem qWeil_lower {x : ℝ} (hx : 1 < x) (N : ℕ) (v : RH.ConnesVS.Idx N → ℝ) :
    lamWeil x * (v ⬝ᵥ v) ≤ v ⬝ᵥ RH.ConnesVS.trunc (qWeil x) N *ᵥ v := by
  have hL := Real.log_pos hx
  have hD : IntervalIntegrable (fun y : ℝ => 2 * Real.cosh (y / 2)) volume 0 (Real.log x) :=
    (by fun_prop : Continuous fun y : ℝ => 2 * Real.cosh (y / 2)).intervalIntegrable 0 _
  have hq : v ⬝ᵥ RH.ConnesVS.trunc (qWeil x) N *ᵥ v =
      archPair (Real.log x) (phiV (Real.log x) v) +
        ((∫ y in (0:ℝ)..Real.log x, 2 * Real.cosh (y / 2) * phiV (Real.log x) v y) +
          ∑ k ∈ Finset.Icc 1 ⌊x⌋₊, -(Λ k / Real.sqrt k) * phiV (Real.log x) v (Real.log k)) := by
    have hsplit : qForm (qWeil x) v = qForm (qArch (Real.log x)) v +
        (qForm (qDensity (Real.log x) (fun y => 2 * Real.cosh (y / 2))) v +
          qForm (qDirac (Real.log x) (Finset.Icc 1 ⌊x⌋₊) (fun k => -(Λ k / Real.sqrt k))
            (fun k => Real.log k)) v) := by
      rw [← qForm_add, ← qForm_add]
      rfl
    rw [dotProduct_trunc, hsplit, qForm_qArch hL, qForm_qDensity hL hD, qForm_qDirac]
  have key : lamWeil x * (v ⬝ᵥ v) =
      (RH.Thesis.archKernel 0 + ∫ u in Set.Ioi (Real.log x), levyW u) / 2 * phiV (Real.log x) v 0 +
        (-(4 * Real.sinh (Real.log x / 2)) * phiV (Real.log x) v 0 +
          -RH.Thesis.LevyEnergy.combMass x * phiV (Real.log x) v 0) := by
    rw [phiV_zero hL, lamWeil]
    ring
  rw [hq, key]
  have h1 := archPair_phiV_ge hL v
  have h2 := pole_phiV_ge hL v
  have h3 := primes_phiV_ge hx v
  linarith

/-- `λ*(x) = inf { v·Q_N v : N, v·v = 1 }`, the bottom of the Rayleigh quotients of the truncations of `qWeil x`. -/
noncomputable def lamStar (x : ℝ) : ℝ :=
  sInf {r : ℝ | ∃ (N : ℕ) (v : RH.ConnesVS.Idx N → ℝ), v ⬝ᵥ v = 1 ∧
    r = v ⬝ᵥ RH.ConnesVS.trunc (qWeil x) N *ᵥ v}

lemma rayleigh_nonempty (x : ℝ) :
    {r : ℝ | ∃ (N : ℕ) (v : RH.ConnesVS.Idx N → ℝ), v ⬝ᵥ v = 1 ∧
      r = v ⬝ᵥ RH.ConnesVS.trunc (qWeil x) N *ᵥ v}.Nonempty :=
  ⟨_, 0, fun _ => 1, by simp [dotProduct], rfl⟩

lemma rayleigh_lower {x : ℝ} (hx : 1 < x) :
    ∀ r ∈ {r : ℝ | ∃ (N : ℕ) (v : RH.ConnesVS.Idx N → ℝ), v ⬝ᵥ v = 1 ∧
      r = v ⬝ᵥ RH.ConnesVS.trunc (qWeil x) N *ᵥ v}, lamWeil x ≤ r := by
  rintro r ⟨N, v, hv, rfl⟩
  simpa [hv] using qWeil_lower hx N v

/-- `λ₀(x) ≤ λ*(x)`: the set of Rayleigh quotients is nonempty and bounded below by `λ₀(x)`. -/
theorem lamWeil_le_lamStar {x : ℝ} (hx : 1 < x) : lamWeil x ≤ lamStar x :=
  le_csInf (rayleigh_nonempty x) (rayleigh_lower hx)

/-- **H1 for the Weil matrix at the bottom of the spectrum.** For `x > 1`, every truncation of `qWeil x` satisfies
`λ*(x) v·v ≤ v·Q_N v` with `λ*(x)` the infimum of the Rayleigh quotients. This is H1 of `theorem_6_1` at the
`λ` to which H2 and H3 refer. -/
theorem H1_weil {x : ℝ} (hx : 1 < x) :
    ∀ (N : ℕ) (v : RH.ConnesVS.Idx N → ℝ),
      lamStar x * (v ⬝ᵥ v) ≤ v ⬝ᵥ RH.ConnesVS.trunc (qWeil x) N *ᵥ v := by
  intro N v
  by_cases hv : v ⬝ᵥ v = 0
  · rw [dotProduct_self_eq_zero.mp hv]
    simp
  have hpos : 0 < v ⬝ᵥ v :=
    lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)) (Ne.symm hv)
  set t := v ⬝ᵥ v with ht
  set c := (Real.sqrt t)⁻¹ with hc
  have hc2 : c * c = t⁻¹ := by
    rw [hc, ← mul_inv, Real.mul_self_sqrt hpos.le]
  have hu : (c • v) ⬝ᵥ (c • v) = 1 := by
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, hc2, ← ht,
      inv_mul_cancel₀ hpos.ne']
  have hq : (c • v) ⬝ᵥ RH.ConnesVS.trunc (qWeil x) N *ᵥ (c • v) =
      (v ⬝ᵥ RH.ConnesVS.trunc (qWeil x) N *ᵥ v) / t := by
    rw [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, hc2,
      inv_mul_eq_div]
  have hle : lamStar x ≤ (v ⬝ᵥ RH.ConnesVS.trunc (qWeil x) N *ᵥ v) / t :=
    csInf_le ⟨lamWeil x, rayleigh_lower hx⟩ ⟨N, c • v, hu, hq.symm⟩
  exact (le_div_iff₀ hpos).mp hle

/-- **Theorem 6.1 for the Weil matrix.** For `x > 1`, with `q = qWeil x` and `λ = λ*(x)`, the hypotheses `hq`
(`specialQ_qWeil`) and H1 (`H1_weil`) of `theorem_6_1` are discharged: under H2 (a gap `δ` above `λ*(x)` on
`ξ^⊥`), H3 (even unit trial vectors close to `ξ` with energy near `λ*(x)`), `ξ` even and square-summable, and `ftl2 ξ`
nonzero somewhere in the upper half-plane, every zero of `ftl2 ξ` is real. On the path: H2, H3 and `hU` for the Weil
matrix are what remains of `theorem_6_1` on this route. -/
theorem theorem_6_1_weil {x : ℝ} (hx : 1 < x) (δ : ℝ) (hδ : 0 < δ) (ξ : ℤ → ℝ)
    (hξ : Summable fun k => ξ k ^ 2)
    (H2 : ∀ (N : ℕ) (v : RH.ConnesVS.Idx N → ℝ), (∑ i, v i * ξ i.1) = 0 →
      (lamStar x + δ) * (v ⬝ᵥ v) ≤ v ⬝ᵥ RH.ConnesVS.trunc (qWeil x) N *ᵥ v)
    (H3 : ∀ ε : ℝ, 0 < ε → ∃ (N : ℕ) (u : RH.ConnesVS.Idx N → ℝ), (∀ i, u i.neg = u i) ∧ u ⬝ᵥ u = 1 ∧
      ∑' k, (RH.ConnesVS.extZ u k - ξ k) ^ 2 < ε ^ 2 ∧
        u ⬝ᵥ RH.ConnesVS.trunc (qWeil x) N *ᵥ u < lamStar x + ε)
    (hev : ∀ k, ξ (-k) = ξ k) (hU : ∃ z₁ : ℂ, 0 < z₁.im ∧ RH.ConnesVS.ftl2 ξ z₁ ≠ 0) :
    ∀ z : ℂ, RH.ConnesVS.ftl2 ξ z = 0 → z.im = 0 :=
  RH.ConnesVS.theorem_6_1 (specialQ_qWeil hx) (lamStar x) δ hδ ξ hξ (H1_weil hx) H2 H3 hev hU

end RH.ConnesVSQuad

#print axioms RH.ConnesVSQuad.star_mul_exp
#print axioms RH.ConnesVSQuad.integrand_pos
#print axioms RH.ConnesVSQuad.integrand_neg
#print axioms RH.ConnesVSQuad.convStar_Ub_pos
#print axioms RH.ConnesVSQuad.convStar_Ub_neg
#print axioms RH.ConnesVSQuad.convStar_neg
#print axioms RH.ConnesVSQuad.convStar_Ub_off
#print axioms RH.ConnesVSQuad.convStar_Ub_diag
#print axioms RH.ConnesVSQuad.exp_arg
#print axioms RH.ConnesVSQuad.qPt_off
#print axioms RH.ConnesVSQuad.qPt_diag
#print axioms RH.ConnesVSQuad.qPt_re
#print axioms RH.ConnesVSQuad.psiDirac_int
#print axioms RH.ConnesVSQuad.hasDerivAt_psiDirac
#print axioms RH.ConnesVSQuad.deriv_psiDirac_int
#print axioms RH.ConnesVSQuad.psiDirac_neg
#print axioms RH.ConnesVSQuad.deriv_psiDirac_neg
#print axioms RH.ConnesVSQuad.qPt_off_psi
#print axioms RH.ConnesVSQuad.qPt_diag_psi
#print axioms RH.ConnesVSQuad.qPt_zero
#print axioms RH.ConnesVSQuad.specialQ_add
#print axioms RH.ConnesVSQuad.deriv_psiDiracComb
#print axioms RH.ConnesVSQuad.specialQ_dirac
#print axioms RH.ConnesVSQuad.psiDensity_eq
#print axioms RH.ConnesVSQuad.continuous_psiDirac_left
#print axioms RH.ConnesVSQuad.intervalIntegrable_psiDirac_mul
#print axioms RH.ConnesVSQuad.hasDerivAt_psiDensity
#print axioms RH.ConnesVSQuad.specialQ_density
#print axioms RH.ConnesVSQuad.specialQ_continuousOn
#print axioms RH.ConnesVSQuad.specialQ_pole
#print axioms RH.ConnesVSQuad.specialQ_primeComb
#print axioms RH.ConnesVSQuad.specialQ_pole_primeComb
#print axioms RH.ConnesVSQuad.specialQ_smul
#print axioms RH.ConnesVSQuad.specialQ_congr
#print axioms RH.ConnesVSQuad.specialQ_delta
#print axioms RH.ConnesVSQuad.aestronglyMeasurable_of_mul
#print axioms RH.ConnesVSQuad.abs_psiDirac_sub_le
#print axioms RH.ConnesVSQuad.abs_derivPsi_sub_le
#print axioms RH.ConnesVSQuad.intervalIntegrable_FP
#print axioms RH.ConnesVSQuad.hasDerivAt_psiFP
#print axioms RH.ConnesVSQuad.specialQ_FP
#print axioms RH.ConnesVSQuad.measurable_levyW
#print axioms RH.ConnesVSQuad.levyW_nonneg
#print axioms RH.ConnesVSQuad.abs_mul_levyW_le
#print axioms RH.ConnesVSQuad.intervalIntegrable_mul_levyW
#print axioms RH.ConnesVSQuad.integrableOn_levyW_Ioi
#print axioms RH.ConnesVSQuad.specialQ_arch
#print axioms RH.ConnesVSQuad.specialQ_weilKernel
#print axioms RH.ConnesVSQuad.dotProduct_trunc
#print axioms RH.ConnesVSQuad.qForm_add
#print axioms RH.ConnesVSQuad.phiV_zero
#print axioms RH.ConnesVSQuad.integrable_Ub_pos
#print axioms RH.ConnesVSQuad.integrable_Ub_neg
#print axioms RH.ConnesVSQuad.star_fV_mul
#print axioms RH.ConnesVSQuad.convStar_fV
#print axioms RH.ConnesVSQuad.phiV_eq
#print axioms RH.ConnesVSQuad.norm_convStar_le
#print axioms RH.ConnesVSQuad.convStar_self_zero
#print axioms RH.ConnesVSQuad.integrable_normSq_fV
#print axioms RH.ConnesVSQuad.abs_phiV_le
#print axioms RH.ConnesVSQuad.qPt_re_kC
#print axioms RH.ConnesVSQuad.continuous_kC
#print axioms RH.ConnesVSQuad.intervalIntegrable_fun_sum
#print axioms RH.ConnesVSQuad.integral_sum_sum
#print axioms RH.ConnesVSQuad.intervalIntegrable_density_qPt
#print axioms RH.ConnesVSQuad.intervalIntegrable_FPd
#print axioms RH.ConnesVSQuad.intervalIntegrable_FP_qPt
#print axioms RH.ConnesVSQuad.qForm_qDirac
#print axioms RH.ConnesVSQuad.qForm_qDensity
#print axioms RH.ConnesVSQuad.qForm_qArch
#print axioms RH.ConnesVSQuad.levyW_nonneg'
#print axioms RH.ConnesVSQuad.archPair_phiV_ge
#print axioms RH.ConnesVSQuad.integral_pole
#print axioms RH.ConnesVSQuad.pole_phiV_ge
#print axioms RH.ConnesVSQuad.primes_phiV_ge
#print axioms RH.ConnesVSQuad.differentiableAt_psiArch
#print axioms RH.ConnesVSQuad.differentiableAt_psiDiracComb
#print axioms RH.ConnesVSQuad.specialQ_qWeil
#print axioms RH.ConnesVSQuad.qWeil_lower
#print axioms RH.ConnesVSQuad.rayleigh_nonempty
#print axioms RH.ConnesVSQuad.rayleigh_lower
#print axioms RH.ConnesVSQuad.lamWeil_le_lamStar
#print axioms RH.ConnesVSQuad.H1_weil
#print axioms RH.ConnesVSQuad.theorem_6_1_weil
