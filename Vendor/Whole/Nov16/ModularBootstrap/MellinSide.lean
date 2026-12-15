-- MOVED from intake/raw/plans_2026-11-16/modular_bootstrap/MellinSide.lean@b75b7a677 (whole file, raw).
import Mathlib

/-!
Appendix A of hexagon:2611.00174v1 ("Mellin space approach"): the statements provable at the pin.

A functional of the paper is a function that the planar Fourier transform sends to minus itself. On the Mellin side
that symmetry is the reflection `s ↦ 1 - s`, and the vacuum becomes a bound on every vertical line through an
integer. This file has the two halves of that starting point, (A.3) and (A.6)–(A.7), and the closed-form data of the
free boundary, (A.19)–(A.22) and (A.51).

Run: `lake env lean intake/raw/plans_2026-11-16/modular_bootstrap/MellinSide.lean`.
-/

open Complex MeasureTheory Set
open scoped Real

namespace RH.Bootstrap.MellinSide

/-! ### A.1 The reflection -/

/-- (A.3)(i), without the Gamma factor. A function with the crossing relation `F β = -β⁻¹ F(1/β)` has a Mellin
transform that is odd under `s ↦ 1 - s`. In the paper `F` is the Laplace transform of a functional, and this is how
the Fourier symmetry becomes a reflection. -/
theorem mellin_reflect_of_crossing (F : ℝ → ℂ)
    (h : ∀ β : ℝ, 0 < β → F β = -((β : ℂ)⁻¹ * F β⁻¹)) (s : ℂ) :
    mellin F (1 - s) = - mellin F s := by
  have h1 : mellin F s = mellin (fun t : ℝ => -((t : ℂ) ^ (-1 : ℂ) • F t⁻¹)) s := by
    unfold mellin
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    have ht' : (0 : ℝ) < t := ht
    simp only [cpow_neg_one, smul_eq_mul]
    rw [h t ht']
  have h2 : mellin (fun t : ℝ => -((t : ℂ) ^ (-1 : ℂ) • F t⁻¹)) s
      = - mellin (fun t : ℝ => (t : ℂ) ^ (-1 : ℂ) • F t⁻¹) s := by
    simp only [mellin, smul_neg, integral_neg]
  have h3 : -(s + -1) = 1 - s := by ring
  rw [h1, h2, mellin_cpow_smul, mellin_comp_inv, h3, neg_neg]

/-- (A.3)(iii), first half: under the crossing relation the Mellin transform has the same size at `s` and at its
mirror point `1 - s`. A bound on a vertical line is a bound on the mirror line. -/
theorem norm_mellin_reflect_of_crossing (F : ℝ → ℂ)
    (h : ∀ β : ℝ, 0 < β → F β = -((β : ℂ)⁻¹ * F β⁻¹)) (s : ℂ) :
    ‖mellin F (1 - s)‖ = ‖mellin F s‖ := by
  rw [mellin_reflect_of_crossing F h s, norm_neg]

/-! ### A.1 The vacuum: a bound on every vertical line through an integer -/

/-- (A.3)(iii), second half: on a vertical line the Mellin transform is bounded by the absolute moment whose order
is the line's real part. -/
theorem norm_mellin_le_moment (g : ℝ → ℝ) (z : ℂ) :
    ‖mellin (fun t => (g t : ℂ)) z‖ ≤ ∫ t in Ioi (0 : ℝ), |g t| * t ^ (z.re - 1) := by
  have hpt : ∀ t ∈ Ioi (0 : ℝ), ‖(t : ℂ) ^ (z - 1) • (g t : ℂ)‖ = |g t| * t ^ (z.re - 1) := by
    intro t ht
    have ht' : (0 : ℝ) < t := ht
    have h1 : ‖(t : ℂ) ^ (z - 1)‖ = t ^ (z.re - 1) := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos ht']
      simp
    rw [norm_smul, h1, Complex.norm_real, Real.norm_eq_abs, mul_comm]
  calc ‖mellin (fun t => (g t : ℂ)) z‖
      ≤ ∫ t in Ioi (0 : ℝ), ‖(t : ℂ) ^ (z - 1) • (g t : ℂ)‖ := by
        unfold mellin
        exact norm_integral_le_integral_norm _
    _ = ∫ t in Ioi (0 : ℝ), |g t| * t ^ (z.re - 1) :=
        setIntegral_congr_fun measurableSet_Ioi hpt

/-- (A.6), first line: a weight that dominates one of its monomials, `v tⁿ ≤ V t`, bounds the absolute moment of
order `n` by the weighted mass. In the paper `V` is the Cardy weight, whose Taylor coefficients are all positive, so
this holds for every `n ≥ 2` at once. -/
theorem moment_le_mass (g V : ℝ → ℝ) (n : ℕ) (v : ℝ)
    (hV : ∀ t : ℝ, 0 < t → v * t ^ n ≤ V t)
    (hmass : IntegrableOn (fun t => |g t| * V t) (Ioi 0))
    (hmom : IntegrableOn (fun t => |g t| * t ^ n) (Ioi 0)) :
    v * ∫ t in Ioi (0 : ℝ), |g t| * t ^ n ≤ ∫ t in Ioi (0 : ℝ), |g t| * V t := by
  rw [← integral_const_mul]
  refine setIntegral_mono_on (Integrable.const_mul hmom v) hmass measurableSet_Ioi ?_
  intro t ht
  have h2 := mul_le_mul_of_nonneg_left (hV t ht) (abs_nonneg (g t))
  calc v * (|g t| * t ^ n) = |g t| * (v * t ^ n) := by ring
    _ ≤ |g t| * V t := h2

/-- (A.7): on the line `Re z = n + 1` the Mellin transform is at most the weighted mass divided by the weight's
`n`-th coefficient. This is the paper's starting point on the Mellin side: where the strip argument sees the vacuum
as one point on an edge, here it is a bound on every vertical line through an integer. -/
theorem norm_mellin_le_mass_on_line (g V : ℝ → ℝ) (n : ℕ) (v : ℝ) (hv : 0 < v)
    (hV : ∀ t : ℝ, 0 < t → v * t ^ n ≤ V t)
    (hmass : IntegrableOn (fun t => |g t| * V t) (Ioi 0))
    (hmom : IntegrableOn (fun t => |g t| * t ^ n) (Ioi 0))
    (z : ℂ) (hz : z.re = n + 1) :
    ‖mellin (fun t => (g t : ℂ)) z‖ ≤ (∫ t in Ioi (0 : ℝ), |g t| * V t) / v := by
  have h1 := norm_mellin_le_moment g z
  have h3 : ∫ t in Ioi (0 : ℝ), |g t| * t ^ (z.re - 1) = ∫ t in Ioi (0 : ℝ), |g t| * t ^ n := by
    simp only [hz, add_sub_cancel_right, Real.rpow_natCast]
  rw [h3] at h1
  have h2 := moment_le_mass g V n v hV hmass hmom
  rw [le_div_iff₀ hv]
  linarith [mul_le_mul_of_nonneg_right h1 hv.le, h2]

/-! ### A.3 The free boundary in closed form -/

/-- (A.19): the periodic form `cosh 2πb + cos 2πq = 2` of the curve is `sinh² πb = sin² πq`, the curve
`sinh πb = i sinh πp` with `q = i p`. -/
theorem curve_iff (b q : ℂ) :
    cosh (2 * π * b) + cos (2 * π * q) = 2 ↔ sinh (π * b) ^ 2 = sin (π * q) ^ 2 := by
  have h1 : cosh (2 * π * b) = 1 + 2 * sinh (π * b) ^ 2 := by
    have : (2 * π * b : ℂ) = 2 * (π * b) := by ring
    rw [this, cosh_two_mul, cosh_sq]
    ring
  have h2 : cos (2 * π * q) = 1 - 2 * sin (π * q) ^ 2 := by
    have : (2 * π * q : ℂ) = 2 * (π * q) := by ring
    rw [this, cos_two_mul, cos_sq']
    ring
  rw [h1, h2]
  constructor
  · intro h
    linear_combination h / 2
  · intro h
    linear_combination 2 * h

/-- (A.21), the tip is on the curve: at `q = 1/2` and `b = x₁* = arsinh 1 / π` both sides of `sinh πb = sin πq`
are `1`. -/
theorem tip_on_curve : Real.sinh (π * (Real.arsinh 1 / π)) = Real.sin (π * (1 / 2)) := by
  have h : π * (Real.arsinh 1 / π) = Real.arsinh 1 := by
    field_simp
  rw [h, Real.sinh_arsinh, show π * (1 / 2) = π / 2 by ring, Real.sin_pi_div_two]

/-- (A.21), the tip's position: the action `ω = (2π/3) b q` at the tip is `μ* = arsinh 1 / 3`, which is `π x₁* / 3`.
The threshold of the Mellin argument is the threshold of the strip argument. -/
theorem tip_action : (2 * π / 3) * (Real.arsinh 1 / π) * (1 / 2) = Real.arsinh 1 / 3 := by
  rw [show (2 * π / 3) * (Real.arsinh 1 / π) * (1 / 2) = (π / π) * (Real.arsinh 1 / 3) by ring,
    div_self Real.pi_ne_zero, one_mul]

/-- (A.22), on the free boundary `Re q = 1/2`: there `sin πq = cosh(π Im q)`, so the curve reads
`cosh(πν/2μ) = sinh 3μ` and the boundary is a graph over `μ`. -/
theorem sin_on_free_boundary (y : ℝ) :
    sin (π * ((1 / 2 : ℂ) + y * I)) = cosh (π * y) := by
  have h : (π : ℂ) * ((1 / 2 : ℂ) + y * I) = (π * y) * I + π / 2 := by ring
  rw [h, Complex.sin_add_pi_div_two, Complex.cos_mul_I]

/-- (A.51): the width of the contact set is the zero law. With `A = arccosh(sinh πx)`, the half-width
`ν*(μ) = (2μ/π) A` at `μ = πx/3` is `(π/2) x ρ_U(x)` for `ρ_U(x) = (4/(3π)) A`. -/
theorem contact_width_eq_zero_law (x A : ℝ) :
    (2 * (π * x / 3) / π) * A = (π / 2) * x * ((4 / (3 * π)) * A) := by
  have h := Real.pi_ne_zero
  field_simp
  ring

/-! ### The link to the temperature -/

/-- The crossing relation of weight `k` and sign `ε` in the temperature, `F β = ε β^{-k} F(1/β)`, is the reflection
`s ↦ k - s` of the Mellin transform. The paper's functionals are the case `k = 1`, `ε = -1`; the theta function of a
lattice in the plane is `k = 1`, `ε = 1`. -/
theorem mellin_reflect_of_crossing_weight (F : ℝ → ℂ) (k ε : ℂ)
    (h : ∀ β : ℝ, 0 < β → F β = ε * ((β : ℂ) ^ (-k) * F β⁻¹)) (s : ℂ) :
    mellin F s = ε * mellin F (k - s) := by
  have h1 : mellin F s = mellin (fun t : ℝ => ε • ((t : ℂ) ^ (-k) • F t⁻¹)) s := by
    unfold mellin
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    have ht' : (0 : ℝ) < t := ht
    simp only [smul_eq_mul]
    rw [h t ht']
  have h3 : -(s + -k) = k - s := by ring
  rw [h1, mellin_const_smul, mellin_cpow_smul, mellin_comp_inv, h3, smul_eq_mul]

/-- The link to the temperature for a sum of exponentials. If `F β = Σ aᵢ e^{-pᵢ β}` has the crossing relation of
weight `k` and sign `ε`, its Dirichlet series `Σ aᵢ pᵢ^{-s}` times `Γ(s)` is reflected by `s ↦ k - s`. The step from
the temperature to the Dirichlet series is Mathlib's `hasSum_mellin`, the lemma under the theta functions of the
record; the reflection is `mellin_reflect_of_crossing_weight`. -/
theorem gamma_dirichlet_reflect {ι : Type*} [Countable ι] (a : ι → ℂ) (p : ι → ℝ) (F : ℝ → ℂ) (k ε s : ℂ)
    (hp : ∀ i, a i = 0 ∨ 0 < p i)
    (hF : ∀ t ∈ Ioi (0 : ℝ), HasSum (fun i => a i * ((Real.exp (-p i * t) : ℝ) : ℂ)) (F t))
    (h : ∀ β : ℝ, 0 < β → F β = ε * ((β : ℂ) ^ (-k) * F β⁻¹))
    (hs : 0 < s.re) (hks : 0 < (k - s).re)
    (hsum : Summable fun i => ‖a i‖ / (p i) ^ s.re)
    (hsum' : Summable fun i => ‖a i‖ / (p i) ^ (k - s).re) :
    ∑' i, Gamma s * a i / (p i : ℂ) ^ s = ε * ∑' i, Gamma (k - s) * a i / (p i : ℂ) ^ (k - s) := by
  rw [(hasSum_mellin hp hs hF hsum).tsum_eq, (hasSum_mellin hp hks hF hsum').tsum_eq]
  exact mellin_reflect_of_crossing_weight F k ε h s

/-- The case of weight one and sign one, inside the strip `0 < Re s < 1`: a sum of exponentials in the temperature
with `F β = β⁻¹ F(1/β)` has `Γ(s) Σ aᵢ pᵢ^{-s}` symmetric under `s ↦ 1 - s`, the symmetry of `ξ`. The difference of
two solutions of the paper's crossing equation at one central charge is such a sum when both are gapped, because the
vacuum terms cancel. -/
theorem gamma_dirichlet_symm {ι : Type*} [Countable ι] (a : ι → ℂ) (p : ι → ℝ) (F : ℝ → ℂ) (s : ℂ)
    (hp : ∀ i, a i = 0 ∨ 0 < p i)
    (hF : ∀ t ∈ Ioi (0 : ℝ), HasSum (fun i => a i * ((Real.exp (-p i * t) : ℝ) : ℂ)) (F t))
    (h : ∀ β : ℝ, 0 < β → F β = (β : ℂ)⁻¹ * F β⁻¹)
    (hs : 0 < s.re) (hs1 : s.re < 1)
    (hsum : Summable fun i => ‖a i‖ / (p i) ^ s.re)
    (hsum' : Summable fun i => ‖a i‖ / (p i) ^ (1 - s.re)) :
    ∑' i, Gamma s * a i / (p i : ℂ) ^ s = ∑' i, Gamma (1 - s) * a i / (p i : ℂ) ^ (1 - s) := by
  have h' : ∀ β : ℝ, 0 < β → F β = (1 : ℂ) * ((β : ℂ) ^ (-(1 : ℂ)) * F β⁻¹) := by
    intro β hβ
    rw [one_mul, cpow_neg_one]
    exact h β hβ
  have e : ((1 : ℂ) - s).re = 1 - s.re := by simp
  have hks : 0 < ((1 : ℂ) - s).re := by rw [e]; linarith
  have hsum'' : Summable fun i => ‖a i‖ / (p i) ^ ((1 : ℂ) - s).re := by rw [e]; exact hsum'
  have key := gamma_dirichlet_reflect a p F 1 1 s hp hF h' hs hks hsum hsum''
  rw [one_mul] at key
  exact key

end RH.Bootstrap.MellinSide

#print axioms RH.Bootstrap.MellinSide.mellin_reflect_of_crossing_weight
#print axioms RH.Bootstrap.MellinSide.gamma_dirichlet_reflect
#print axioms RH.Bootstrap.MellinSide.gamma_dirichlet_symm

#print axioms RH.Bootstrap.MellinSide.mellin_reflect_of_crossing
#print axioms RH.Bootstrap.MellinSide.norm_mellin_reflect_of_crossing
#print axioms RH.Bootstrap.MellinSide.norm_mellin_le_moment
#print axioms RH.Bootstrap.MellinSide.moment_le_mass
#print axioms RH.Bootstrap.MellinSide.norm_mellin_le_mass_on_line
#print axioms RH.Bootstrap.MellinSide.curve_iff
#print axioms RH.Bootstrap.MellinSide.tip_on_curve
#print axioms RH.Bootstrap.MellinSide.tip_action
#print axioms RH.Bootstrap.MellinSide.sin_on_free_boundary
#print axioms RH.Bootstrap.MellinSide.contact_width_eq_zero_law
