import Mathlib
import BrandtBridge.Target
import BrandtBridge.Level
import BrandtBridge.Theta

/-!
# The strip levels against an abstract target (clean port, work package C3b)

Port of `StripLevel`, `StripLevel.F`, `F_differentiableOn`, `F_eq_LSeries` from
`openai-math/lean/OAI/Bridge/CMStripLevel.lean`, with OpenAI's ideal character `η` replaced by the bare data the
strip argument uses (`StripTarget`).

What `η` contributed in OpenAI's tree, and the field that now carries it:
* the coefficient sequence `normFiberCoeff (idealCoeff η)`: `Target.a`;
* the lattice theta function `HeckeTheta.pair (coefficients η)` (a Mathlib `WeakFEPair`) and the fact that it is a
  strong pair, which is exactly "`η` nonprincipal" (`η.residue ≠ 1`): `pair`, `strong`;
* the identity `Σ_n a(n) e^{−π n τ} = (1/6) f(τ)` (`hasSum_normFiber_theta`): `theta_eq`;
* the L-function `LFunction η = latticeL/6`: `L`, `L_eq`.

The constant `6` is the number of units of the order (OpenAI: the `ℤ[ω]` unit group), the same `6` as the mass of a
level, so that a level with `c = 6` has `S = 6 a` on its window.
-/

namespace BrandtBridge

noncomputable section
open scoped Classical BigOperators
open Complex Real

namespace Bridge.CMWindow

namespace Level

variable (L : Level)

/-- **Positivity + Deligne:** `|S(n)| ≤ 6·d(n)√n`. -/
theorem norm_coeff_le_deligne (n : ℕ) :
    ‖L.coeff n‖ ≤ 6 * ((n.divisors.card : ℝ) * Real.sqrt n) := by
  unfold coeff
  calc ‖∑ f, ((L.w f : ℝ) : ℂ) * ((L.lam f n : ℝ) : ℂ)‖
      ≤ ∑ f, ‖((L.w f : ℝ) : ℂ) * ((L.lam f n : ℝ) : ℂ)‖ := norm_sum_le _ _
    _ = ∑ f, L.w f * |L.lam f n| := by
        refine Finset.sum_congr rfl (fun f _ => ?_)
        rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg (L.w_nonneg f)]
    _ ≤ ∑ f, L.w f * ((n.divisors.card : ℝ) * Real.sqrt n) :=
        Finset.sum_le_sum (fun f _ => mul_le_mul_of_nonneg_left (L.deligne f n) (L.w_nonneg f))
    _ = 6 * ((n.divisors.card : ℝ) * Real.sqrt n) := by rw [← Finset.sum_mul, L.mass]

/-- `|S(n)| ≤ 6·n^{3/2}`. -/
theorem norm_coeff_le (n : ℕ) : ‖L.coeff n‖ ≤ 6 * (n : ℝ) ^ ((3 : ℝ) / 2) := by
  refine (L.norm_coeff_le_deligne n).trans ?_
  have hd : (n.divisors.card : ℝ) ≤ n := by exact_mod_cast Nat.card_divisors_le_self n
  have hpow : (n : ℝ) ^ ((3 : ℝ) / 2) = n * Real.sqrt n := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' (Nat.cast_nonneg n) (by norm_num)]
    norm_num
  rw [hpow]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hd (Real.sqrt_nonneg _)) (by norm_num)

end Level

end Bridge.CMWindow

namespace Bridge.CMStrip
open Bridge.CMWindow

/-- **An abstract strip target**: a `Target` (coefficients `a`) together with the data the strip argument uses
about its L-function: a strong functional-equation pair (Mathlib's `WeakFEPair` with `f₀ = g₀ = 0`: the
nonprincipal case; OpenAI: the lattice theta pair of `η`), the identity of its theta function with the
coefficient theta series, and `L` as the completed function with its Gamma/`π` factors, divided by the unit count
`6`. No relation between `signal`, `beta` and `L` is assumed. -/
structure StripTarget extends Target where
  /-- The functional-equation pair (OpenAI: `HeckeTheta.pair (coefficients η)`). -/
  pair : WeakFEPair ℂ
  /-- Strong pair: `f₀ = g₀ = 0` (OpenAI: `η.residue ≠ 1`, nonprincipal). -/
  strong : IsStrongFEPair pair
  /-- `Σ_n a(n) e^{−π n τ} = (1/6) f(τ)` (OpenAI: `hasSum_normFiber_theta`). -/
  theta_eq : ∀ τ : ℝ, 0 < τ →
    HasSum (fun n : ℕ => a n * ((Real.exp (-π * n * τ) : ℝ) : ℂ)) ((6 : ℂ)⁻¹ * pair.f τ)
  /-- The target L-function (OpenAI: `LFunction η`). -/
  L : ℂ → ℂ
  /-- `L(s) = π^s Γ(s)⁻¹ Λ(s) / 6` on `Re s > 0` (OpenAI: `LFunction η = latticeL/6`, for all `s`). -/
  L_eq : ∀ s : ℂ, 0 < s.re → L s = (π : ℂ) ^ s * (Complex.Gamma s)⁻¹ * pair.Λ s / 6

/-- The target's `L` is analytic on `Re s > 0` (`Λ` is entire for a strong pair; `π^s/Γ` is entire). -/
theorem StripTarget.L_differentiableOn (T : StripTarget) : DifferentiableOn ℂ T.L {s : ℂ | 0 < s.re} := by
  have hg : Differentiable ℂ (fun s : ℂ => (π : ℂ) ^ s * (Complex.Gamma s)⁻¹ * T.pair.Λ s / 6) := by
    intro s
    have h1 : DifferentiableAt ℂ (fun z : ℂ => (π : ℂ) ^ z) s :=
      (differentiable_id.const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))) s
    have h2 : DifferentiableAt ℂ (fun z : ℂ => (Complex.Gamma z)⁻¹) s := by
      have := Complex.differentiable_one_div_Gamma s
      simpa only [one_div] using this
    have h3 : DifferentiableAt ℂ T.pair.Λ s :=
      T.pair.differentiableAt_Λ (Or.inr T.strong.hf₀) (Or.inr T.strong.hg₀)
    exact ((h1.mul h2).mul h3).div_const _
  exact hg.differentiableOn.congr (fun s hs => T.L_eq s hs)

/-- **A level of the tower of `T`:** the spectral data plus the CM window `S(n) = c·a(n)` for `n < N`. -/
structure LevelOf (T : StripTarget) extends Level where
  c : ℂ
  c_ne : c ≠ 0
  N : ℕ
  cm_window : ∀ n, n < N → toLevel.coeff n = c * T.a n

open Theta

/-- **A level with its dual.** The level's spectral data and CM window (`LevelOf`), plus the dual
coefficients `D(n) = ⟨P_η, B(n) W P_η⟩`, the level `q = p`, and the Fricke identity of the level's theta
function. -/
structure StripLevel (T : StripTarget) extends LevelOf T where
  D : ℕ → ℂ
  q : ℝ
  q_pos : 0 < q
  dual_window : ∀ n, n < N → D n = 0
  dual_bound : ∀ n, ‖D n‖ ≤ 6 * (n : ℝ) ^ ((3 : ℝ) / 2)
  fricke : ∀ y : ℝ, 0 < y →
    theta toLevel.coeff q (1 / y) = -((y : ℂ) ^ 2) * theta D q y

namespace StripLevel

variable {T : StripTarget} (L : StripLevel T)

/-- The level's continued complex-time evolution, normalized by `c`. -/
def F (s : ℂ) : ℂ :=
  completed L.coeff L.D L.q s / ((((Real.sqrt L.q / (2 * π) : ℝ) : ℂ) ^ s) * Complex.Gamma s) / L.c

/-- The continued evolution is analytic on `Re s > 0`. `completed` is entire, since
`θ_S, θ_D` decay like `e^{−2πt/√q}` on `[1, ∞)`, and `Γ ≠ 0` there. -/
theorem F_differentiableOn : DifferentiableOn ℂ L.F {s : ℂ | 0 < s.re} := by
  intro s hs
  have hs' : 0 < s.re := hs
  have hA : (((Real.sqrt L.q / (2 * π) : ℝ) : ℂ)) ≠ 0 := by
    have : 0 < Real.sqrt L.q / (2 * π) := by
      have := Real.sqrt_pos.mpr L.q_pos
      positivity
    exact_mod_cast this.ne'
  have hcomp : DifferentiableAt ℂ (completed L.coeff L.D L.q) s :=
    ThetaAux.completed_differentiable L.q_pos L.norm_coeff_le L.dual_bound s
  have hpow : DifferentiableAt ℂ
      (fun z : ℂ => (((Real.sqrt L.q / (2 * π) : ℝ) : ℂ)) ^ z) s :=
    (differentiableAt_id).const_cpow (Or.inl hA)
  have hgam : DifferentiableAt ℂ Complex.Gamma s := by
    refine Complex.differentiableAt_Gamma s (fun m hm => ?_)
    have := congrArg Complex.re hm
    simp at this
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith
  have hne : (((Real.sqrt L.q / (2 * π) : ℝ) : ℂ)) ^ s * Complex.Gamma s ≠ 0 :=
    mul_ne_zero ((Complex.cpow_ne_zero_iff_of_exponent_ne_zero (fun h => by simp [h] at hs')).mpr hA)
      (Complex.Gamma_ne_zero_of_re_pos hs')
  unfold StripLevel.F
  exact ((hcomp.div (hpow.mul hgam) hne).div_const _).differentiableWithinAt

/-- The continued evolution is the level's Dirichlet series where that converges (by the Fricke
identity, splitting `∫_0^∞ θ_S t^{s−1}` at `1`). -/
theorem F_eq_LSeries {s : ℂ} (hs : 5 / 2 < s.re) : L.F s = L.c⁻¹ * LSeries L.coeff s := by
  have hs0 : 0 < s.re := by linarith
  have hsplit := (ThetaAux.mellin_theta_split L.q_pos L.norm_coeff_le L.dual_bound L.fricke s).2
  have hE1 := ThetaAux.mellin_theta_eq L.norm_coeff_le L.q_pos hs
  have hρ : 0 < 2 * π / Real.sqrt L.q := ThetaAux.rate_pos L.q_pos
  have hA : (((Real.sqrt L.q / (2 * π) : ℝ) : ℂ)) ^ s =
      (((2 * π / Real.sqrt L.q : ℝ) : ℂ)) ^ (-s) := by
    have h1 : (((Real.sqrt L.q / (2 * π) : ℝ) : ℂ)) = (((2 * π / Real.sqrt L.q : ℝ) : ℂ))⁻¹ := by
      rw [← Complex.ofReal_inv, inv_div]
    rw [h1, Complex.inv_cpow _ _ (by rw [Complex.arg_ofReal_of_nonneg hρ.le]; exact Real.pi_pos.ne),
      Complex.cpow_neg]
  have hρc : (((2 * π / Real.sqrt L.q : ℝ) : ℂ)) ^ (-s) ≠ 0 :=
    (Complex.cpow_ne_zero_iff_of_exponent_ne_zero (fun h => by simp [neg_eq_zero.mp h] at hs0)).mpr
      (Complex.ofReal_ne_zero.mpr hρ.ne')
  have hG : Complex.Gamma s ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hs0
  unfold StripLevel.F
  rw [← hsplit, hE1, hA]
  have hc := L.c_ne
  field_simp

end StripLevel

end Bridge.CMStrip

end

end BrandtBridge

#print axioms BrandtBridge.Bridge.CMWindow.Level.norm_coeff_le
#print axioms BrandtBridge.Bridge.CMStrip.StripTarget.L_differentiableOn
#print axioms BrandtBridge.Bridge.CMStrip.StripLevel.F_differentiableOn
#print axioms BrandtBridge.Bridge.CMStrip.StripLevel.F_eq_LSeries
