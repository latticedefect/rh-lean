import Mathlib
import Development.AbelianVarietyTheory.Proofs.GlobalInterpolation.ExplicitFormulaClosed
import Development.AbelianVarietyTheory.Proofs.GlobalInterpolation.ExplicitFormulaDirichletZerosRightHalf

/-!
# The explicit formula, pulled from the outside tree

The outside construction's tree proves the truncated explicit formula for every primitive Dirichlet character
(`GlobalTheory.ExplicitFormulaClosed.explicit_formula_closed`): `ψ₀(χ, u)` plus the sum of `u^ρ/ρ` over the zeros up to
height `T` is at most `C (u log²(quT)/T + log(qu) + Σ_{|γ| ≤ 1} 1/|ρ|)`. It also bounds `Σ_{|γ| ≤ T} 1/|ρ|`
(`GlobalTheory.ExplicitFormulaRight.recip_bound`).

With GRH for `χ` (every zero of the strip on `Re ρ = ½`) the zero sum is at most `√u Σ 1/|ρ|`, so
`ψ₀(χ, u) = O(√u log² u)`. Deep RH for `χ` needs `ψ₀(χ, u) = o(√u log u)` (Conrad's form of the first-order clock sum). GRH
gives one `log u` less than that.
-/

set_option autoImplicit false

namespace RH.ExplicitPull

open GlobalTheory.Mem.An

/-- **GRH for `χ`**: every zero of `L(s, χ)` in the strip `0 < Re s < 1` is on `Re s = ½`. -/
def GRHChi {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) : Prop :=
  ∀ ρ : ℂ, 0 < ρ.re → ρ.re < 1 → DirichletCharacter.LFunction χ ρ = 0 → ρ.re = 1 / 2

/-- **Deep RH for `χ` in Conrad's counting form**: `ψ₀(χ, u) / (√u log u) → 0`. On the deep RH route: the first-order clock
sum's convergence at the centre, which GRH alone does not give. -/
def PsiLittleO {q : ℕ} (χ : DirichletCharacter ℂ q) : Prop :=
  Filter.Tendsto (fun u : ℝ => ‖Formalism.MainNotions.GlobalTheoryTheory.psi0 χ u‖ / (Real.sqrt u * Real.log u)) Filter.atTop (nhds 0)

theorem norm_zsum_le {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (t T : ℝ) (f : ℂ → ℂ) :
    ‖zsum χ t T f‖ ≤ zsumR χ t T (fun ρ => ‖f ρ‖) := by
  have hf := GlobalTheory.ExplicitFormulaRight.zfin χ t T
  unfold zsum
  rw [finsum_mem_eq_finite_toFinset_sum _ hf, GlobalTheory.ExplicitFormulaRight.zsumR_eq]
  refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun ρ _ => ?_))
  rw [norm_mul, Complex.norm_natCast]

theorem zsumR_mul_const {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (t T c : ℝ) (f : ℂ → ℝ) :
    zsumR χ t T (fun ρ => c * f ρ) = c * zsumR χ t T f := by
  rw [GlobalTheory.ExplicitFormulaRight.zsumR_eq, GlobalTheory.ExplicitFormulaRight.zsumR_eq, Finset.mul_sum]
  exact Finset.sum_congr rfl fun ρ _ => by ring

theorem zsumR_congr {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (t T : ℝ) {f g : ℂ → ℝ}
    (h : ∀ ρ ∈ zerosIn χ t T, f ρ = g ρ) : zsumR χ t T f = zsumR χ t T g := by
  rw [GlobalTheory.ExplicitFormulaRight.zsumR_eq, GlobalTheory.ExplicitFormulaRight.zsumR_eq]
  refine Finset.sum_congr rfl fun ρ hρ => ?_
  rw [h ρ ((GlobalTheory.ExplicitFormulaRight.zfin χ t T).mem_toFinset.1 hρ)]

/-- **The zero sum under GRH**: `|Σ_{|γ| ≤ T} u^ρ/ρ| ≤ √u Σ_{|γ| ≤ T} 1/|ρ|`. -/
theorem norm_zsum_grh {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hG : GRHChi χ) (u T : ℝ) (hu : 0 < u) :
    ‖zsum χ 0 T (fun ρ => (u : ℂ) ^ ρ / ρ)‖ ≤ Real.sqrt u * zsumR χ 0 T (fun ρ => 1 / ‖ρ‖) := by
  refine (norm_zsum_le χ 0 T _).trans (le_of_eq ?_)
  rw [← zsumR_mul_const]
  refine zsumR_congr χ 0 T fun ρ hρ => ?_
  obtain ⟨h0, h1, _, hz⟩ := hρ
  have hre := hG ρ h0 h1 hz
  rw [norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hu, hre, Real.sqrt_eq_rpow]
  ring

/-- **GRH gives `ψ₀(χ, u) = O(√u log² u)`**: for every primitive `χ` mod `q` satisfying GRH and every `u ≥ 2`,
`|ψ₀(χ, u)| ≤ C (√u (q² log²(3q) + log²(qu)) + log²(qu²) + log(qu) + q² log²(3q))`, from the outside tree's explicit formula
at height `T = u` and its bound on `Σ 1/|ρ|`. On the deep RH route: the bound GRH gives, one `log u` above deep RH's
`PsiLittleO`. -/
theorem psi_grh_bound : ∃ C : ℝ, ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive → GRHChi χ →
    ∀ u : ℝ, 2 ≤ u → ‖Formalism.MainNotions.GlobalTheoryTheory.psi0 χ u‖ ≤
      C * (Real.sqrt u * ((q : ℝ) ^ 2 * Real.log (3 * q) ^ 2 + Real.log (q * u) ^ 2) + Real.log (q * u * u) ^ 2 +
        Real.log (q * u) + (q : ℝ) ^ 2 * Real.log (3 * q) ^ 2) := by
  obtain ⟨C₁, h₁⟩ := GlobalTheory.ExplicitFormulaClosed.explicit_formula_closed
  obtain ⟨C₂, hC₂, h₂⟩ := GlobalTheory.ExplicitFormulaRight.recip_bound
  refine ⟨|C₁| * (1 + C₂) + C₂ + 1, fun q _ χ hχ hG u hu => ?_⟩
  have hu0 : 0 < u := by linarith
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  obtain ⟨r1, rT⟩ := h₂ q χ hχ u hu
  have e := h₁ q χ hχ u u hu le_rfl
  have hz := norm_zsum_grh χ hG u u hu0
  have hR1 : 0 ≤ zsumR χ 0 1 (fun ρ => 1 / ‖ρ‖) := by
    rw [GlobalTheory.ExplicitFormulaRight.zsumR_eq]; exact Finset.sum_nonneg fun ρ _ => by positivity
  have hdiv : u * Real.log (q * u * u) ^ 2 / u = Real.log (q * u * u) ^ 2 := by field_simp
  rw [hdiv] at e
  generalize Formalism.MainNotions.GlobalTheoryTheory.psi0 χ u = P at e ⊢
  generalize zsum χ 0 u (fun ρ => (u : ℂ) ^ ρ / ρ) = Z at e hz
  generalize zsumR χ 0 1 (fun ρ => 1 / ‖ρ‖) = R1 at e r1 hR1
  generalize zsumR χ 0 u (fun ρ => 1 / ‖ρ‖) = RT at hz rT
  generalize hA : Real.log (q * u * u) ^ 2 = A at e ⊢
  generalize hL : Real.log (q * u) ^ 2 = L2 at rT ⊢
  generalize hB : Real.log (q * u) = B at e ⊢
  generalize hQ' : (q : ℝ) ^ 2 * Real.log (3 * q) ^ 2 = Q at r1 rT ⊢
  have hA0 : 0 ≤ A := hA ▸ sq_nonneg _
  have hB0 : 0 ≤ B := hB ▸ Real.log_nonneg (by nlinarith)
  have hQ : 0 ≤ Q := hQ' ▸ by positivity
  have hL2 : 0 ≤ L2 := hL ▸ sq_nonneg _
  have hs : 0 ≤ Real.sqrt u := Real.sqrt_nonneg u
  have hC1 : 0 ≤ |C₁| := abs_nonneg _
  have hPZ : ‖P‖ ≤ ‖P + Z‖ + ‖Z‖ := by
    have := norm_sub_le (P + Z) Z; simpa using this
  have h1 : ‖P + Z‖ ≤ |C₁| * (A + B + C₂ * Q) := by
    refine e.trans ?_
    calc C₁ * (A + B + R1) ≤ |C₁| * (A + B + R1) := mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
      _ ≤ |C₁| * (A + B + C₂ * Q) := mul_le_mul_of_nonneg_left (by linarith) hC1
  have h2 : ‖Z‖ ≤ Real.sqrt u * (C₂ * Q + C₂ * L2) := hz.trans (mul_le_mul_of_nonneg_left rT hs)
  calc ‖P‖ ≤ |C₁| * (A + B + C₂ * Q) + Real.sqrt u * (C₂ * Q + C₂ * L2) := hPZ.trans (add_le_add h1 h2)
    _ ≤ (|C₁| * (1 + C₂) + C₂ + 1) * (Real.sqrt u * (Q + L2) + A + B + Q) := by
      nlinarith [mul_nonneg hs hQ, mul_nonneg hs hL2, mul_nonneg hC1 hQ, mul_nonneg hC1 hA0, mul_nonneg hC1 hB0,
        mul_nonneg (mul_nonneg hC1 hC₂.le) hA0, mul_nonneg (mul_nonneg hC1 hC₂.le) hB0,
        mul_nonneg (mul_nonneg hC1 hC₂.le) (mul_nonneg hs hQ), mul_nonneg (mul_nonneg hC1 hC₂.le) (mul_nonneg hs hL2),
        mul_nonneg hC1 (mul_nonneg hs hQ), mul_nonneg hC1 (mul_nonneg hs hL2), mul_nonneg hC₂.le hA0,
        mul_nonneg hC₂.le hB0, mul_nonneg hC₂.le hQ]

end RH.ExplicitPull
