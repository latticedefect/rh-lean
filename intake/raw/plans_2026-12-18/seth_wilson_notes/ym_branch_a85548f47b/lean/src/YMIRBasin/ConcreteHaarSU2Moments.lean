import YMIRBasin.ConcreteHaarSU2

/-!
# Concrete `SU(2)` Haar measure, part 2: second moments and character orthogonality

TASK-011 Stage 1 (seam `O-IR`) on `StatementsV3.sunHaar 2`, from invariance only (no Weyl
integration formula):

* `integral_normSq_entry_zero_one`: `∫ |U₁₂|² = ∫ |U₁₁|²` (right translation by `J`);
  with `|U₁₁|² + |U₁₂|² = 1`, `integral_normSq_entry`: `∫ |U_ij|² = 1/2` for all `i, j`.
* `integral_entry_mul_conj_entry`: `∫ U_ij · conj U_kl = δ_ik δ_jl / 2` (left / right
  translation by `D = diag(i, -i)` flips the sign off the diagonal); in particular
  `integral_u11_mul_conj_u22`: `∫ U₁₁ · conj U₂₂ = 0`.
* `integral_trace_sq`, `integral_normSq_trace`, `integral_re_trace_sq`:
  `∫ (tr U)² = ∫ |tr U|² = ∫ (Re tr U)² = 1`, together with `integral_trace = 0` (part 1).
  This is orthonormality of the characters `χ₀ = 1` and `χ₁ = tr` (fundamental representation).

**What these identities feed.** With `S_W = β Σ_p (1 - ½ Re tr U_p)` (`wilsonAction`,
`localWilsonDensity`, `Statements.lean:264`, `:270`) the Gibbs weight is, up to a constant,
`∏_p e^{(β/2) Re tr U_p}`. The strong-coupling character expansion writes each factor as
`c₀(β) (1 + Σ_{r ≠ 0} d_r (c_r(β)/c₀(β)) χ_r(U_p))`, `r = 1` the fundamental representation,
with `c₁(β)/c₀(β) = O(β)` (not formalized here). Expanding the product over plaquettes gives
products of characters of plaquette holonomies, and the links are independent under
`latticeHaar`. A link carried by exactly one fundamental factor integrates to `0`
(`integral_entry`); a link carried by two is governed by `integral_entry_mul_conj_entry`. So only
plaquette sets in which every link is shared survive (closed surfaces), and a connected
plaquette–plaquette correlation at distance `d` is carried by surfaces of at least `d`
plaquettes, each costing `O(β)`: exponential decay at small `β`. Stage 2 must make this uniform
in the volume `L` (a polymer expansion with a convergence criterion). None of that is proved here.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace YMIRBasin.ConcreteHaar

open StatementsV3 MeasureTheory ComplexConjugate

/-! ## 1. Integrability of continuous functions on compact `SU(N)` -/

theorem continuous_entry {N : ℕ} (i j : Fin N) :
    Continuous (fun U : SUN N => (U : Matrix (Fin N) (Fin N) ℂ) i j) :=
  continuous_subtype_val.matrix_elem i j

theorem integrable_of_continuous {N : ℕ} {E : Type*} [NormedAddCommGroup E] {f : SUN N → E}
    (hf : Continuous f) : Integrable f (sunHaar N) :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-! ## 2. `∫ |U_ij|² = 1/2` -/

theorem coe_mul_jSU2_zero_zero (U : SUN 2) :
    ((U * jSU2 : SUN 2) : Matrix (Fin 2) (Fin 2) ℂ) 0 0 =
      -(U : Matrix (Fin 2) (Fin 2) ℂ) 0 1 := by
  simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- `∫ |U₁₂|² = ∫ |U₁₁|²`, by right translation with `J`. -/
theorem integral_normSq_entry_zero_one :
    ∫ U, Complex.normSq ((U : Matrix (Fin 2) (Fin 2) ℂ) 0 1) ∂(sunHaar 2) =
      ∫ U, Complex.normSq ((U : Matrix (Fin 2) (Fin 2) ℂ) 0 0) ∂(sunHaar 2) := by
  have h := integral_mul_right_eq_self (μ := sunHaar 2)
    (fun U : SUN 2 => Complex.normSq ((U : Matrix (Fin 2) (Fin 2) ℂ) 0 0)) jSU2
  simp only [coe_mul_jSU2_zero_zero, Complex.normSq_neg] at h
  exact h

/-- `|U₁₁|² + |U₁₂|² = 1`. -/
theorem normSq_row (U : SUN 2) :
    Complex.normSq ((U : Matrix (Fin 2) (Fin 2) ℂ) 0 0) +
      Complex.normSq ((U : Matrix (Fin 2) (Fin 2) ℂ) 0 1) = 1 := by
  rw [entry_zero_one, Complex.normSq_neg, Complex.normSq_conj]
  exact normSq_col U

theorem integral_normSq_entry_zero_zero :
    ∫ U, Complex.normSq ((U : Matrix (Fin 2) (Fin 2) ℂ) 0 0) ∂(sunHaar 2) = 1 / 2 := by
  have hsum : ∫ U, (Complex.normSq ((U : Matrix (Fin 2) (Fin 2) ℂ) 0 0) +
      Complex.normSq ((U : Matrix (Fin 2) (Fin 2) ℂ) 0 1)) ∂(sunHaar 2) = 1 := by
    simp_rw [normSq_row]
    simp
  have h0 : Integrable (fun U : SUN 2 => Complex.normSq ((U : Matrix (Fin 2) (Fin 2) ℂ) 0 0))
      (sunHaar 2) :=
    integrable_of_continuous (Complex.continuous_normSq.comp (continuous_entry 0 0))
  have h1 : Integrable (fun U : SUN 2 => Complex.normSq ((U : Matrix (Fin 2) (Fin 2) ℂ) 0 1))
      (sunHaar 2) :=
    integrable_of_continuous (Complex.continuous_normSq.comp (continuous_entry 0 1))
  rw [integral_add h0 h1, integral_normSq_entry_zero_one] at hsum
  linarith

/-- `∫ |U_ij|² d(sunHaar 2) = 1/2` for every entry. -/
theorem integral_normSq_entry (i j : Fin 2) :
    ∫ U, Complex.normSq ((U : Matrix (Fin 2) (Fin 2) ℂ) i j) ∂(sunHaar 2) = 1 / 2 := by
  revert i j
  simp only [Fin.forall_fin_two]
  refine ⟨⟨integral_normSq_entry_zero_zero, ?_⟩, ?_, ?_⟩
  · rw [integral_normSq_entry_zero_one, integral_normSq_entry_zero_zero]
  · have e : ∀ U : SUN 2, Complex.normSq ((U : Matrix (Fin 2) (Fin 2) ℂ) 1 0) =
        Complex.normSq ((U : Matrix (Fin 2) (Fin 2) ℂ) 0 1) := fun U => by
      rw [entry_zero_one, Complex.normSq_neg, Complex.normSq_conj]
    simp_rw [e]
    rw [integral_normSq_entry_zero_one, integral_normSq_entry_zero_zero]
  · simp_rw [entry_one_one, Complex.normSq_conj]
    exact integral_normSq_entry_zero_zero

/-! ## 3. Orthogonality `∫ U_ij conj U_kl = δ_ik δ_jl / 2` -/

/-- The diagonal of `D = diag(i, -i)`. -/
def dDiag : Fin 2 → ℂ := ![Complex.I, -Complex.I]

theorem coe_dSU2_mul_apply (U : SUN 2) (i j : Fin 2) :
    ((dSU2 * U : SUN 2) : Matrix (Fin 2) (Fin 2) ℂ) i j =
      dDiag i * (U : Matrix (Fin 2) (Fin 2) ℂ) i j := by
  revert i
  simp only [Fin.forall_fin_two]
  constructor <;> simp [Matrix.mul_apply, Fin.sum_univ_two, dDiag]

theorem coe_mul_dSU2_apply (U : SUN 2) (i j : Fin 2) :
    ((U * dSU2 : SUN 2) : Matrix (Fin 2) (Fin 2) ℂ) i j =
      (U : Matrix (Fin 2) (Fin 2) ℂ) i j * dDiag j := by
  revert j
  simp only [Fin.forall_fin_two]
  constructor <;> simp [Matrix.mul_apply, Fin.sum_univ_two, dDiag]

theorem dDiag_mul_conj_of_ne (i k : Fin 2) (h : i ≠ k) : dDiag i * conj (dDiag k) = -1 := by
  revert i k
  simp only [Fin.forall_fin_two]
  simp [dDiag]

theorem integral_entry_mul_conj_entry_of_row_ne {i k : Fin 2} (h : i ≠ k) (j l : Fin 2) :
    ∫ U, (U : Matrix (Fin 2) (Fin 2) ℂ) i j * conj ((U : Matrix (Fin 2) (Fin 2) ℂ) k l)
      ∂(sunHaar 2) = 0 :=
  integral_eq_zero_of_left_mul dSU2 (-1) (by norm_num) fun U => by
    rw [coe_dSU2_mul_apply, coe_dSU2_mul_apply, map_mul, ← dDiag_mul_conj_of_ne i k h]
    ring

theorem integral_entry_mul_conj_entry_of_col_ne {j l : Fin 2} (h : j ≠ l) (i k : Fin 2) :
    ∫ U, (U : Matrix (Fin 2) (Fin 2) ℂ) i j * conj ((U : Matrix (Fin 2) (Fin 2) ℂ) k l)
      ∂(sunHaar 2) = 0 :=
  integral_eq_zero_of_right_mul dSU2 (-1) (by norm_num) fun U => by
    rw [coe_mul_dSU2_apply, coe_mul_dSU2_apply, map_mul, ← dDiag_mul_conj_of_ne j l h]
    ring

theorem integral_entry_mul_conj_entry_self (i j : Fin 2) :
    ∫ U, (U : Matrix (Fin 2) (Fin 2) ℂ) i j * conj ((U : Matrix (Fin 2) (Fin 2) ℂ) i j)
      ∂(sunHaar 2) = 1 / 2 := by
  simp_rw [Complex.mul_conj]
  rw [integral_complex_ofReal, integral_normSq_entry]
  norm_num

/-- Schur orthogonality for the fundamental representation of `SU(2)`:
`∫ U_ij · conj U_kl d(sunHaar 2) = δ_ik δ_jl / 2`. -/
theorem integral_entry_mul_conj_entry (i j k l : Fin 2) :
    ∫ U, (U : Matrix (Fin 2) (Fin 2) ℂ) i j * conj ((U : Matrix (Fin 2) (Fin 2) ℂ) k l)
      ∂(sunHaar 2) = if i = k ∧ j = l then 1 / 2 else 0 := by
  by_cases hik : i = k
  · by_cases hjl : j = l
    · subst hik hjl
      rw [if_pos ⟨rfl, rfl⟩]
      exact integral_entry_mul_conj_entry_self i j
    · rw [if_neg fun h => hjl h.2]
      exact integral_entry_mul_conj_entry_of_col_ne hjl i k
  · rw [if_neg fun h => hik h.1]
    exact integral_entry_mul_conj_entry_of_row_ne hik j l

/-- `∫ U₁₁ · conj U₂₂ d(sunHaar 2) = 0` (left translation by `D` flips its sign). -/
theorem integral_u11_mul_conj_u22 :
    ∫ U, (U : Matrix (Fin 2) (Fin 2) ℂ) 0 0 * conj ((U : Matrix (Fin 2) (Fin 2) ℂ) 1 1)
      ∂(sunHaar 2) = 0 :=
  integral_entry_mul_conj_entry_of_row_ne (by decide) 0 1

/-! ## 4. `∫ (tr U)² = ∫ |tr U|² = 1` -/

/-- `∫ U₁₁² = 0`, since `U₁₁ · conj U₂₂ = U₁₁²`. -/
theorem integral_entry_sq :
    ∫ U, (U : Matrix (Fin 2) (Fin 2) ℂ) 0 0 ^ 2 ∂(sunHaar 2) = 0 := by
  have e : ∀ U : SUN 2, (U : Matrix (Fin 2) (Fin 2) ℂ) 0 0 ^ 2 =
      (U : Matrix (Fin 2) (Fin 2) ℂ) 0 0 * conj ((U : Matrix (Fin 2) (Fin 2) ℂ) 1 1) :=
    fun U => by rw [entry_one_one, Complex.conj_conj, sq]
  simp_rw [e]
  exact integral_u11_mul_conj_u22

theorem integral_trace_sq :
    ∫ U, Matrix.trace (U : Matrix (Fin 2) (Fin 2) ℂ) ^ 2 ∂(sunHaar 2) = 1 := by
  have hc : Continuous (fun U : SUN 2 => (U : Matrix (Fin 2) (Fin 2) ℂ) 0 0) :=
    continuous_entry 0 0
  have e : ∀ U : SUN 2, Matrix.trace (U : Matrix (Fin 2) (Fin 2) ℂ) ^ 2 =
      ((U : Matrix (Fin 2) (Fin 2) ℂ) 0 0 ^ 2 + 2 * ((U : Matrix (Fin 2) (Fin 2) ℂ) 0 0 *
        conj ((U : Matrix (Fin 2) (Fin 2) ℂ) 0 0))) +
        conj ((U : Matrix (Fin 2) (Fin 2) ℂ) 0 0 ^ 2) := fun U => by
    rw [Matrix.trace_fin_two, entry_one_one, map_pow]
    ring
  have hA : Integrable (fun U : SUN 2 => (U : Matrix (Fin 2) (Fin 2) ℂ) 0 0 ^ 2) (sunHaar 2) :=
    integrable_of_continuous (hc.pow 2)
  have hB : Integrable (fun U : SUN 2 => (2 : ℂ) * ((U : Matrix (Fin 2) (Fin 2) ℂ) 0 0 *
      conj ((U : Matrix (Fin 2) (Fin 2) ℂ) 0 0))) (sunHaar 2) :=
    integrable_of_continuous (continuous_const.mul (hc.mul (Complex.continuous_conj.comp hc)))
  have hC : Integrable (fun U : SUN 2 => conj ((U : Matrix (Fin 2) (Fin 2) ℂ) 0 0 ^ 2))
      (sunHaar 2) := integrable_of_continuous (Complex.continuous_conj.comp (hc.pow 2))
  have hAB : Integrable (fun U : SUN 2 => (U : Matrix (Fin 2) (Fin 2) ℂ) 0 0 ^ 2 +
      2 * ((U : Matrix (Fin 2) (Fin 2) ℂ) 0 0 * conj ((U : Matrix (Fin 2) (Fin 2) ℂ) 0 0)))
      (sunHaar 2) := hA.add hB
  simp_rw [e]
  rw [integral_add hAB hC, integral_add hA hB, integral_const_mul, integral_conj,
    integral_entry_sq, integral_entry_mul_conj_entry_self]
  norm_num

theorem integral_re_trace_sq :
    ∫ U, (Matrix.trace (U : Matrix (Fin 2) (Fin 2) ℂ)).re ^ 2 ∂(sunHaar 2) = 1 := by
  have h : ∀ U : SUN 2, (((Matrix.trace (U : Matrix (Fin 2) (Fin 2) ℂ)).re ^ 2 : ℝ) : ℂ) =
      Matrix.trace (U : Matrix (Fin 2) (Fin 2) ℂ) ^ 2 := fun U => by
    rw [Complex.ofReal_pow, ← trace_eq_ofReal_re]
  have h2 : ((∫ U, (Matrix.trace (U : Matrix (Fin 2) (Fin 2) ℂ)).re ^ 2 ∂(sunHaar 2) : ℝ) : ℂ)
      = 1 := by
    rw [← integral_complex_ofReal]
    simp_rw [h]
    exact integral_trace_sq
  exact_mod_cast h2

theorem integral_normSq_trace :
    ∫ U, Complex.normSq (Matrix.trace (U : Matrix (Fin 2) (Fin 2) ℂ)) ∂(sunHaar 2) = 1 := by
  simp_rw [Complex.normSq_apply, im_trace, mul_zero, add_zero, ← sq]
  exact integral_re_trace_sq

end YMIRBasin.ConcreteHaar
