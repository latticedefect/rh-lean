import Mathlib.NumberTheory.JacobiSum.Basic
import OAI.NumberTheory.DirichletL.TraceCharacter

/-!
# The chapter 9 CM motive is the cube of OpenAI's Gauss sum (fit test, 2026-10-20)

Thesis chapter 9 (§ on the C2 cubic fourfold) puts the Ω-motive on the CM newform
`f(ψ²_27) ∈ S_3(Γ0(27))`, with CM by `ℚ(√-3)`, OpenAI's field. Here `ψ_27` is the Hecke
character of the Fermat cubic `X³ + Y³ = Z³` (curve 27a). At a split prime its
Frobenius is a Jacobi sum `J(χ,χ)` of the cubic residue character `χ`. That is classical
(Ireland–Rosen §8.3, Weil 1952) and is not proved here. Chapter 11's Ihara quadratic
`q u² − λ u + 1` is that motive's local Hasse–Weil factor.

This file checks how far the motive reaches into OpenAI's probe:

* `gauss_cube`: the cube of a cubic Gauss sum is `#F · J(χ,χ)` (Mathlib's
  `gaussSum_pow_eq_prod_jacobiSum` at order 3). So the motive's Frobenius is
  `g³ / #F`, and the Ω-motive's is `J² = g⁶ / #F²` (`omega_frobenius`).
* `openai_gaussScalar_cube`: the same statement for OpenAI's own `gaussScalar` at a
  prime modulus.
* `jacobi_norm_sq`, `localFactor_*`, `ihara_discriminant_nonpos`: per-prime RH for the
  motive, with roots on `|u| = 1/√N`. It follows from OpenAI's Gauss norm, so chapter
  11's Deligne hypothesis is not needed at this level.
* `gauss_cube_mulShift`, `gauss_mulShift_ne`: **the motive forgets the frequency.**
  Shifting the additive character by a unit `a` moves OpenAI's Gauss sum by the phase
  `χ(a)⁻¹`, which is the phase the probe rows and the sixth-power amplification are
  built on. The cube does not move.

What this means for the gap: the motive carries one prime at a time, plus the cube of
the Gauss angle. The probe needs cancellation across many primes of the cube root,
which is the metaplectic part behind OpenAI's `κ` bias. The cube map erases that part.
Also, OpenAI's `Character` family has finite order and is trivial on units, while
`ψ_27` has infinity type, so `L(ψ_27, s)` is not one of OpenAI's L-functions. Its zeros
are a separate open problem of the same strength.
-/

namespace OAI.Bridge.MotiveLocal

open Finset

section FiniteField

variable {F : Type*} [Fintype F] [Field F]

/-- Gauss sums of a nontrivial character on a finite field have `‖g‖² = #F`. -/
theorem gauss_norm_sq {χ : MulChar F ℂ} (hχ : χ ≠ 1) {ψ : AddChar F ℂ}
    (hψ : ψ.IsPrimitive) : ‖gaussSum χ ψ‖ ^ 2 = (Fintype.card F : ℝ) := by
  have h := gaussSum_mul_gaussSum_eq_card hχ hψ
  rw [← star_gaussSum_eq] at h
  have h' : ((‖gaussSum χ ψ‖ ^ 2 : ℝ) : ℂ) = (Fintype.card F : ℂ) := by
    rw [Complex.sq_norm, Complex.normSq_eq_conj_mul_self, mul_comm]
    exact h
  exact_mod_cast h'

theorem gauss_ne_zero {χ : MulChar F ℂ} (hχ : χ ≠ 1) {ψ : AddChar F ℂ}
    (hψ : ψ.IsPrimitive) : gaussSum χ ψ ≠ 0 := by
  intro h0
  have := gauss_norm_sq hχ hψ
  rw [h0, norm_zero] at this
  have hpos : (0 : ℝ) < Fintype.card F := Nat.cast_pos.mpr Fintype.card_pos
  norm_num at this
  linarith

omit [Fintype F] in
theorem orderOf_cubic {χ : MulChar F ℂ} (h3 : χ ^ 3 = 1) (h1 : χ ≠ 1) :
    orderOf χ = 3 :=
  orderOf_eq_prime h3 h1

omit [Fintype F] in
theorem cubic_neg_one {χ : MulChar F ℂ} (h3 : χ ^ 3 = 1) : χ (-1) = 1 :=
  MulChar.val_neg_one_eq_one_of_odd_order (by decide) h3

/-- **Gauss cubed is `#F` times Jacobi.** `g(χ)³ = #F · J(χ,χ)` for a cubic character.
`J(χ,χ)` is the Frobenius of the CM motive of conductor 27. -/
theorem gauss_cube {χ : MulChar F ℂ} (h3 : χ ^ 3 = 1) (h1 : χ ≠ 1) {ψ : AddChar F ℂ}
    (hψ : ψ.IsPrimitive) :
    gaussSum χ ψ ^ 3 = (Fintype.card F : ℂ) * jacobiSum χ χ := by
  have ho := orderOf_cubic h3 h1
  have key := gaussSum_pow_eq_prod_jacobiSum (χ := χ) (ψ := ψ) (by rw [ho]; norm_num) hψ
  rw [ho, cubic_neg_one h3, one_mul] at key
  rw [key]
  simp

/-- The motive's Frobenius has `‖J‖² = #F`: weight one, roots on the critical circle. -/
theorem jacobi_norm_sq {χ : MulChar F ℂ} (h3 : χ ^ 3 = 1) (h1 : χ ≠ 1) {ψ : AddChar F ℂ}
    (hψ : ψ.IsPrimitive) : ‖jacobiSum χ χ‖ ^ 2 = (Fintype.card F : ℝ) := by
  have hg := gauss_norm_sq h1 hψ
  have hc := congrArg (fun z : ℂ => ‖z‖ ^ 2) (gauss_cube h3 h1 hψ)
  simp only [norm_pow, norm_mul, Complex.norm_natCast] at hc
  set q : ℝ := (Fintype.card F : ℝ)
  have hq : 0 < q := Nat.cast_pos.mpr Fintype.card_pos
  have h6 : (‖gaussSum χ ψ‖ ^ 3) ^ 2 = q ^ 3 := by
    rw [← pow_mul, show 3 * 2 = 2 * 3 from rfl, pow_mul, hg]
  rw [h6, mul_pow] at hc
  have : q ^ 2 * q = q ^ 2 * ‖jacobiSum χ χ‖ ^ 2 := by rw [← hc]; ring
  exact (mul_left_cancel₀ (pow_ne_zero 2 hq.ne') this).symm

/-- The Ω-motive `f(ψ²_27)`: its Frobenius `J²` is the sixth power of the Gauss sum
over `#F²`. -/
theorem omega_frobenius {χ : MulChar F ℂ} (h3 : χ ^ 3 = 1) (h1 : χ ≠ 1) {ψ : AddChar F ℂ}
    (hψ : ψ.IsPrimitive) :
    jacobiSum χ χ ^ 2 = gaussSum χ ψ ^ 6 / (Fintype.card F : ℂ) ^ 2 := by
  have hq : (Fintype.card F : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [show gaussSum χ ψ ^ 6 = (gaussSum χ ψ ^ 3) ^ 2 by ring, gauss_cube h3 h1 hψ]
  field_simp

/-- **The motive forgets the frequency.** The cube does not see the shift `ψ ↦ ψ(a ·)`. -/
theorem gauss_cube_mulShift {χ : MulChar F ℂ} (h3 : χ ^ 3 = 1) (ψ : AddChar F ℂ) (a : Fˣ) :
    gaussSum χ (ψ.mulShift a) ^ 3 = gaussSum χ ψ ^ 3 := by
  have h : (χ⁻¹ (a : F)) ^ 3 = 1 := by
    rw [← MulChar.pow_apply' _ (by norm_num), inv_pow, h3, inv_one, MulChar.one_apply_coe]
  rw [gaussSum_mulShift_eq, mul_pow, h, one_mul]

/-- The Gauss sum itself does see the shift whenever `χ(a) ≠ 1`. -/
theorem gauss_mulShift_ne {χ : MulChar F ℂ} (h1 : χ ≠ 1) {ψ : AddChar F ℂ}
    (hψ : ψ.IsPrimitive) (a : Fˣ) (ha : χ (a : F) ≠ 1) :
    gaussSum χ (ψ.mulShift a) ≠ gaussSum χ ψ := by
  intro heq
  rw [gaussSum_mulShift_eq, MulChar.inv_apply_eq_inv'] at heq
  have hg := gauss_ne_zero h1 hψ
  have hu : (χ (a : F))⁻¹ = 1 := by
    have := mul_right_cancel₀ hg (heq.trans (one_mul _).symm)
    exact this
  exact ha (inv_eq_one.mp hu)

end FiniteField

section LocalFactor

/-- The local Hasse–Weil factor of a Frobenius `G` of norm² `N`:
`1 − (G + Ḡ) u + N u²`. This is chapter 11's Ihara quadratic with `q = N`, `λ = 2 Re G`. -/
noncomputable def localFactor (G u : ℂ) : ℂ :=
  1 - (G + star G) * u + ((‖G‖ ^ 2 : ℝ) : ℂ) * u ^ 2

theorem localFactor_eq (G u : ℂ) : localFactor G u = (1 - G * u) * (1 - star G * u) := by
  have hG : G * star G = ((‖G‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.sq_norm, Complex.normSq_eq_conj_mul_self, mul_comm]; rfl
  unfold localFactor
  rw [← hG]; ring

/-- Ramanujan for the motive: the Ihara discriminant `(2 Re G)² − 4‖G‖²` is `≤ 0`. -/
theorem ihara_discriminant_nonpos (G : ℂ) : (2 * G.re) ^ 2 - 4 * ‖G‖ ^ 2 ≤ 0 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  nlinarith [sq_nonneg G.im]

/-- No zero inside the circle `‖u‖ < 1/‖G‖`. -/
theorem localFactor_ne_zero (G u : ℂ) (hu : ‖G‖ * ‖u‖ < 1) : localFactor G u ≠ 0 := by
  rw [localFactor_eq]
  refine mul_ne_zero ?_ ?_
  · intro h
    have : G * u = 1 := by linear_combination -h
    have := congrArg norm this
    rw [norm_mul, norm_one] at this
    linarith
  · intro h
    have : star G * u = 1 := by linear_combination -h
    have := congrArg norm this
    rw [norm_mul, norm_one, norm_star] at this
    linarith

/-- Every zero is on the circle `‖u‖ = 1/‖G‖`. -/
theorem localFactor_root_norm (G u : ℂ) (h : localFactor G u = 0) : ‖G‖ * ‖u‖ = 1 := by
  rw [localFactor_eq] at h
  rcases mul_eq_zero.mp h with h | h
  · have : G * u = 1 := by linear_combination -h
    simpa [norm_mul] using congrArg norm this
  · have : star G * u = 1 := by linear_combination -h
    simpa [norm_mul, norm_star] using congrArg norm this

/-- Per-prime RH for the conductor-27 motive, from OpenAI's Gauss norm: every zero of
`1 − (J + J̄) u + #F u²` has `‖u‖ = 1/√#F`. -/
theorem motive_roots_on_circle {F : Type*} [Fintype F] [Field F] {χ : MulChar F ℂ}
    (h3 : χ ^ 3 = 1) (h1 : χ ≠ 1) {ψ : AddChar F ℂ} (hψ : ψ.IsPrimitive) (u : ℂ)
    (h : localFactor (jacobiSum χ χ) u = 0) :
    ‖u‖ = 1 / Real.sqrt (Fintype.card F) := by
  have hr := localFactor_root_norm _ u h
  have hJ : ‖jacobiSum χ χ‖ = Real.sqrt (Fintype.card F) := by
    rw [← jacobi_norm_sq h3 h1 hψ, Real.sqrt_sq (norm_nonneg _)]
  rw [hJ] at hr
  have hs : 0 < Real.sqrt (Fintype.card F) :=
    Real.sqrt_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  field_simp
  linarith

end LocalFactor

section OpenAI

open SevenEighths.TraceCharacter ActualEisensteinCubic

/-- **On OpenAI's own Gauss sum.** At a prime modulus `c`, a cubic character's
`gaussScalar` cubed is `N(c)` times the Jacobi sum, which is the Frobenius of the conductor-27
motive. -/
theorem openai_gaussScalar_cube (c : SevenEighths.TraceCharacter.O) [NeZero c]
    [(Ideal.span {c}).IsMaximal] (χ : MulChar (SevenEighths.TraceCharacter.O ⧸ Ideal.span {c}) ℂ)
    (h3 : χ ^ 3 = 1) (h1 : χ ≠ 1) :
    letI : Field (SevenEighths.TraceCharacter.O ⧸ Ideal.span {c}) :=
      Ideal.Quotient.field (Ideal.span {c})
    letI : Fintype (SevenEighths.TraceCharacter.O ⧸ Ideal.span {c}) := Fintype.ofFinite _
    gaussScalar c χ ^ 3 =
      (Ideal.absNorm (Ideal.span {c}) : ℂ) * jacobiSum χ χ := by
  let : Field (SevenEighths.TraceCharacter.O ⧸ Ideal.span {c}) :=
    Ideal.Quotient.field (Ideal.span {c})
  let : Fintype (SevenEighths.TraceCharacter.O ⧸ Ideal.span {c}) := Fintype.ofFinite _
  have hcard : Fintype.card (SevenEighths.TraceCharacter.O ⧸ Ideal.span {c}) =
      Ideal.absNorm (Ideal.span {c}) := by
    simp only [Ideal.absNorm_apply, Submodule.cardQuot_apply, Nat.card_eq_fintype_card]
  rw [← hcard]
  exact gauss_cube h3 h1 (traceCharacter_isPrimitive c (NeZero.ne c))

end OpenAI

end OAI.Bridge.MotiveLocal

#print axioms OAI.Bridge.MotiveLocal.gauss_cube
#print axioms OAI.Bridge.MotiveLocal.openai_gaussScalar_cube
#print axioms OAI.Bridge.MotiveLocal.motive_roots_on_circle
#print axioms OAI.Bridge.MotiveLocal.gauss_mulShift_ne
#print axioms OAI.Bridge.MotiveLocal.omega_frobenius
