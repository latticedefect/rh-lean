import Mathlib
import Definitions.Def_RH_Triangle_HornWick
import Definitions.Def_U63_DedekindGaussian
import Definitions.Def_U63_EisensteinChain
import Vendor.Whole.Nov16.QiCriterion
import Vendor.Whole.Nov16.ECriterion
import Theorems.Thm_RH_Plans_DedekindGaussian_riemannHypothesis_of_dedekindGaussian_ne_zero

/-!
# The square and the hexagonal lattice together: the mode count of order 12

The square lattice counts with the character `χ₋₄` and the hexagonal lattice with `χ₋₃`. Their product is the character
of period 12 (`chi4_mul_chi3`), and the mode count of the two lattices together is the convolution
`1 * χ₋₄ * χ₋₃ * χ₁₂` (`modes12`): the square lattice's count convolved with its own twist by the hexagonal character
(`modes12_eq_sq_twist`), and the same with the two lattices exchanged (`modes12_eq_hex_twist`). On the ladder the order
12 has the value `2 + √3`, a unit whose conjugate adds to it to give 4, the ladder's edge.

As functions of `s` the count is `Z12 = ζ · L(χ₋₄) · L(χ₋₃) · L(χ₁₂)`.

Doors: `riemannHypothesis_of_Z12_ne_zero` (a zero of `ζ` is a zero of `Z12`: a zero-free `Z12` on `Re s > ½` gives the
Riemann hypothesis, through the sealed door of `ζ · L(χ₋₄)`), and `Z12_ne_zero_iff_interaction` (if the Weil forms of
the two lattices are non-negative on pole-free windows at every level, then on `Re s > ½` the count `Z12` vanishes
exactly where the interaction factor `L(χ₁₂)` does; from the two sealed criteria).

The open inputs are the positivity of the two lattices' forms at every level. The equality of the Dirichlet character
`chi12C` with the coefficient function `chi12` is not proved here.
-/

namespace RH.TwelveFold

open RH.HornWick.Cusp RH.Plans.DedekindGaussian RH.EisChain

/-! ## The character of period 12 and the ladder value of order 12 -/

/-- The real character of period 12: `+1` at 1 and 11, `−1` at 5 and 7, zero otherwise. -/
def chi12 (n : ℕ) : ℝ := if n % 12 = 1 ∨ n % 12 = 11 then 1 else if n % 12 = 5 ∨ n % 12 = 7 then -1 else 0

/-- The square lattice's character times the hexagonal lattice's character is the character of period 12: the
interaction of the two lattices has its own character. -/
theorem chi4_mul_chi3 (n : ℕ) : chi4 n * chi3 n = chi12 n := by
  unfold chi4 chi3 chi12
  rw [ZMod.χ₄_nat_eq_if_mod_four]
  have h := Nat.mod_lt n (show 12 > 0 by norm_num)
  have h4 : n % 4 = (n % 12) % 4 := by omega
  have h3 : n % 3 = (n % 12) % 3 := by omega
  have h2 : n % 2 = (n % 12) % 2 := by omega
  rw [h4, h3, h2]
  generalize n % 12 = r at h ⊢
  interval_cases r <;> simp

/-- The ladder value of order 12, the order of the two lattices together, is `2 + √3`. -/
theorem ladderS_twelve : ladderS 12 = 2 + Real.sqrt 3 := by
  unfold ladderS
  have h : Real.cos (Real.pi / (12 : ℕ)) ^ 2 = 1 / 2 + Real.cos (2 * (Real.pi / (12 : ℕ))) / 2 := Real.cos_sq _
  rw [h, show 2 * (Real.pi / ((12 : ℕ) : ℝ)) = Real.pi / 6 by push_cast; ring, Real.cos_pi_div_six]
  ring

/-- `2 + √3` is a unit with conjugate `2 − √3`: product 1 and sum 4, the edge of the ladder. -/
theorem twelve_unit : (2 + Real.sqrt 3) * (2 - Real.sqrt 3) = 1 ∧ (2 + Real.sqrt 3) + (2 - Real.sqrt 3) = 4 := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  constructor
  · nlinarith
  · ring

/-! ## The mode count as a convolution -/

/-- The hexagonal lattice's character is completely multiplicative. -/
theorem chi3_mul (a b : ℕ) : chi3 (a * b) = chi3 a * chi3 b := by
  unfold chi3
  have ha := Nat.mod_lt a (show 3 > 0 by norm_num)
  have hb := Nat.mod_lt b (show 3 > 0 by norm_num)
  rw [Nat.mul_mod]
  generalize a % 3 = r at ha ⊢
  generalize b % 3 = t at hb ⊢
  interval_cases r <;> interval_cases t <;> norm_num

/-- The square lattice's character is completely multiplicative. -/
theorem chi4_mul (a b : ℕ) : chi4 (a * b) = chi4 a * chi4 b := by
  unfold chi4
  rw [Nat.cast_mul, map_mul]; push_cast; ring

/-- The square lattice's character as an arithmetic function. -/
noncomputable def f4 : ArithmeticFunction ℝ := ⟨fun n => chi4 n, by unfold chi4; simp⟩
/-- The hexagonal lattice's character as an arithmetic function. -/
noncomputable def f3 : ArithmeticFunction ℝ := ⟨fun n => chi3 n, by unfold chi3; simp⟩
/-- The interaction character: the pointwise product of the two. -/
noncomputable def f12 : ArithmeticFunction ℝ := f4.pmul f3

/-- The interaction character is the character of period 12. -/
theorem f12_apply (n : ℕ) : f12 n = chi12 n := by
  show f4 n * f3 n = chi12 n
  exact chi4_mul_chi3 n

/-- A completely multiplicative function distributes over a convolution. -/
theorem pmul_conv {f g h : ArithmeticFunction ℝ} (hf : ∀ a b : ℕ, f (a * b) = f a * f b) :
    f.pmul (g * h) = f.pmul g * f.pmul h := by
  ext n
  simp only [ArithmeticFunction.pmul_apply, ArithmeticFunction.mul_apply]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x hx
  obtain ⟨hx1, -⟩ := Nat.mem_divisorsAntidiagonal.mp hx
  rw [← hx1, hf]; ring

/-- The square lattice's count: `1 * χ₋₄` (a quarter of the number of lattice points on a shell). -/
noncomputable def sqCount : ArithmeticFunction ℝ := (ArithmeticFunction.zeta : ArithmeticFunction ℝ) * f4
/-- The hexagonal lattice's count: `1 * χ₋₃` (a sixth of the number of lattice points on a shell). -/
noncomputable def hexCount : ArithmeticFunction ℝ := (ArithmeticFunction.zeta : ArithmeticFunction ℝ) * f3
/-- The mode count of the two lattices together: `1 * χ₋₄ * χ₋₃ * χ₁₂`. -/
noncomputable def modes12 : ArithmeticFunction ℝ :=
  (ArithmeticFunction.zeta : ArithmeticFunction ℝ) * f4 * f3 * f12

/-- The square count at `n` is the sum of `χ₋₄` over the divisors of `n`. -/
theorem sqCount_apply (n : ℕ) : sqCount n = ∑ d ∈ n.divisors, chi4 d := by
  unfold sqCount; rw [ArithmeticFunction.coe_zeta_mul_apply]; rfl

/-- The hexagonal count at `n` is the sum of `χ₋₃` over the divisors of `n`. -/
theorem hexCount_apply (n : ℕ) : hexCount n = ∑ d ∈ n.divisors, chi3 d := by
  unfold hexCount; rw [ArithmeticFunction.coe_zeta_mul_apply]; rfl

/-- **How the two lattices interact, counted.** The mode count of order 12 is the square lattice's count convolved
with its own twist by the hexagonal character. -/
theorem modes12_eq_sq_twist : modes12 = sqCount * f3.pmul sqCount := by
  have h : f3.pmul sqCount = f3 * f12 := by
    unfold sqCount f12
    rw [pmul_conv (fun a b => chi3_mul a b), ArithmeticFunction.pmul_zeta, ArithmeticFunction.pmul_comm f3 f4]
  rw [h]; unfold modes12 sqCount; ring

/-- The same with the lattices exchanged: the hexagonal count convolved with its twist by the square character. -/
theorem modes12_eq_hex_twist : modes12 = hexCount * f4.pmul hexCount := by
  have h : f4.pmul hexCount = f4 * f12 := by
    unfold hexCount f12
    rw [pmul_conv (fun a b => chi4_mul a b), ArithmeticFunction.pmul_zeta]
  rw [h]; unfold modes12 hexCount; ring

/-! ## The count as a function of `s`, and its doors -/

/-- The character of period 12 as a Dirichlet character: the product of `χ₋₄` and `χ₋₃` raised to level 12. -/
noncomputable def chi12C : DirichletCharacter ℂ 12 :=
  DirichletCharacter.changeLevel (show 4 ∣ 12 by norm_num) chiC *
    DirichletCharacter.changeLevel (show 3 ∣ 12 by norm_num) RH.PhotonSector.chiNeg3

/-- The mode count of the two lattices together as a function of `s`: `ζ · L(χ₋₄) · L(χ₋₃) · L(χ₁₂)`. -/
noncomputable def Z12 (s : ℂ) : ℂ :=
  riemannZeta s * DirichletCharacter.LFunction chiC s *
    DirichletCharacter.LFunction RH.PhotonSector.chiNeg3 s * DirichletCharacter.LFunction chi12C s

/-- The square lattice's count times the hexagonal lattice's count times the interaction factor is `ζ` times the count
of order 12. -/
theorem sq_mul_hex (s : ℂ) :
    (riemannZeta s * DirichletCharacter.LFunction chiC s) * RH.PhotonSector.Leta0 s *
      DirichletCharacter.LFunction chi12C s = riemannZeta s * Z12 s := by
  unfold Z12 RH.PhotonSector.Leta0; ring

/-- **A zero of `ζ` is a zero of the count of order 12.** If `Z12` has no zero on `Re s > ½`, the Riemann hypothesis
holds. The open input is that non-vanishing. -/
theorem riemannHypothesis_of_Z12_ne_zero (h : ∀ s : ℂ, 1 / 2 < s.re → Z12 s ≠ 0) : _root_.RiemannHypothesis :=
  riemannHypothesis_of_dedekindGaussian_ne_zero (fun s hs => by
    have h1 := h s hs
    unfold Z12 at h1
    exact left_ne_zero_of_mul (left_ne_zero_of_mul h1))

/-- **With both lattices positive, only the interaction factor can vanish.** If the Weil form of the square lattice
and the Weil form of the hexagonal lattice are non-negative on pole-free windows at every level, then at every `s` with
`Re s > ½` the count `Z12` is nonzero exactly when `L(s, χ₁₂)` is. The open inputs are the two positivities. -/
theorem Z12_ne_zero_iff_interaction (hK : ∀ x : ℝ, 1 < x → PFLevelK x) (hE : ∀ x : ℝ, 1 < x → PFLevelE x)
    (s : ℂ) (hs : 1 / 2 < s.re) :
    Z12 s ≠ 0 ↔ DirichletCharacter.LFunction chi12C s ≠ 0 := by
  have h4 := RH.QiCriterion.dedekindGaussian_ne_zero_of_pfLevelK hK s hs
  have h3 : riemannZeta s * DirichletCharacter.LFunction RH.PhotonSector.chiNeg3 s ≠ 0 :=
    RH.EisCriterion.leta0_ne_zero_of_pfLevelE hE s hs
  have hz : riemannZeta s ≠ 0 := left_ne_zero_of_mul h4
  unfold Z12
  constructor
  · intro h; exact right_ne_zero_of_mul h
  · intro h
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hz (right_ne_zero_of_mul h4)) (right_ne_zero_of_mul h3)) h

end RH.TwelveFold
