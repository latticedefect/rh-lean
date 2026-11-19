-- VENDORED from intake/raw/plans_2026-11-16/shell_ladder/TwelveFold.lean@1493f853f (whole file, sealed as it is; source sha256 7363f3f3fbf5a7c7f74ddf313028587ead0826b46b4c61eb2871204d6260ad23): only the import lines are mapped to the
-- build's modules.
-- Generator: scripts/seal_whole.py. Do not edit; regenerate.
import Mathlib
import Definitions.Def_RH_Triangle_HornWick
import Definitions.Def_U63_DedekindGaussian
import Definitions.Def_U63_EisensteinChain
import Vendor.Whole.Nov16.QiCriterion
import Vendor.Whole.Nov16.ECriterion
import Theorems.Thm_RH_Plans_DedekindGaussian_riemannHypothesis_of_dedekindGaussian_ne_zero

/-!
# The square and the hexagonal lattice together: the mode count of order 12

The square lattice counts with the character `χ₋₄` and the hexagonal lattice with `χ₋₃`. Their product is the
character of period 12 (`chi4_mul_chi3`), and the mode count of the two lattices together is the convolution
`1 * χ₋₄ * χ₋₃ * χ₁₂` (`modes12`): the square lattice's count convolved with its own twist by the hexagonal character
(`modes12_eq_sq_twist`), and the same with the two lattices exchanged (`modes12_eq_hex_twist`). On the ladder the
order 12 has the value `2 + √3`, a unit whose conjugate adds to it to give 4, the ladder's edge.

As a function of `s` the count of order 12 is `Z12 = ζ · L(χ₋₄) · L(χ₋₃) · L(χ₁₂)`.

The doors.
* `riemannHypothesis_of_Z12_ne_zero`: a zero of `ζ` is a zero of `Z12`, so a zero-free `Z12` on `Re s > ½` gives the
  Riemann hypothesis, through the door of `ζ · L(χ₋₄)`, `riemannHypothesis_of_dedekindGaussian_ne_zero`. Its open
  input is that non-vanishing.
* `Z12_ne_zero_iff_interaction`: if the Weil forms of the two lattices are non-negative on pole-free windows at every
  level, then on `Re s > ½` the count `Z12` vanishes exactly where the interaction factor `L(χ₁₂)` does, through the
  Weil criteria of ℚ(i) and of ℚ(√−3) (`RH.QiCriterion.dedekindGaussian_ne_zero_of_pfLevelK`,
  `RH.EisCriterion.leta0_ne_zero_of_pfLevelE`). Its open inputs are the two positivities at every level.

The file does not link the Dirichlet character `chi12C` with the coefficient function `chi12`, nor `modes12` with the
coefficients of `Z12`.
-/

namespace RH.TwelveFold

open RH.HornWick.Cusp RH.Plans.DedekindGaussian RH.EisChain

/-! ## The character of period 12 and the ladder value of order 12 -/

/-- The real character of period 12: `+1` at `n ≡ 1, 11`, `−1` at `n ≡ 5, 7` modulo 12, and zero otherwise. On the
counting side of the order-12 route; no door applies it. -/
def chi12 (n : ℕ) : ℝ := if n % 12 = 1 ∨ n % 12 = 11 then 1 else if n % 12 = 5 ∨ n % 12 = 7 then -1 else 0

/-- For every `n`, the square lattice's character times the hexagonal lattice's character, `χ₋₄(n) · χ₋₃(n)`, is the
character of period 12 at `n`: the interaction of the two lattices has its own character. On the counting side of
the order-12 route; no door applies it. -/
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

/-- The ladder value of order 12, the order of the two lattices together, is `2 + √3`. On the ladder reading of the
order-12 route; no door applies it. -/
theorem ladderS_twelve : ladderS 12 = 2 + Real.sqrt 3 := by
  unfold ladderS
  have h : Real.cos (Real.pi / (12 : ℕ)) ^ 2 = 1 / 2 + Real.cos (2 * (Real.pi / (12 : ℕ))) / 2 := Real.cos_sq _
  rw [h, show 2 * (Real.pi / ((12 : ℕ) : ℝ)) = Real.pi / 6 by push_cast; ring, Real.cos_pi_div_six]
  ring

/-- `2 + √3` and its conjugate `2 − √3` have product 1 and sum 4, the edge of the ladder: the ladder value of order
12 is a unit. On the ladder reading of the order-12 route; no door applies it. -/
theorem twelve_unit : (2 + Real.sqrt 3) * (2 - Real.sqrt 3) = 1 ∧ (2 + Real.sqrt 3) + (2 - Real.sqrt 3) = 4 := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  constructor
  · nlinarith
  · ring

/-! ## The mode count as a convolution -/

/-- The hexagonal lattice's character is completely multiplicative: `χ₋₃(ab) = χ₋₃(a) χ₋₃(b)`. On the counting side
of the order-12 route; no door applies it. -/
theorem chi3_mul (a b : ℕ) : chi3 (a * b) = chi3 a * chi3 b := by
  unfold chi3
  have ha := Nat.mod_lt a (show 3 > 0 by norm_num)
  have hb := Nat.mod_lt b (show 3 > 0 by norm_num)
  rw [Nat.mul_mod]
  generalize a % 3 = r at ha ⊢
  generalize b % 3 = t at hb ⊢
  interval_cases r <;> interval_cases t <;> norm_num

/-- The square lattice's character is completely multiplicative: `χ₋₄(ab) = χ₋₄(a) χ₋₄(b)`. On the counting side of
the order-12 route; no door applies it. -/
theorem chi4_mul (a b : ℕ) : chi4 (a * b) = chi4 a * chi4 b := by
  unfold chi4
  rw [Nat.cast_mul, map_mul]; push_cast; ring

/-- The square lattice's character `χ₋₄` as an arithmetic function. On the counting side of the order-12 route; no
door applies it. -/
noncomputable def f4 : ArithmeticFunction ℝ := ⟨fun n => chi4 n, by unfold chi4; simp⟩
/-- The hexagonal lattice's character `χ₋₃` as an arithmetic function. On the counting side of the order-12 route; no
door applies it. -/
noncomputable def f3 : ArithmeticFunction ℝ := ⟨fun n => chi3 n, by unfold chi3; simp⟩
/-- The interaction character: the pointwise product of `χ₋₄` and `χ₋₃` as arithmetic functions. On the counting
side of the order-12 route; no door applies it. -/
noncomputable def f12 : ArithmeticFunction ℝ := f4.pmul f3

/-- The interaction character at `n` is the character of period 12 at `n`. On the counting side of the order-12
route; no door applies it. -/
theorem f12_apply (n : ℕ) : f12 n = chi12 n := by
  show f4 n * f3 n = chi12 n
  exact chi4_mul_chi3 n

/-- A completely multiplicative function distributes over a Dirichlet convolution: its pointwise product with `g * h`
is the convolution of its pointwise products with `g` and with `h`. On the counting side of the order-12 route; no
door applies it. -/
theorem pmul_conv {f g h : ArithmeticFunction ℝ} (hf : ∀ a b : ℕ, f (a * b) = f a * f b) :
    f.pmul (g * h) = f.pmul g * f.pmul h := by
  ext n
  simp only [ArithmeticFunction.pmul_apply, ArithmeticFunction.mul_apply]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x hx
  obtain ⟨hx1, -⟩ := Nat.mem_divisorsAntidiagonal.mp hx
  rw [← hx1, hf]; ring

/-- The square lattice's count `1 * χ₋₄`, a quarter of the number of points of the square lattice of norm `n`. On the
counting side of the order-12 route; no door applies it. -/
noncomputable def sqCount : ArithmeticFunction ℝ := (ArithmeticFunction.zeta : ArithmeticFunction ℝ) * f4
/-- The hexagonal lattice's count `1 * χ₋₃`, a sixth of the number of points of the hexagonal lattice of norm `n`. On
the counting side of the order-12 route; no door applies it. -/
noncomputable def hexCount : ArithmeticFunction ℝ := (ArithmeticFunction.zeta : ArithmeticFunction ℝ) * f3
/-- The mode count of the two lattices together: the convolution `1 * χ₋₄ * χ₋₃ * χ₁₂`. On the counting side of the
order-12 route; no door applies it. -/
noncomputable def modes12 : ArithmeticFunction ℝ :=
  (ArithmeticFunction.zeta : ArithmeticFunction ℝ) * f4 * f3 * f12

/-- The square count at `n` is the sum of `χ₋₄(d)` over the divisors `d` of `n`. On the counting side of the order-12
route; no door applies it. -/
theorem sqCount_apply (n : ℕ) : sqCount n = ∑ d ∈ n.divisors, chi4 d := by
  unfold sqCount; rw [ArithmeticFunction.coe_zeta_mul_apply]; rfl

/-- The hexagonal count at `n` is the sum of `χ₋₃(d)` over the divisors `d` of `n`. On the counting side of the
order-12 route; no door applies it. -/
theorem hexCount_apply (n : ℕ) : hexCount n = ∑ d ∈ n.divisors, chi3 d := by
  unfold hexCount; rw [ArithmeticFunction.coe_zeta_mul_apply]; rfl

/-- **How the two lattices interact, counted.** The mode count of order 12 is the square lattice's count convolved
with its own pointwise twist by the hexagonal character `χ₋₃`. On the counting side of the order-12 route; no door
applies it. -/
theorem modes12_eq_sq_twist : modes12 = sqCount * f3.pmul sqCount := by
  have h : f3.pmul sqCount = f3 * f12 := by
    unfold sqCount f12
    rw [pmul_conv (fun a b => chi3_mul a b), ArithmeticFunction.pmul_zeta, ArithmeticFunction.pmul_comm f3 f4]
  rw [h]; unfold modes12 sqCount; ring

/-- The same with the lattices exchanged: the mode count of order 12 is the hexagonal lattice's count convolved with
its own pointwise twist by the square character `χ₋₄`. On the counting side of the order-12 route; no door applies
it. -/
theorem modes12_eq_hex_twist : modes12 = hexCount * f4.pmul hexCount := by
  have h : f4.pmul hexCount = f4 * f12 := by
    unfold hexCount f12
    rw [pmul_conv (fun a b => chi4_mul a b), ArithmeticFunction.pmul_zeta]
  rw [h]; unfold modes12 hexCount; ring

/-! ## The count as a function of `s`, and its doors -/

/-- The character of period 12 as a Dirichlet character modulo 12: the product of `χ₋₄` and `χ₋₃`, each raised to
level 12. On the order-12 route (the doors `riemannHypothesis_of_Z12_ne_zero` and `Z12_ne_zero_iff_interaction`). -/
noncomputable def chi12C : DirichletCharacter ℂ 12 :=
  DirichletCharacter.changeLevel (show 4 ∣ 12 by norm_num) chiC *
    DirichletCharacter.changeLevel (show 3 ∣ 12 by norm_num) RH.PhotonSector.chiNeg3

/-- The mode count of the two lattices together as a function of `s`: `ζ(s) · L(s, χ₋₄) · L(s, χ₋₃) · L(s, χ₁₂)`.
On the order-12 route (the doors `riemannHypothesis_of_Z12_ne_zero` and `Z12_ne_zero_iff_interaction`). -/
noncomputable def Z12 (s : ℂ) : ℂ :=
  riemannZeta s * DirichletCharacter.LFunction chiC s *
    DirichletCharacter.LFunction RH.PhotonSector.chiNeg3 s * DirichletCharacter.LFunction chi12C s

/-- For every `s`, the square lattice's function `ζ · L(χ₋₄)`, times the hexagonal lattice's function
`L(η₀) = ζ · L(χ₋₃)`, times the interaction factor `L(χ₁₂)`, is `ζ · Z12`. On the order-12 route; no door applies
it. -/
theorem sq_mul_hex (s : ℂ) :
    (riemannZeta s * DirichletCharacter.LFunction chiC s) * RH.PhotonSector.Leta0 s *
      DirichletCharacter.LFunction chi12C s = riemannZeta s * Z12 s := by
  unfold Z12 RH.PhotonSector.Leta0; ring

/-- **A zero of `ζ` is a zero of the count of order 12.** If `Z12` has no zero on `Re s > ½`, the Riemann hypothesis
holds. The first door of the order-12 route, through `riemannHypothesis_of_dedekindGaussian_ne_zero`, the door of
`ζ · L(χ₋₄)`; its open input is that non-vanishing. -/
theorem riemannHypothesis_of_Z12_ne_zero (h : ∀ s : ℂ, 1 / 2 < s.re → Z12 s ≠ 0) : _root_.RiemannHypothesis :=
  riemannHypothesis_of_dedekindGaussian_ne_zero (fun s hs => by
    have h1 := h s hs
    unfold Z12 at h1
    exact left_ne_zero_of_mul (left_ne_zero_of_mul h1))

/-- **With both lattices positive, only the interaction factor can vanish.** If the Weil form of the square lattice
(`PFLevelK`) and the Weil form of the hexagonal lattice (`PFLevelE`) are non-negative on pole-free windows at every
level `x > 1`, then at every `s` with `Re s > ½` the count `Z12` is nonzero exactly when `L(s, χ₁₂)` is. The second
door of the order-12 route, through the Weil criteria `dedekindGaussian_ne_zero_of_pfLevelK` of ℚ(i) and
`leta0_ne_zero_of_pfLevelE` of ℚ(√−3); its open inputs are the two positivities. -/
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
