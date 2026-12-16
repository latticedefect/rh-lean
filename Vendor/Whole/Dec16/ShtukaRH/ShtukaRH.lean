import Mathlib
import OAI.NumberTheory.ExtendedRiemannHypothesis.Main
import New.Main
import Vendor.Whole.Dec15.HurwitzShtuka.HurwitzShtuka
import Vendor.Nov08.DedekindGaussian
import Vendor.Whole.Dec16.DedekindLine.DedekindLine
import OAI.NumberTheory.Transcendence.Arith.Artin.AnalyticDedekind

/-!
# The shtuka and the Riemann hypothesis: each rung's Frobenius equation determines its `L`-function, and RH holds for it

The owner wants the pieces tied together: for each hypothesis-free shtuka rung, its Frobenius equation determines an
`L`-function, and the RH / ERH results already proved in the tree put that `L`-function's zeros on its (shifted) critical
lines. The capstone is `shtuka_rh`.

* **The `L`-function of a sum of cyclotomic powers** (§1). For `ρ = ⊕ⱼ ε^{e j}` (`RH.GluedGenus.diagCyc ℓ e`) the Euler
  polynomial at `p` is `cycEulerPoly e p = ∏ⱼ (1 − p^{e j} X) ∈ ℤ[X]`. It is the Frobenius determinant:
  `det(1 − X · ρ(σ)) = cycEulerPoly e p` in `ℚ̄_ℓ[X]` for every Frobenius element `σ` at every prime `p ≠ ℓ`
  (`charpolyRev_diagCyc_frob`, Mathlib's `Matrix.charpolyRev`), and its linear coefficient is minus the trace
  (`cycEulerPoly_coeff_one`). The Euler product `∏_p cycEulerPoly e p (p^{−s})⁻¹` converges (`HasProd`) to
  `cycL e s = ∏ⱼ ζ(s − e j)` for `Re s > 1 + max e` (`cycL_hasProd`, `cycL_hasProd_eulerPoly`, from Mathlib's
  `riemannZeta_eulerProduct_hasProd`).
* **RH for `∏ⱼ ζ(s − e j)`** (§1), from OpenAI's `OAI.NumberTheory.ExtendedRiemannHypothesis.riemannHypothesis`
  (Mathlib's `RiemannHypothesis`): away from the integers its zeros are exactly `ρ + e j` with `ζ(ρ) = 0`, `Re ρ = ½`
  (`cycL_zeros`); every zero in a strip `e j < Re s < e j + 1` is on `Re s = e j + ½` (`cycL_zero_strip`); no zero with
  `Re s ≥ 1 + max e` (`cycL_ne_zero`). The integers are excluded because there the factors have their poles
  (`s = e j + 1`, where Mathlib's `riemannZeta` takes a junk value) and the shifted trivial zeros.
* **`ℤ²`** (§2): `1 ⊕ χ₄` (`RH.GaussianShtuka.gaussRep`) has `det(1 − X · ρ(Frob_p)) = (1 − X)(1 − χ₄(p) X)`
  (`gaussEulerPoly`) at every odd `p` (`charpolyRev_gaussRep_frob`), linear coefficient `−gaussCount p`; the Euler product is
  `ζ(s) L(s, χ₄)` for `Re s > 1` (`gaussLFun_hasProd`, Mathlib's `DirichletCharacter.LSeries_eulerProduct_hasProd`, with
  the tree's `RH.Plans.DedekindGaussian.chiC = ZMod.χ₄` in `ℂ`). Its strip zeros are on `Re s = ½`
  (`gaussLFun_zero_strip`: RH for `ζ`, and GRH for `χ₄` from grh-compact's `New.zeros_on_line New.grh`), and it has no
  zero on `Re s ≥ 1`, `s ≠ 1` (`gaussLFun_ne_zero`, Mathlib).
* **`ζ_{ℚ(i)} = ζ · L(χ₄)`** (§3). For every `4`-th cyclotomic field `K` (so `K = ℚ(i)`) and `Re s > 1`, Mathlib's
  `NumberField.dedekindZeta K s = ζ(s) L(s, χ₄)` (`dedekindZeta_eq_gaussLFun`; concretely for `CyclotomicField 4 ℚ`,
  `dedekindZeta_cyclotomicField_four`). Proof: OpenAI's Euler product over the finite places of `K`
  (`OAI.NumberTheory.Transcendence.Artin.Dedekind.euler`), regrouped by the rational prime below (`primeBelow`,
  `fiberEquiv`, `HasProd.sigma`); over `p` there are `(g, f) = (1, 1), (2, 1), (1, 2)` primes of norm `p^f` at `p = 2`,
  `p ≡ 1`, `p ≡ 3 mod 4` (`gauss_splitting`, from Mathlib's cyclotomic ramification theory), so the local factors are
  those of `ζ(s) L(s, χ₄)` (`prod_primesOver_eq_gaussLocal`). This is the count `1 + χ₄(p)` of
  `RH.GaussianShtuka.split_iff` read as splitting of primes. Hence `ζ(s) L(s, χ₄)` is a continuation of `ζ_{ℚ(i)}`
  (`gaussLFun_isDedekindZeta`), and RH for it follows a second way, from OpenAI's ERH for `ℚ(i)`
  (`gaussLFun_zero_strip_dedekind`, through `RH.ERHBridge.fc_of_openai`), with nonvanishing on `Re s ≥ 1` from
  `RH.DedekindLine` (`gaussLFun_ne_zero_dedekind`).
* **`D₄`, `E8`, the photon** (§4): `ζ(s) ζ(s − 1)² ζ(s − 2)` (`cycL_d4`), `ζ(s) ⋯ ζ(s − 6) · ζ(s − 3)` (`cycL_e8`), and
  `∏ᵢ ζ(s − photonExps n i)` with its ladder of lines `Re s = j + ½`, `0 ≤ j ≤ n − 2`, and no zero on `Re s ≥ n − 1`
  (`photon_rh`).
* **Each rung** (§5): `gauss_rung_rh`, `d4_rung_rh`, `e8_rung_rh`, `photon_rung_rh` (every rank `8k`): the shtuka, the
  Frobenius equation, Hecke eigenvalue `= −` linear coefficient of the Euler polynomial `=` Frobenius determinant, the
  Euler product equal to the `L`-function, RH on the shifted lines. `shtuka_rh` bundles them.

**What is not here.** At `p = 2` the `ℤ²` Euler factor `1 − X` is the determinant on the inertia invariants of
`1 ⊕ χ₄` (`χ₄` is ramified at `2`); the tree's `χ₄` is built from the `2`-adic cyclotomic character, so only odd `p` is
stated as a Frobenius determinant. At rank 16 the non-photon eigensystem's `L`-function would contain `L(Δ, s − j)`;
RH for `L(Δ, s)` is not in the tree. The statements are about Mathlib's functions (`riemannZeta`,
`DirichletCharacter.LFunction`, `NumberField.dedekindZeta`), whose values at the poles are junk values; the zero theorems
avoid those points.
-/

set_option autoImplicit false

noncomputable section

namespace RH.ShtukaRH

open Polynomial RH.GluedGenus RH.ShtukaFamily

attribute [local instance high] instDecidableEqFin

/-! ## 1. Sums of cyclotomic powers: the Euler polynomial and the L-function -/

section Cyc

variable {n : ℕ}

/-- The Euler polynomial at `p` of `⊕ⱼ ε^{e j}`: `∏ⱼ (1 − p^{e j} X)`, over `ℤ`. -/
def cycEulerPoly (e : Fin n → ℕ) (p : ℕ) : ℤ[X] := ∏ j, (1 - C ((p : ℤ) ^ e j) * X)

/-- The `L`-function of `⊕ⱼ ε^{e j}`: `∏ⱼ ζ(s − e j)`, Mathlib's `riemannZeta` in each factor. -/
def cycL (e : Fin n → ℕ) (s : ℂ) : ℂ := ∏ j, riemannZeta (s - e j)

/-- `p^{e} · p^{−s} = p^{e − s}`. -/
theorem natCast_pow_mul_cpow_neg {p : ℕ} (hp : p ≠ 0) (k : ℕ) (s : ℂ) :
    (p : ℂ) ^ k * (p : ℂ) ^ (-s) = (p : ℂ) ^ ((k : ℂ) - s) := by
  have hp' : (p : ℂ) ≠ 0 := by exact_mod_cast hp
  rw [sub_eq_add_neg, Complex.cpow_add _ _ hp', Complex.cpow_natCast]

/-- The Euler polynomial at `X = p^{−s}`: `∏ⱼ (1 − p^{e j − s})`. -/
theorem eval_cycEulerPoly (e : Fin n → ℕ) {p : ℕ} (hp : p ≠ 0) (s : ℂ) :
    ((cycEulerPoly e p).map (Int.castRingHom ℂ)).eval ((p : ℂ) ^ (-s)) =
      ∏ j, (1 - (p : ℂ) ^ ((e j : ℂ) - s)) := by
  rw [cycEulerPoly, Polynomial.map_prod, Polynomial.eval_prod]
  refine Finset.prod_congr rfl fun j _ => ?_
  simp only [Polynomial.map_sub, Polynomial.map_one, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X,
    eval_sub, eval_one, eval_mul, eval_C, eval_X]
  rw [show (Int.castRingHom ℂ) ((p : ℤ) ^ e j) = (p : ℂ) ^ e j by simp, natCast_pow_mul_cpow_neg hp]

/-- **The Euler product of `⊕ⱼ ε^{e j}`.** For `Re s > 1 + max e`,
`∏_p ∏ⱼ (1 − p^{e j − s})⁻¹ = ∏ⱼ ζ(s − e j)`. -/
theorem cycL_hasProd (e : Fin n → ℕ) {s : ℂ} (hs : ∀ j, (e j : ℝ) + 1 < s.re) :
    HasProd (fun p : Nat.Primes => (∏ j, (1 - (p : ℂ) ^ ((e j : ℂ) - s)))⁻¹) (cycL e s) := by
  simp_rw [← Finset.prod_inv_distrib]
  refine hasProd_prod fun j _ => ?_
  have hre : 1 < (s - (e j : ℂ)).re := by
    have := hs j
    simp only [Complex.sub_re, Complex.natCast_re]
    linarith
  have h := riemannZeta_eulerProduct_hasProd hre
  simp only [neg_sub] at h
  exact h

/-- **The Euler product, as the Euler polynomial at `p^{−s}`.** -/
theorem cycL_hasProd_eulerPoly (e : Fin n → ℕ) {s : ℂ} (hs : ∀ j, (e j : ℝ) + 1 < s.re) :
    HasProd (fun p : Nat.Primes => (((cycEulerPoly e p).map (Int.castRingHom ℂ)).eval ((p : ℂ) ^ (-s)))⁻¹)
      (cycL e s) := by
  convert cycL_hasProd e hs using 2 with p
  rw [eval_cycEulerPoly e p.prop.ne_zero]

/-- `det(1 − X · diag(d)) = ∏ᵢ (1 − dᵢ X)`. -/
theorem charpolyRev_diagonal {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] [DecidableEq ι] (d : ι → R) :
    (Matrix.diagonal d).charpolyRev = ∏ i, (1 - C (d i) * X) := by
  rw [Matrix.charpolyRev, Matrix.diagonal_map (map_zero _), ← Matrix.diagonal_smul, ← Matrix.diagonal_one,
    Matrix.diagonal_sub, Matrix.det_diagonal]
  refine Finset.prod_congr rfl fun i _ => ?_
  change (1 : R[X]) - X * C (d i) = _
  rw [mul_comm]

/-- **The Euler polynomial is the Frobenius determinant.** At every prime `p ≠ ℓ` and every Frobenius element `σ` at
`p`, `det(1 − X · ρ(σ))` for `ρ = ⊕ⱼ ε^{e j}` (`diagCyc ℓ e`) is the Euler polynomial `∏ⱼ (1 − p^{e j} X)` read in
`ℚ̄_ℓ`. -/
theorem charpolyRev_diagCyc_frob (ℓ : ℕ) [Fact ℓ.Prime] (e : Fin n → ℕ) {σ : Field.absoluteGaloisGroup ℚ} {p : ℕ}
    (hp : p.Prime) (hpl : p ≠ ℓ) (hσ : IsFrobeniusAt σ p) :
    (diagCyc ℓ e σ : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ)).charpolyRev =
      (cycEulerPoly e p).map (Int.castRingHom (PadicAlgCl ℓ)) := by
  have hc : ((cycU ℓ σ : (PadicAlgCl ℓ)ˣ) : PadicAlgCl ℓ) = p := by
    change toPadicAlgCl ℓ ((cycChar ℓ σ : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) = _
    rw [RH.GluedGenus.cycChar_frob_vendored ℓ hp hpl hσ, map_natCast]
  rw [RH.GluedGenus.diagCyc_val_vendored, charpolyRev_diagonal, cycEulerPoly, Polynomial.map_prod]
  refine Finset.prod_congr rfl fun j _ => ?_
  simp [hc]

/-- The linear coefficient of the Euler polynomial is minus the Frobenius trace: `−∑ⱼ p^{e j}`. -/
theorem cycEulerPoly_coeff_one (e : Fin n → ℕ) (p : ℕ) :
    (cycEulerPoly e p).coeff 1 = -∑ j, (p : ℤ) ^ e j := by
  rw [cycEulerPoly, ← charpolyRev_diagonal, Matrix.coeff_charpolyRev_eq_neg_trace, Matrix.trace_diagonal]

/-! ### Where the zeros of `∏ⱼ ζ(s − e j)` are -/

/-- The product vanishes exactly where one of its factors does. -/
theorem cycL_eq_zero_iff (e : Fin n → ℕ) (s : ℂ) : cycL e s = 0 ↔ ∃ j, riemannZeta (s - e j) = 0 := by
  rw [cycL, Finset.prod_eq_zero_iff]
  simp

/-- **Every shifted zero of `ζ` is a zero of the product**: `ζ(ρ) = 0` gives `∏ᵢ ζ(ρ + e j − e i) = 0`. -/
theorem cycL_shift_zero (e : Fin n → ℕ) {ρ : ℂ} (hρ : riemannZeta ρ = 0) (j : Fin n) : cycL e (ρ + e j) = 0 :=
  (cycL_eq_zero_iff e _).2 ⟨j, by rw [add_sub_cancel_right]; exact hρ⟩

/-- **RH for the product, off the integers.** Away from the integers (where the factors' poles at `s = e j + 1` and
the shifted trivial zeros `e j − 2, e j − 4, …` sit), every zero of `∏ⱼ ζ(s − e j)` is `ρ + e j` for a zero `ρ` of `ζ`
on the critical line: so it lies on one of the lines `Re s = e j + ½`. The Riemann hypothesis is OpenAI's
`OAI.NumberTheory.ExtendedRiemannHypothesis.riemannHypothesis` (Mathlib's statement). -/
theorem cycL_zeros (e : Fin n → ℕ) {s : ℂ} (hs : ∀ m : ℤ, s ≠ m) :
    cycL e s = 0 ↔ ∃ j, ∃ ρ : ℂ, riemannZeta ρ = 0 ∧ ρ.re = 1 / 2 ∧ s = ρ + e j := by
  rw [cycL_eq_zero_iff]
  constructor
  · rintro ⟨j, hj⟩
    refine ⟨j, s - e j, hj, ?_, by ring⟩
    refine OAI.NumberTheory.ExtendedRiemannHypothesis.riemannHypothesis _ hj ?_ ?_
    · rintro ⟨k, hk⟩
      refine hs ((e j : ℤ) - 2 * ((k : ℤ) + 1)) ?_
      rw [show s = (s - e j) + e j by ring, hk]
      push_cast
      ring
    · intro h1
      refine hs ((e j : ℤ) + 1) ?_
      rw [show s = (s - e j) + e j by ring, h1]
      push_cast
      ring
  · rintro ⟨j, ρ, hρ, -, rfl⟩
    exact ⟨j, by rw [add_sub_cancel_right]; exact hρ⟩

/-- Off the integers every zero of the product has `Re s = e j + ½` for some `j`. -/
theorem cycL_zero_re (e : Fin n → ℕ) {s : ℂ} (hs : ∀ m : ℤ, s ≠ m) (hz : cycL e s = 0) :
    ∃ j, s.re = e j + 1 / 2 := by
  obtain ⟨j, ρ, -, hρ, rfl⟩ := (cycL_zeros e hs).1 hz
  exact ⟨j, by simp [hρ]; ring⟩

/-- A point whose real part lies strictly between two consecutive integers is not an integer. -/
theorem ne_intCast_of_strip {s : ℂ} {a : ℕ} (h0 : (a : ℝ) < s.re) (h1 : s.re < a + 1) : ∀ m : ℤ, s ≠ m := by
  rintro m rfl
  simp only [Complex.intCast_re] at h0 h1
  have h0' : (a : ℤ) < m := by exact_mod_cast h0
  have h1' : m < (a : ℤ) + 1 := by exact_mod_cast h1
  omega

/-- **RH for the product, strip by strip.** Every zero of `∏ᵢ ζ(s − e i)` in the strip `e j < Re s < e j + 1` lies on
`Re s = e j + ½`. -/
theorem cycL_zero_strip (e : Fin n → ℕ) (j : Fin n) {s : ℂ} (h0 : (e j : ℝ) < s.re) (h1 : s.re < e j + 1)
    (hz : cycL e s = 0) : s.re = e j + 1 / 2 := by
  obtain ⟨i, hi⟩ := cycL_zero_re e (ne_intCast_of_strip h0 h1) hz
  have hij : e i = e j := by
    rw [hi] at h0 h1
    have a : (e j : ℝ) < e i + 1 := by linarith
    have b : (e i : ℝ) < e j + 1 := by linarith
    have a' : e j < e i + 1 := by exact_mod_cast a
    have b' : e i < e j + 1 := by exact_mod_cast b
    omega
  rw [hi, hij]

/-- **No zero right of the last line**: if `Re s ≥ e j + 1` for every `j` and `s` avoids the poles `e j + 1`, the
product does not vanish (Mathlib's `riemannZeta_ne_zero_of_one_le_re`). -/
theorem cycL_ne_zero (e : Fin n → ℕ) {s : ℂ} (hs : ∀ j, (e j : ℝ) + 1 ≤ s.re) : cycL e s ≠ 0 := by
  rw [Ne, cycL_eq_zero_iff, not_exists]
  intro j
  refine riemannZeta_ne_zero_of_one_le_re ?_
  have := hs j
  simp only [Complex.sub_re, Complex.natCast_re]
  linarith

end Cyc

/-! ## 2. The Gaussian rung `ℤ²`: `1 ⊕ χ₄`, `ζ(s) L(s, χ₄)` -/

section Gauss

open RH.GaussianShtuka RH.Plans.DedekindGaussian

/-- The Euler polynomial of `1 ⊕ χ₄` at `p`: `(1 − X)(1 − χ₄(p) X)`. At `p = 2` it is `1 − X` (`χ₄(2) = 0`). -/
def gaussEulerPoly (p : ℕ) : ℤ[X] := (1 - X) * (1 - C (ZMod.χ₄ (p : ZMod 4)) * X)

/-- The `L`-function of `1 ⊕ χ₄`: `ζ(s) L(s, χ₄)`, Mathlib's `riemannZeta` and `DirichletCharacter.LFunction`, with
`χ₄` the tree's complex character `chiC = ZMod.χ₄` read in `ℂ` (`RH.Plans.DedekindGaussian.chiC`). -/
def gaussLFun (s : ℂ) : ℂ := riemannZeta s * DirichletCharacter.LFunction chiC s

theorem chiC_natCast (p : ℕ) : chiC (p : ZMod 4) = ((ZMod.χ₄ (p : ZMod 4) : ℤ) : ℂ) := by
  simp [chiC, MulChar.ringHomComp_apply]

/-- The Euler polynomial at `X = p^{−s}`: `(1 − p^{−s})(1 − χ₄(p) p^{−s})`. -/
theorem eval_gaussEulerPoly (p : ℕ) (s : ℂ) :
    ((gaussEulerPoly p).map (Int.castRingHom ℂ)).eval ((p : ℂ) ^ (-s)) =
      (1 - (p : ℂ) ^ (-s)) * (1 - chiC (p : ZMod 4) * (p : ℂ) ^ (-s)) := by
  simp [gaussEulerPoly, chiC_natCast]

/-- **The Euler product of `ℤ²`.** For `Re s > 1`, `∏_p (1 − p^{−s})⁻¹ (1 − χ₄(p) p^{−s})⁻¹ = ζ(s) L(s, χ₄)`. -/
theorem gaussLFun_hasProd {s : ℂ} (hs : 1 < s.re) :
    HasProd (fun p : Nat.Primes => ((1 - (p : ℂ) ^ (-s)) * (1 - chiC (p : ZMod 4) * (p : ℂ) ^ (-s)))⁻¹)
      (gaussLFun s) := by
  have h1 := riemannZeta_eulerProduct_hasProd hs
  have h2 := DirichletCharacter.LSeries_eulerProduct_hasProd chiC hs
  rw [← DirichletCharacter.LFunction_eq_LSeries chiC hs] at h2
  simp_rw [mul_inv]
  exact h1.mul h2

/-- **The Euler product of `ℤ²`, as the Euler polynomial at `p^{−s}`.** -/
theorem gaussLFun_hasProd_eulerPoly {s : ℂ} (hs : 1 < s.re) :
    HasProd (fun p : Nat.Primes => (((gaussEulerPoly p).map (Int.castRingHom ℂ)).eval ((p : ℂ) ^ (-s)))⁻¹)
      (gaussLFun s) := by
  simp_rw [eval_gaussEulerPoly]
  exact gaussLFun_hasProd hs

/-- `det(1 − X · (1 ⊕ χ₄)(σ)) = (1 − X)(1 − χ₄(σ) X)` at every `σ`. -/
theorem charpolyRev_gaussRep (σ : Field.absoluteGaloisGroup ℚ) :
    (gaussRep σ).charpolyRev = (1 - X) * (1 - C (chi4Gal σ : PadicAlgCl 2) * X) := by
  rw [gaussRep, RH.Rank16Holonomy.diagRep_apply_vendored, charpolyRev_diagonal, Fin.prod_univ_two]
  simp

/-- **The Euler polynomial of `ℤ²` is the Frobenius determinant**: at every odd prime `p` and Frobenius element `σ` at
`p`, `det(1 − X · (1 ⊕ χ₄)(σ)) = (1 − X)(1 − χ₄(p) X)`. -/
theorem charpolyRev_gaussRep_frob {σ : Field.absoluteGaloisGroup ℚ} {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hσ : IsFrobeniusAt σ p) :
    (gaussRep σ).charpolyRev = (gaussEulerPoly p).map (Int.castRingHom (PadicAlgCl 2)) := by
  rw [charpolyRev_gaussRep, chi4Gal_frob hp hp2 hσ, gaussEulerPoly]
  simp

/-- The linear coefficient of the Euler polynomial of `ℤ²` is minus the Hecke count `1 + χ₄(p)`. -/
theorem gaussEulerPoly_coeff_one (p : ℕ) : (gaussEulerPoly p).coeff 1 = -(gaussCount p : ℤ) := by
  rw [gaussCount_cast, gaussEulerPoly]
  simp only [mul_sub, sub_mul, one_mul, mul_one, coeff_sub, coeff_one, coeff_X, coeff_C_mul]
  have h : ((X : ℤ[X]) * (C (ZMod.χ₄ (p : ZMod 4)) * X)).coeff 1 = 0 := by
    rw [← mul_assoc, mul_comm X, mul_assoc, coeff_C_mul, ← pow_two, coeff_X_pow]
    simp
  rw [h]
  simp
  ring

/-- **RH for `ℤ²`**: every zero of `ζ(s) L(s, χ₄)` in the strip `0 < Re s < 1` has `Re s = ½`: RH for `ζ` (OpenAI) and
GRH for `χ₄` (grh-compact's `New.zeros_on_line New.grh`, for every Dirichlet character). -/
theorem gaussLFun_zero_strip {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 1) (hz : gaussLFun s = 0) : s.re = 1 / 2 := by
  rcases mul_eq_zero.1 hz with h | h
  · refine OAI.NumberTheory.ExtendedRiemannHypothesis.riemannHypothesis s h ?_ ?_
    · rintro ⟨k, rfl⟩
      simp at h0
      have : (0 : ℝ) ≤ k := k.cast_nonneg
      linarith
    · rintro rfl
      simp at h1
  · exact New.zeros_on_line New.grh 4 chiC s h0 h1 h

/-- **No zero of `ζ(s) L(s, χ₄)` on `Re s ≥ 1`** away from the pole `s = 1` (Mathlib). -/
theorem gaussLFun_ne_zero {s : ℂ} (hs : 1 ≤ s.re) (hs1 : s ≠ 1) : gaussLFun s ≠ 0 :=
  mul_ne_zero (riemannZeta_ne_zero_of_one_le_re hs)
    (DirichletCharacter.LFunction_ne_zero_of_one_le_re chiC (Or.inr hs1) hs)

/-- **Every Hecke eigenvalue of the Gaussian moduli is minus the linear coefficient of the Euler polynomial.** -/
theorem gauss_eigen_eq_coeff {f : Fin 1 → ℚ} {a : ℕ → ℚ} (h : gaussModuli.IsEigen f a) {p : ℕ} (hp : p.Prime) :
    a p = -((gaussEulerPoly p).coeff 1 : ℚ) := by
  rw [gaussModuli_eigen h hp, gaussEulerPoly_coeff_one]
  simp

end Gauss

/-! ## 3. `ζ_{ℚ(i)} = ζ · L(χ₄)`: the `ℤ²` `L`-function is the Dedekind zeta function of `ℚ(i)` -/

section Dedekind

open NumberField Ideal IsDedekindDomain RH.Plans.DedekindGaussian

/-- `|p^f|^{s} = (p^s)^f` in `ℂ`. -/
theorem natCast_pow_cpow (p f : ℕ) (s : ℂ) : (((p ^ f : ℕ) : ℂ)) ^ s = ((p : ℂ) ^ s) ^ f := by
  induction f with
  | zero => simp
  | succ f ih => rw [pow_succ, Nat.cast_mul, Complex.natCast_mul_natCast_cpow, ih, pow_succ]

variable {K : Type} [Field K] [NumberField K]

omit [NumberField K] in
/-- An ideal containing a prime `r` lies over `rℤ`. -/
theorem liesOver_of_natCast_mem {P : Ideal (𝓞 K)} [P.IsPrime] {r : ℕ} (hr : r.Prime) (h : (r : 𝓞 K) ∈ P) :
    P.LiesOver (span {(r : ℤ)}) := by
  have := Fact.mk hr
  rw [liesOver_iff]
  refine IsMaximal.eq_of_le (Int.ideal_span_isMaximal_of_prime r) IsPrime.ne_top' ?_
  rw [span_singleton_le_iff_mem, mem_comap, algebraMap_int_eq, map_natCast]
  exact h

/-- A nonzero prime of `𝓞 K` lies over a rational prime (a prime factor of its norm). -/
theorem exists_prime_liesOver (P : Ideal (𝓞 K)) [hP : P.IsPrime] (hP0 : P ≠ ⊥) :
    ∃ r : ℕ, r.Prime ∧ P.LiesOver (span {(r : ℤ)}) := by
  have hN : absNorm P ≠ 0 := fun h => hP0 (absNorm_eq_zero_iff.mp h)
  have hmem : ((((absNorm P).factorization.prod fun q k => q ^ k : ℕ)) : 𝓞 K) ∈ P := by
    rw [Nat.prod_factorization_pow_eq_self hN]
    exact absNorm_mem P
  rw [Finsupp.prod, Nat.cast_prod] at hmem
  push_cast at hmem
  obtain ⟨q, hq, hqP⟩ := IsPrime.prod_mem_iff.mp hmem
  have hq' : q.Prime := Nat.prime_of_mem_primeFactors (Nat.support_factorization _ ▸ hq)
  exact ⟨q, hq', liesOver_of_natCast_mem hq' (hP.mem_of_pow_mem _ hqP)⟩

/-- A nonzero prime `P` lies over `qℤ` exactly when `q` is the least prime factor of `N(P)`. -/
theorem liesOver_iff_minFac (P : Ideal (𝓞 K)) [P.IsPrime] (hP0 : P ≠ ⊥) {q : ℕ} (hq : q.Prime) :
    P.LiesOver (span {(q : ℤ)}) ↔ (absNorm P).minFac = q := by
  have key : ∀ r : ℕ, r.Prime → P.LiesOver (span {(r : ℤ)}) → (absNorm P).minFac = r := by
    intro r hr h
    have hf : P.inertiaDeg ℤ ≠ 0 := by
      intro hf
      have h1 := pow_inertiaDeg r P
      rw [hf, pow_zero] at h1
      exact IsPrime.ne_top' (absNorm_eq_one_iff.mp h1.symm)
    rw [← pow_inertiaDeg r P, Nat.pow_minFac hf, hr.minFac_eq]
  refine ⟨key q hq, fun h => ?_⟩
  obtain ⟨r, hr, hlies⟩ := exists_prime_liesOver P hP0
  have := key r hr hlies
  rw [h] at this
  rw [this]
  exact hlies

theorem absNorm_ne_one (v : HeightOneSpectrum (𝓞 K)) : absNorm v.asIdeal ≠ 1 :=
  fun h => v.isPrime.ne_top (absNorm_eq_one_iff.mp h)

variable (K) in
/-- The rational prime under a finite place of `K`: the least prime factor of its norm. -/
def primeBelow (v : HeightOneSpectrum (𝓞 K)) : Nat.Primes :=
  ⟨(absNorm v.asIdeal).minFac, Nat.minFac_prime (absNorm_ne_one v)⟩

theorem span_natCast_ne_bot (p : Nat.Primes) : span {((p : ℕ) : ℤ)} ≠ ⊥ := by
  simp [p.2.ne_zero]

/-- The finite places of `K` above `p` are the primes of `𝓞 K` over `pℤ`. -/
def fiberEquiv (p : Nat.Primes) :
    {v : HeightOneSpectrum (𝓞 K) // primeBelow K v = p} ≃ primesOver (span {((p : ℕ) : ℤ)}) (𝓞 K) where
  toFun v := ⟨v.1.asIdeal, v.1.isPrime,
    (liesOver_iff_minFac v.1.asIdeal v.1.ne_bot p.2).2 (congrArg Subtype.val v.2)⟩
  invFun P := by
    haveI := P.2.1
    haveI := P.2.2
    exact ⟨⟨P.1, P.2.1, ne_bot_of_mem_primesOver (span_natCast_ne_bot p) P.2⟩,
      Subtype.ext ((liesOver_iff_minFac P.1 (ne_bot_of_mem_primesOver (span_natCast_ne_bot p) P.2) p.2).1 P.2.2)⟩
  left_inv v := rfl
  right_inv P := rfl

/-- The local factor of `ζ(s) L(s, χ₄)` at `p`. -/
def gaussLocal (p : ℕ) (s : ℂ) : ℂ := ((1 - (p : ℂ) ^ (-s)) * (1 - chiC (p : ZMod 4) * (p : ℂ) ^ (-s)))⁻¹

variable [hK : IsCyclotomicExtension {4} ℚ K]

/-- **The splitting in `ℚ(i)`**: over `p` there are `g` primes, each of norm `p^f`, with `(g, f) = (1, 1)` at `p = 2`,
`(2, 1)` at `p ≡ 1 mod 4`, `(1, 2)` at `p ≡ 3 mod 4` (Mathlib's cyclotomic ramification theory). -/
theorem gauss_splitting (p : Nat.Primes) :
    (∀ P ∈ primesOver (span {((p : ℕ) : ℤ)}) (𝓞 K),
      absNorm P = (p : ℕ) ^ (span {((p : ℕ) : ℤ)}).inertiaDegIn (𝓞 K)) ∧
    (((p : ℕ) = 2 ∧ (primesOver (span {((p : ℕ) : ℤ)}) (𝓞 K)).ncard = 1 ∧
        (span {((p : ℕ) : ℤ)}).inertiaDegIn (𝓞 K) = 1) ∨
      ((p : ℕ) % 4 = 1 ∧ (primesOver (span {((p : ℕ) : ℤ)}) (𝓞 K)).ncard = 2 ∧
        (span {((p : ℕ) : ℤ)}).inertiaDegIn (𝓞 K) = 1) ∨
      ((p : ℕ) % 4 = 3 ∧ (primesOver (span {((p : ℕ) : ℤ)}) (𝓞 K)).ncard = 1 ∧
        (span {((p : ℕ) : ℤ)}).inertiaDegIn (𝓞 K) = 2)) := by
  obtain ⟨p, hp⟩ := p
  have := Fact.mk hp
  have : IsGalois ℚ K := IsCyclotomicExtension.isGalois {4} ℚ K
  refine ⟨fun P hP => ?_, ?_⟩
  · have := hP.1
    have := hP.2
    rw [← pow_inertiaDeg p P, inertiaDegIn_eq_inertiaDeg (span {(p : ℤ)}) P Gal(K/ℚ)]
  have hcount := ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn (span {(p : ℤ)}) (𝓞 K) Gal(K/ℚ)
  rw [IsGaloisGroup.card_eq_finrank Gal(K/ℚ) ℚ K, IsCyclotomicExtension.Rat.finrank 4 K] at hcount
  have htot : Nat.totient 4 = 2 := by decide
  rw [htot] at hcount
  by_cases h2 : p = 2
  · subst h2
    have : IsCyclotomicExtension {2 ^ (1 + 1)} ℚ K := by norm_num; exact hK
    left
    exact ⟨rfl, IsCyclotomicExtension.Rat.ncard_primesOver_of_prime_pow 2 1 K,
      IsCyclotomicExtension.Rat.inertiaDegIn_eq_of_prime_pow 2 1 K⟩
  · have hdvd : ¬ p ∣ 4 := by
      intro h
      have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 (hp.dvd_of_dvd_pow (show p ∣ 2 ^ 2 from h))
      exact h2 this
    have hf := IsCyclotomicExtension.Rat.inertiaDegIn_eq_of_not_dvd p K hdvd
    have he := IsCyclotomicExtension.Rat.ramificationIdxIn_eq_of_not_dvd p K hdvd
    rw [he, hf, one_mul] at hcount
    rw [hf]
    have hodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left h2
    have hcast : (p : ZMod 4) = ((p % 4 : ℕ) : ZMod 4) := (ZMod.natCast_mod p 4).symm
    rcases (by omega : p % 4 = 1 ∨ p % 4 = 3) with h | h
    · rw [hcast, h] at hcount ⊢
      have h1 : orderOf ((1 : ℕ) : ZMod 4) = 1 := by simp
      rw [h1, mul_one] at hcount
      exact Or.inr (Or.inl ⟨rfl, hcount, h1⟩)
    · rw [hcast, h] at hcount ⊢
      have h32 : ((3 : ℕ) : ZMod 4) ^ 2 = 1 := (by decide : (3 : Fin 4) ^ 2 = 1)
      have h31 : ((3 : ℕ) : ZMod 4) ≠ 1 := (by decide : (3 : Fin 4) ≠ 1)
      have h3 : orderOf ((3 : ℕ) : ZMod 4) = 2 := orderOf_eq_prime h32 h31
      rw [h3] at hcount
      exact Or.inr (Or.inr ⟨rfl, Nat.eq_of_mul_eq_mul_right (by norm_num : 0 < 2) (hcount.trans (one_mul 2).symm),
        h3⟩)

/-- **The local factor of `ζ_{ℚ(i)}` at `p` is that of `ζ(s) L(s, χ₄)`**: the product over the primes of `𝓞 K` above
`p` of `(1 − N(P)^{−s})⁻¹` is `(1 − p^{−s})⁻¹ (1 − χ₄(p) p^{−s})⁻¹`. -/
theorem prod_primesOver_eq_gaussLocal (p : Nat.Primes) (s : ℂ)
    [Fintype (primesOver (span {((p : ℕ) : ℤ)}) (𝓞 K))] :
    ∏ P : primesOver (span {((p : ℕ) : ℤ)}) (𝓞 K), (1 - ((absNorm P.1 : ℕ) : ℂ) ^ (-s))⁻¹ = gaussLocal p s := by
  obtain ⟨hnorm, hcase⟩ := gauss_splitting (K := K) p
  have hP : ∀ P : primesOver (span {((p : ℕ) : ℤ)}) (𝓞 K), (1 - ((absNorm P.1 : ℕ) : ℂ) ^ (-s))⁻¹ =
      (1 - ((p : ℂ) ^ (-s)) ^ (span {((p : ℕ) : ℤ)}).inertiaDegIn (𝓞 K))⁻¹ := by
    intro P
    rw [hnorm P.1 P.2, natCast_pow_cpow]
  rw [Finset.prod_congr rfl fun P _ => hP P, Finset.prod_const, Finset.card_univ, Fintype.card_eq_nat_card,
    Nat.card_coe_set_eq, gaussLocal, chiC_natCast]
  set x := (p : ℂ) ^ (-s)
  rcases hcase with ⟨h, hg, hf⟩ | ⟨h, hg, hf⟩ | ⟨h, hg, hf⟩
  · rw [hg, hf, h]
    simp
  · rw [hg, hf, ZMod.χ₄_nat_one_mod_four h]
    simp only [pow_one, Int.cast_one, one_mul, sq, mul_inv]
  · rw [hg, hf, ZMod.χ₄_nat_three_mod_four h]
    simp
    rw [← mul_inv]
    congr 1
    ring

/-- **The Euler product of `ζ_{ℚ(i)}`, regrouped by rational primes**, is the Euler product of `ζ(s) L(s, χ₄)`. -/
theorem dedekindZeta_hasProd_gaussLocal {s : ℂ} (hs : 1 < s.re) :
    HasProd (fun p : Nat.Primes => gaussLocal p s) (NumberField.dedekindZeta K s) := by
  have h := OAI.NumberTheory.Transcendence.Artin.Dedekind.euler K hs
  rw [← (Equiv.sigmaFiberEquiv (primeBelow K)).hasProd_iff] at h
  refine h.sigma fun p => ?_
  let : Fintype (primesOver (span {((p : ℕ) : ℤ)}) (𝓞 K)) :=
    (Algebra.QuasiFinite.finite_primesOver _).fintype
  let : Fintype {v : HeightOneSpectrum (𝓞 K) // primeBelow K v = p} := Fintype.ofEquiv _ (fiberEquiv p).symm
  have hprod : ∏ v : {v : HeightOneSpectrum (𝓞 K) // primeBelow K v = p},
      (1 - OAI.NumberTheory.Transcendence.Artin.Dedekind.weight K s v.1.asIdeal)⁻¹ = gaussLocal p s := by
    rw [← prod_primesOver_eq_gaussLocal (K := K) p s]
    exact Fintype.prod_equiv (fiberEquiv p) _ _ fun v => rfl
  have e := hasProd_fintype (fun v : {v : HeightOneSpectrum (𝓞 K) // primeBelow K v = p} =>
    (1 - OAI.NumberTheory.Transcendence.Artin.Dedekind.weight K s v.1.asIdeal)⁻¹)
  rw [hprod] at e
  exact e

/-- **`ζ_{ℚ(i)} = ζ · L(χ₄)`.** For `K = ℚ(i)` (any `4`-th cyclotomic field over `ℚ`) and `Re s > 1`, Mathlib's
`NumberField.dedekindZeta K s` is `ζ(s) L(s, χ₄)`: the `L`-function of the `ℤ²` rung is the Dedekind zeta function of
`ℚ(i) = ℤ[i] ⊗ ℚ`. -/
theorem dedekindZeta_eq_gaussLFun {s : ℂ} (hs : 1 < s.re) :
    NumberField.dedekindZeta K s = riemannZeta s * DirichletCharacter.LFunction chiC s :=
  (dedekindZeta_hasProd_gaussLocal hs).unique (gaussLFun_hasProd hs)

/-- `ζ(s) L(s, χ₄)` is holomorphic off `s = 1`. -/
theorem gaussLFun_differentiableOn : DifferentiableOn ℂ gaussLFun {1}ᶜ := fun s hs =>
  ((differentiableAt_riemannZeta hs).mul
    (DirichletCharacter.differentiableAt_LFunction chiC s (Or.inl hs))).differentiableWithinAt

/-- **`ζ(s) L(s, χ₄)` is a continuation of `ζ_{ℚ(i)}`** in the sense of the Formal Conjectures / OpenAI statement. -/
theorem gaussLFun_isDedekindZeta : RH.ERHBridge.FC.ERH.IsDedekindZeta K gaussLFun :=
  ⟨gaussLFun_differentiableOn, fun _ hs => (dedekindZeta_eq_gaussLFun hs).symm⟩

end Dedekind

/-- Mathlib's `CyclotomicField 4 ℚ` is a `4`-th cyclotomic extension of `ℚ`: the concrete `ℚ(i)`. -/
theorem isCyclotomicExtension_four : IsCyclotomicExtension {4} ℚ (CyclotomicField 4 ℚ) := by
  have : NeZero ((4 : ℕ) : ℚ) := ⟨by norm_num⟩
  exact CyclotomicField.isCyclotomicExtension 4 ℚ

attribute [local instance] isCyclotomicExtension_four

/-- **`ζ_{ℚ(i)} = ζ · L(χ₄)` for the concrete `ℚ(i) = CyclotomicField 4 ℚ`**, `Re s > 1`. -/
theorem dedekindZeta_cyclotomicField_four {s : ℂ} (hs : 1 < s.re) :
    NumberField.dedekindZeta (CyclotomicField 4 ℚ) s =
      riemannZeta s * DirichletCharacter.LFunction RH.Plans.DedekindGaussian.chiC s :=
  dedekindZeta_eq_gaussLFun hs

/-- **RH for `ℤ²` through `ζ_{ℚ(i)}`**: the strip zeros of `ζ(s) L(s, χ₄)` are on `Re s = ½` by OpenAI's ERH for
`ℚ(i)` (`dedekindZeta_criticalLine` through `RH.ERHBridge.fc_of_openai`), independently of `New.grh`. -/
theorem gaussLFun_zero_strip_dedekind {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 1) (hz : gaussLFun s = 0) :
    s.re = 1 / 2 :=
  RH.ERHBridge.fc_of_openai (CyclotomicField 4 ℚ) gaussLFun gaussLFun_isDedekindZeta s h0 h1 hz

/-- **No zero on `Re s ≥ 1`, `s ≠ 1`, through `ζ_{ℚ(i)}`** (`RH.DedekindLine`). -/
theorem gaussLFun_ne_zero_dedekind {s : ℂ} (hs : 1 ≤ s.re) (hs1 : s ≠ 1) : gaussLFun s ≠ 0 :=
  RH.DedekindLine.isDedekindZeta_ne_zero_of_one_le_re (CyclotomicField 4 ℚ) gaussLFun gaussLFun_isDedekindZeta
    hs hs1

/-! ## 4. The rungs `D₄`, `E8` and the photon at every rank -/

section Rungs

/-- The exponents of the photon are at most `n − 2` (for `n ≥ 2`). -/
theorem photonExps_le {n : ℕ} (hn : 2 ≤ n) (i : Fin n) : photonExps n i ≤ n - 2 := by
  unfold photonExps
  split_ifs with h
  · omega
  · omega

/-- The photon's exponent at a position `j < n − 1` is `j`. -/
theorem photonExps_of_lt {n j : ℕ} (hj : j < n - 1) : photonExps n ⟨j, by omega⟩ = j := by
  simp [photonExps, hj]

/-- The linear coefficient of the photon's Euler polynomial is minus the photon count. -/
theorem photon_eulerPoly_coeff_one {n : ℕ} (hn : 1 ≤ n) (p : ℕ) :
    (cycEulerPoly (photonExps n) p).coeff 1 = -(photonCount n p : ℤ) := by
  rw [cycEulerPoly_coeff_one, sum_pow_photonExps n hn, photonPoly_natCast]

/-- **The photon's `L`-function at rank `n`, on its ladder of lines.** Every zero of `∏ᵢ ζ(s − photonExps n i)` in a
strip `j < Re s < j + 1`, `j ≤ n − 2`, has `Re s = j + ½`; there is no zero with `Re s ≥ n − 1`. -/
theorem photon_rh {n : ℕ} (hn : 2 ≤ n) :
    (∀ j : ℕ, j < n - 1 → ∀ s : ℂ, (j : ℝ) < s.re → s.re < j + 1 → cycL (photonExps n) s = 0 → s.re = j + 1 / 2) ∧
    (∀ s : ℂ, ((n : ℝ) - 1) ≤ s.re → cycL (photonExps n) s ≠ 0) := by
  refine ⟨fun j hj s h0 h1 hz => ?_, fun s hs => cycL_ne_zero _ fun i => ?_⟩
  · have := cycL_zero_strip (photonExps n) ⟨j, by omega⟩ (s := s)
    rw [photonExps_of_lt hj] at this
    exact this h0 h1 hz
  · have h := photonExps_le hn i
    have h' : ((photonExps n i : ℕ) : ℝ) ≤ ((n - 2 : ℕ) : ℝ) := by exact_mod_cast h
    rw [Nat.cast_sub hn] at h'
    push_cast at h'
    linarith

/-- The `D₄` `L`-function: `ζ(s) ζ(s − 1)² ζ(s − 2)`. -/
theorem cycL_d4 (s : ℂ) :
    cycL (photonExps 4) s = riemannZeta s * riemannZeta (s - 1) ^ 2 * riemannZeta (s - 2) := by
  rw [cycL, RH.HurwitzShtuka.photonExps_four, Fin.prod_univ_four]
  simp
  ring

/-- The `E8` `L`-function: `ζ(s) ζ(s − 1) ζ(s − 2) ζ(s − 3)² ζ(s − 4) ζ(s − 5) ζ(s − 6)`. -/
theorem cycL_e8 (s : ℂ) :
    cycL e8Exps s = riemannZeta s * riemannZeta (s - 1) * riemannZeta (s - 2) * riemannZeta (s - 3) ^ 2 *
      riemannZeta (s - 4) * riemannZeta (s - 5) * riemannZeta (s - 6) := by
  rw [cycL, RH.HurwitzShtuka.e8Exps_eq, Fin.prod_univ_eight]
  simp
  ring

end Rungs

/-! ## 5. Each rung: its Frobenius equation determines its `L`-function, which satisfies RH -/

section Capstone

open RH.GaussianShtuka RH.HurwitzShtuka RH.CdBalance RH.AbsoluteShtuka RH.Plans.DedekindGaussian

/-- **`ℤ²`.** At every `p ≡ 1 mod 4` the Gaussian shtuka with `∞` as a leg; the Frobenius equation of its moduli (by
`1 ⊕ χ₄`); every Hecke eigenvalue is minus the linear coefficient of the Euler polynomial `(1 − X)(1 − χ₄(p) X)`, which
at every odd `p` is `det(1 − X · (1 ⊕ χ₄)(Frob_p))`; the Euler product is `ζ(s) L(s, χ₄)` on `Re s > 1`, which is the
Dedekind zeta function of `ℚ(i) = CyclotomicField 4 ℚ`; its strip zeros are on `Re s = ½`; no zero on `Re s ≥ 1`,
`s ≠ 1`. -/
theorem gauss_rung_rh :
    (∀ p (hp : p.Prime) (hp1 : p % 4 = 1),
        (gaussShtukaInf p hp hp1).leg = p ∧ (gaussShtukaInf p hp hp1).moduli = gaussModuli) ∧
    gaussModuli.FrobeniusEquation ∧
    (∀ (f : Fin 1 → ℚ) (a : ℕ → ℚ), gaussModuli.IsEigen f a → ∀ p, p.Prime →
        a p = -((gaussEulerPoly p).coeff 1 : ℚ)) ∧
    (∀ (p : ℕ) (σ : Field.absoluteGaloisGroup ℚ), p.Prime → p ≠ 2 → IsFrobeniusAt σ p →
        (gaussRep σ).charpolyRev = (gaussEulerPoly p).map (Int.castRingHom (PadicAlgCl 2))) ∧
    (∀ s : ℂ, 1 < s.re → HasProd (fun p : Nat.Primes =>
        (((gaussEulerPoly p).map (Int.castRingHom ℂ)).eval ((p : ℂ) ^ (-s)))⁻¹)
        (riemannZeta s * DirichletCharacter.LFunction chiC s)) ∧
    (∀ s : ℂ, 1 < s.re →
        NumberField.dedekindZeta (CyclotomicField 4 ℚ) s = riemannZeta s * DirichletCharacter.LFunction chiC s) ∧
    (∀ s : ℂ, 0 < s.re → s.re < 1 → riemannZeta s * DirichletCharacter.LFunction chiC s = 0 → s.re = 1 / 2) ∧
    (∀ s : ℂ, 1 ≤ s.re → s ≠ 1 → riemannZeta s * DirichletCharacter.LFunction chiC s ≠ 0) :=
  ⟨fun _ _ _ => ⟨rfl, rfl⟩, gaussModuli_frobeniusEquation, fun _ _ h _ hp => gauss_eigen_eq_coeff h hp,
    fun _ _ hp hp2 hσ => charpolyRev_gaussRep_frob hp hp2 hσ, fun _ hs => gaussLFun_hasProd_eulerPoly hs,
    fun _ hs => dedekindZeta_cyclotomicField_four hs,
    fun _ h0 h1 hz => gaussLFun_zero_strip h0 h1 hz, fun _ hs hs1 => gaussLFun_ne_zero hs hs1⟩

/-- **`D₄`.** At every odd `p` the `D₄` shtuka with `∞` as a leg; the Frobenius equation of its moduli (by
`ε⁰ ⊕ ε¹ ⊕ ε² ⊕ ε¹`); every Hecke eigenvalue `(p + 1)²` is minus the linear coefficient of the Euler polynomial
`∏ (1 − p^{eᵢ} X)`, which at every prime `p ≠ ℓ` is `det(1 − X · ρ_ℓ(Frob_p))`; the Euler product is
`ζ(s) ζ(s − 1)² ζ(s − 2)` on `Re s > 3`; its zeros in `j < Re s < j + 1` are on `Re s = j + ½` (`j = 0, 1, 2`); no zero
on `Re s ≥ 3`. -/
theorem d4_rung_rh :
    (∀ p (hp : p.Prime) (hp2 : p ≠ 2),
        (d4ShtukaInf p hp hp2).leg = p ∧ (d4ShtukaInf p hp hp2).moduli = d4Moduli) ∧
    d4Moduli.FrobeniusEquation ∧
    (∀ (f : Fin 1 → ℚ) (a : ℕ → ℚ), d4Moduli.IsEigen f a → ∀ p, p.Prime →
        a p = -((cycEulerPoly (photonExps 4) p).coeff 1 : ℚ)) ∧
    (∀ (ℓ : ℕ) [Fact ℓ.Prime] (p : ℕ) (σ : Field.absoluteGaloisGroup ℚ), p.Prime → p ≠ ℓ → IsFrobeniusAt σ p →
        (diagCyc ℓ (photonExps 4) σ : Matrix (Fin 4) (Fin 4) (PadicAlgCl ℓ)).charpolyRev =
          (cycEulerPoly (photonExps 4) p).map (Int.castRingHom (PadicAlgCl ℓ))) ∧
    (∀ s : ℂ, 3 < s.re → HasProd (fun p : Nat.Primes =>
        (((cycEulerPoly (photonExps 4) p).map (Int.castRingHom ℂ)).eval ((p : ℂ) ^ (-s)))⁻¹)
        (riemannZeta s * riemannZeta (s - 1) ^ 2 * riemannZeta (s - 2))) ∧
    (∀ j : ℕ, j ≤ 2 → ∀ s : ℂ, (j : ℝ) < s.re → s.re < j + 1 →
        riemannZeta s * riemannZeta (s - 1) ^ 2 * riemannZeta (s - 2) = 0 → s.re = j + 1 / 2) ∧
    (∀ s : ℂ, 3 ≤ s.re → riemannZeta s * riemannZeta (s - 1) ^ 2 * riemannZeta (s - 2) ≠ 0) := by
  refine ⟨fun _ _ _ => ⟨rfl, rfl⟩, d4Moduli_frobeniusEquation, fun _ _ h p hp => ?_,
    fun ℓ _ _ _ hp hpl hσ => charpolyRev_diagCyc_frob ℓ _ hp hpl hσ, fun s hs => ?_,
    fun j hj s h0 h1 hz => ?_, fun s hs => ?_⟩
  · rw [d4Moduli_eigen h hp, photon_eulerPoly_coeff_one (by norm_num)]
    simp
  · rw [← cycL_d4]
    refine cycL_hasProd_eulerPoly _ fun i => ?_
    have := photonExps_le (n := 4) (by norm_num) i
    have h' : ((photonExps 4 i : ℕ) : ℝ) ≤ 2 := by exact_mod_cast this
    linarith
  · rw [← cycL_d4] at hz
    exact (photon_rh (n := 4) (by norm_num)).1 j (by omega) s h0 h1 hz
  · rw [← cycL_d4]
    exact (photon_rh (n := 4) (by norm_num)).2 s (by norm_num; linarith)

/-- **`E8`.** At every prime `p` the `E8` shtuka with `∞` as a leg; the Frobenius equation of its moduli
(`globalHolonomy_rank8`, by `ε⁰ ⊕ ⋯ ⊕ ε⁶ ⊕ ε³`); every Hecke eigenvalue `e8Neighbours p` is minus the linear coefficient
of the Euler polynomial, which at every prime `p ≠ ℓ` is `det(1 − X · ρ_ℓ(Frob_p))`; the Euler product is
`ζ(s) ζ(s − 1) ζ(s − 2) ζ(s − 3)² ζ(s − 4) ζ(s − 5) ζ(s − 6)` on `Re s > 7`; its zeros in `j < Re s < j + 1` are on
`Re s = j + ½` (`j = 0, …, 6`); no zero on `Re s ≥ 7`. -/
theorem e8_rung_rh :
    (∀ p (hp : p.Prime), (e8ShtukaInf p hp).leg = p ∧ (e8ShtukaInf p hp).moduli = ofGenus rank8) ∧
    (ofGenus rank8).FrobeniusEquation ∧
    (∀ (f : rank8.ι → ℚ) (a : ℕ → ℚ), (ofGenus rank8).IsEigen f a → ∀ p, p.Prime →
        a p = -((cycEulerPoly e8Exps p).coeff 1 : ℚ)) ∧
    (∀ (ℓ : ℕ) [Fact ℓ.Prime] (p : ℕ) (σ : Field.absoluteGaloisGroup ℚ), p.Prime → p ≠ ℓ → IsFrobeniusAt σ p →
        (diagCyc ℓ e8Exps σ : Matrix (Fin 8) (Fin 8) (PadicAlgCl ℓ)).charpolyRev =
          (cycEulerPoly e8Exps p).map (Int.castRingHom (PadicAlgCl ℓ))) ∧
    (∀ s : ℂ, 7 < s.re → HasProd (fun p : Nat.Primes =>
        (((cycEulerPoly e8Exps p).map (Int.castRingHom ℂ)).eval ((p : ℂ) ^ (-s)))⁻¹) (cycL e8Exps s)) ∧
    (∀ s : ℂ, cycL e8Exps s = riemannZeta s * riemannZeta (s - 1) * riemannZeta (s - 2) * riemannZeta (s - 3) ^ 2 *
      riemannZeta (s - 4) * riemannZeta (s - 5) * riemannZeta (s - 6)) ∧
    (∀ j : ℕ, j ≤ 6 → ∀ s : ℂ, (j : ℝ) < s.re → s.re < j + 1 → cycL e8Exps s = 0 → s.re = j + 1 / 2) ∧
    (∀ s : ℂ, 7 ≤ s.re → cycL e8Exps s ≠ 0) := by
  refine ⟨fun _ _ => ⟨rfl, rfl⟩, globalHolonomy_rank8, fun _ _ h p hp => ?_,
    fun ℓ _ _ _ hp hpl hσ => charpolyRev_diagCyc_frob ℓ _ hp hpl hσ, fun s hs => ?_, cycL_e8,
    fun j hj s h0 h1 hz => ?_, fun s hs => ?_⟩
  · rw [rank8_only_photon h p hp, ← photonExps_eight, photon_eulerPoly_coeff_one (by norm_num)]
    simp
  · refine cycL_hasProd_eulerPoly _ fun i => ?_
    have := photonExps_le (n := 8) (by norm_num) i
    rw [photonExps_eight] at this
    have h' : ((e8Exps i : ℕ) : ℝ) ≤ 6 := by exact_mod_cast this
    linarith
  · rw [← photonExps_eight] at hz
    exact (photon_rh (n := 8) (by norm_num)).1 j (by omega) s h0 h1 hz
  · rw [← photonExps_eight]
    exact (photon_rh (n := 8) (by norm_num)).2 s (by norm_num; linarith)

/-- **The photon at every rank `8k`.** In every member `S` of the family the constant vector is a Hecke eigenvector with
eigenvalue `photonCount (8k) p`; that eigensystem has its Galois representation `R_{8k} = ⊕ ε^{photonExps}`; the eigenvalue
is minus the linear coefficient of the Euler polynomial, which at every prime `p ≠ ℓ` is `det(1 − X · R_{8k}(Frob_p))`;
the Euler product is `∏ᵢ ζ(s − photonExps (8k) i)` on `Re s > 8k − 1`; its zeros in `j < Re s < j + 1`, `j ≤ 8k − 2`,
are on `Re s = j + ½` (the centre `j = 4k − 1`, doubled, on `Re s = (8k − 1)/2`); off the integers its zeros are exactly
the shifted critical zeros of `ζ`; no zero on `Re s ≥ 8k − 1`. -/
theorem photon_rung_rh (k : ℕ) (hk : 1 ≤ k) :
    (∀ S : Shtuka k, IsHeckeEigen S.G (fun _ => 1) (fun p => (photonCount (8 * k) p : ℚ))) ∧
    HasGaloisRep (8 * k) (fun p => (photonCount (8 * k) p : ℚ)) ∧
    (∀ p, (photonCount (8 * k) p : ℤ) = -(cycEulerPoly (photonExps (8 * k)) p).coeff 1) ∧
    (∀ (ℓ : ℕ) [Fact ℓ.Prime] (p : ℕ) (σ : Field.absoluteGaloisGroup ℚ), p.Prime → p ≠ ℓ → IsFrobeniusAt σ p →
        (diagCyc ℓ (photonExps (8 * k)) σ : Matrix (Fin (8 * k)) (Fin (8 * k)) (PadicAlgCl ℓ)).charpolyRev =
          (cycEulerPoly (photonExps (8 * k)) p).map (Int.castRingHom (PadicAlgCl ℓ))) ∧
    (∀ s : ℂ, ((8 * k : ℕ) : ℝ) - 1 < s.re → HasProd (fun p : Nat.Primes =>
        (((cycEulerPoly (photonExps (8 * k)) p).map (Int.castRingHom ℂ)).eval ((p : ℂ) ^ (-s)))⁻¹)
        (cycL (photonExps (8 * k)) s)) ∧
    (∀ j : ℕ, j < 8 * k - 1 → ∀ s : ℂ, (j : ℝ) < s.re → s.re < j + 1 →
        cycL (photonExps (8 * k)) s = 0 → s.re = j + 1 / 2) ∧
    (∀ s : ℂ, (∀ m : ℤ, s ≠ m) → (cycL (photonExps (8 * k)) s = 0 ↔
        ∃ j, ∃ ρ : ℂ, riemannZeta ρ = 0 ∧ ρ.re = 1 / 2 ∧ s = ρ + photonExps (8 * k) j)) ∧
    (∀ s : ℂ, ((8 * k : ℕ) : ℝ) - 1 ≤ s.re → cycL (photonExps (8 * k)) s ≠ 0) := by
  have hn : 2 ≤ 8 * k := by omega
  refine ⟨isHeckeEigen_photon, hasGaloisRep_photon (8 * k) (by omega), fun p => ?_,
    fun ℓ _ _ _ hp hpl hσ => charpolyRev_diagCyc_frob ℓ _ hp hpl hσ, fun s hs => ?_,
    (photon_rh hn).1, fun s hs => cycL_zeros _ hs, (photon_rh hn).2⟩
  · rw [photon_eulerPoly_coeff_one (by omega), neg_neg]
  · refine cycL_hasProd_eulerPoly _ fun i => ?_
    have := photonExps_le hn i
    have h' : ((photonExps (8 * k) i : ℕ) : ℝ) ≤ ((8 * k - 2 : ℕ) : ℝ) := by exact_mod_cast this
    rw [Nat.cast_sub hn] at h'
    push_cast at h' hs ⊢
    linarith

/-- **The shtuka and the Riemann hypothesis: the doubling run `ℤ² → D₄ → E8` and the photon at every rank `8k`, with no
hypothesis.** For each rung: the absolute shtuka with `∞` as a leg at its primes and the Frobenius equation of its moduli;
every Hecke eigenvalue is minus the linear coefficient of an Euler polynomial over `ℤ`, and that polynomial is the
Frobenius determinant `det(1 − X · ρ(Frob_p))` of the rung's Galois representation (`1 ⊕ χ₄` at odd `p`; `⊕ εᵉ` at every
`p ≠ ℓ`, every `ℓ`); so the Euler product of the rung is its `L`-function: `ζ(s) L(s, χ₄) = ζ_{ℚ(i)}(s)` for `ℤ²`,
`ζ(s) ζ(s − 1)² ζ(s − 2)` for `D₄`, `ζ(s) ⋯ ζ(s − 6) · ζ(s − 3)` for `E8`, `∏ᵢ ζ(s − photonExps (8k) i)` for the photon.
Each `L`-function satisfies the Riemann hypothesis on its shifted lines: its zeros in `j < Re s < j + 1` lie on
`Re s = j + ½` (OpenAI's `riemannHypothesis`; for `χ₄`, grh-compact's `New.grh`), and it has no zero right of its last
line.

At rank 16 the second eigensystem (`mu16`) has the representation `ρ_Δ ⊗ (1 ⊕ ε ⊕ ε² ⊕ ε³) ⊕ ⋯`, so its `L`-function
would contain `L(Δ, s − j)`, `j = 0, …, 3`; RH for `L(Δ, s)` is not in the tree, and rank 16 beyond the photon is not
claimed here. -/
theorem shtuka_rh :
    -- `ℤ²`
    ((∀ p (hp : p.Prime) (hp1 : p % 4 = 1),
          (gaussShtukaInf p hp hp1).leg = p ∧ (gaussShtukaInf p hp hp1).moduli = gaussModuli) ∧
      gaussModuli.FrobeniusEquation ∧
      (∀ (f : Fin 1 → ℚ) (a : ℕ → ℚ), gaussModuli.IsEigen f a → ∀ p, p.Prime →
          a p = -((gaussEulerPoly p).coeff 1 : ℚ)) ∧
      (∀ (p : ℕ) (σ : Field.absoluteGaloisGroup ℚ), p.Prime → p ≠ 2 → IsFrobeniusAt σ p →
          (gaussRep σ).charpolyRev = (gaussEulerPoly p).map (Int.castRingHom (PadicAlgCl 2))) ∧
      (∀ s : ℂ, 1 < s.re → HasProd (fun p : Nat.Primes =>
          (((gaussEulerPoly p).map (Int.castRingHom ℂ)).eval ((p : ℂ) ^ (-s)))⁻¹)
          (riemannZeta s * DirichletCharacter.LFunction chiC s)) ∧
      (∀ s : ℂ, 1 < s.re →
          NumberField.dedekindZeta (CyclotomicField 4 ℚ) s = riemannZeta s * DirichletCharacter.LFunction chiC s) ∧
      (∀ s : ℂ, 0 < s.re → s.re < 1 → riemannZeta s * DirichletCharacter.LFunction chiC s = 0 → s.re = 1 / 2) ∧
      (∀ s : ℂ, 1 ≤ s.re → s ≠ 1 → riemannZeta s * DirichletCharacter.LFunction chiC s ≠ 0)) ∧
    -- `D₄`
    ((∀ p (hp : p.Prime) (hp2 : p ≠ 2),
          (d4ShtukaInf p hp hp2).leg = p ∧ (d4ShtukaInf p hp hp2).moduli = d4Moduli) ∧
      d4Moduli.FrobeniusEquation ∧
      (∀ (f : Fin 1 → ℚ) (a : ℕ → ℚ), d4Moduli.IsEigen f a → ∀ p, p.Prime →
          a p = -((cycEulerPoly (photonExps 4) p).coeff 1 : ℚ)) ∧
      (∀ (ℓ : ℕ) [Fact ℓ.Prime] (p : ℕ) (σ : Field.absoluteGaloisGroup ℚ), p.Prime → p ≠ ℓ → IsFrobeniusAt σ p →
          (diagCyc ℓ (photonExps 4) σ : Matrix (Fin 4) (Fin 4) (PadicAlgCl ℓ)).charpolyRev =
            (cycEulerPoly (photonExps 4) p).map (Int.castRingHom (PadicAlgCl ℓ))) ∧
      (∀ s : ℂ, 3 < s.re → HasProd (fun p : Nat.Primes =>
          (((cycEulerPoly (photonExps 4) p).map (Int.castRingHom ℂ)).eval ((p : ℂ) ^ (-s)))⁻¹)
          (riemannZeta s * riemannZeta (s - 1) ^ 2 * riemannZeta (s - 2))) ∧
      (∀ j : ℕ, j ≤ 2 → ∀ s : ℂ, (j : ℝ) < s.re → s.re < j + 1 →
          riemannZeta s * riemannZeta (s - 1) ^ 2 * riemannZeta (s - 2) = 0 → s.re = j + 1 / 2) ∧
      (∀ s : ℂ, 3 ≤ s.re → riemannZeta s * riemannZeta (s - 1) ^ 2 * riemannZeta (s - 2) ≠ 0)) ∧
    -- `E8`
    ((∀ p (hp : p.Prime), (e8ShtukaInf p hp).leg = p ∧ (e8ShtukaInf p hp).moduli = ofGenus rank8) ∧
      (ofGenus rank8).FrobeniusEquation ∧
      (∀ (f : rank8.ι → ℚ) (a : ℕ → ℚ), (ofGenus rank8).IsEigen f a → ∀ p, p.Prime →
          a p = -((cycEulerPoly e8Exps p).coeff 1 : ℚ)) ∧
      (∀ (ℓ : ℕ) [Fact ℓ.Prime] (p : ℕ) (σ : Field.absoluteGaloisGroup ℚ), p.Prime → p ≠ ℓ → IsFrobeniusAt σ p →
          (diagCyc ℓ e8Exps σ : Matrix (Fin 8) (Fin 8) (PadicAlgCl ℓ)).charpolyRev =
            (cycEulerPoly e8Exps p).map (Int.castRingHom (PadicAlgCl ℓ))) ∧
      (∀ s : ℂ, 7 < s.re → HasProd (fun p : Nat.Primes =>
          (((cycEulerPoly e8Exps p).map (Int.castRingHom ℂ)).eval ((p : ℂ) ^ (-s)))⁻¹) (cycL e8Exps s)) ∧
      (∀ s : ℂ, cycL e8Exps s = riemannZeta s * riemannZeta (s - 1) * riemannZeta (s - 2) * riemannZeta (s - 3) ^ 2 *
        riemannZeta (s - 4) * riemannZeta (s - 5) * riemannZeta (s - 6)) ∧
      (∀ j : ℕ, j ≤ 6 → ∀ s : ℂ, (j : ℝ) < s.re → s.re < j + 1 → cycL e8Exps s = 0 → s.re = j + 1 / 2) ∧
      (∀ s : ℂ, 7 ≤ s.re → cycL e8Exps s ≠ 0)) ∧
    -- the photon at every rank `8k`
    (∀ k : ℕ, 1 ≤ k →
      (∀ S : Shtuka k, IsHeckeEigen S.G (fun _ => 1) (fun p => (photonCount (8 * k) p : ℚ))) ∧
      HasGaloisRep (8 * k) (fun p => (photonCount (8 * k) p : ℚ)) ∧
      (∀ p, (photonCount (8 * k) p : ℤ) = -(cycEulerPoly (photonExps (8 * k)) p).coeff 1) ∧
      (∀ (ℓ : ℕ) [Fact ℓ.Prime] (p : ℕ) (σ : Field.absoluteGaloisGroup ℚ), p.Prime → p ≠ ℓ → IsFrobeniusAt σ p →
          (diagCyc ℓ (photonExps (8 * k)) σ : Matrix (Fin (8 * k)) (Fin (8 * k)) (PadicAlgCl ℓ)).charpolyRev =
            (cycEulerPoly (photonExps (8 * k)) p).map (Int.castRingHom (PadicAlgCl ℓ))) ∧
      (∀ s : ℂ, ((8 * k : ℕ) : ℝ) - 1 < s.re → HasProd (fun p : Nat.Primes =>
          (((cycEulerPoly (photonExps (8 * k)) p).map (Int.castRingHom ℂ)).eval ((p : ℂ) ^ (-s)))⁻¹)
          (cycL (photonExps (8 * k)) s)) ∧
      (∀ j : ℕ, j < 8 * k - 1 → ∀ s : ℂ, (j : ℝ) < s.re → s.re < j + 1 →
          cycL (photonExps (8 * k)) s = 0 → s.re = j + 1 / 2) ∧
      (∀ s : ℂ, (∀ m : ℤ, s ≠ m) → (cycL (photonExps (8 * k)) s = 0 ↔
          ∃ j, ∃ ρ : ℂ, riemannZeta ρ = 0 ∧ ρ.re = 1 / 2 ∧ s = ρ + photonExps (8 * k) j)) ∧
      (∀ s : ℂ, ((8 * k : ℕ) : ℝ) - 1 ≤ s.re → cycL (photonExps (8 * k)) s ≠ 0)) :=
  ⟨gauss_rung_rh, d4_rung_rh, e8_rung_rh, photon_rung_rh⟩

end Capstone

end RH.ShtukaRH
