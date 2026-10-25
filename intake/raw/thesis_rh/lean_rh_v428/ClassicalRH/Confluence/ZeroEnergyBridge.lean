import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# `ZeroEnergyBridge` — the pole leg is the zero-energy state of `−∂² + s²`

Ledger (`proof.md`, "THE TWO THEOREMS, RUN — ONE SYMBOL, TWO CLASSICAL SKELETONS, ONE
EXACT BRIDGE", 2026-07-02, night; Tom: "run the two theorems"): the σ = ½ confluence's
Theorem 2 skeleton (critical coupling) rests on one algebraic fact, stated there as
"THE EXACT BRIDGE IDENTITY":

> "**(−d²/dw² + ¼)·e^{−w/2} = 0** — the pole leg is the exact ZERO-ENERGY state of the free
> operator at the first tower mode s₀ = ½. This is WHY the ghost aligns with the mirror
> charge (measured 0.9955 → 0.99999): the well's bound state and the pole leg solve the
> same equation at threshold." (`proof.md`, "THE TWO THEOREMS, RUN", 2026-07-02)

and confirmed the same night at script 97 ("97 LANDED — THE SZEGŐ PREDICTION FAILED, AND
THE FAILURE COLLAPSED THE TWO THEOREMS INTO ONE"): "**The zero-energy bridge identity
PASSED** (symbolic 0, exact)." The mode positions `s_m = 2m + ½` (`m ≥ 0`) are the
Matsubara tower read off the archimedean term in "THE TUROK STRUCTURE LANDS EXACTLY"
(2026-07-02, day): "the archimedean term is a Matsubara tower whose mode positions
`s_m = 2m + ½` are the trivial zeros' distances from the line" — the pole leg `e^{−w/2}`
sits at the first rung `m = 0`, i.e. `s₀ = ½`.

This file proves the identity literally, first at `s₀ = ½` (`zero_energy_pole_leg`, exactly
the stated form `(−d²/dw² + ¼)e^{−w/2} = 0`, written as the equivalent positive statement
`f''(w) = ¼·f(w)`) and then for the whole tower `s_m = 2m + ½` at once, indeed for
*every* real `s` (`zero_energy_general`): `f''(w) = s²·f(w)` for `f(t) = e^{−st}`, i.e.
`(−d²/dw² + s²)·e^{−sw} = 0`. Both are elementary calculus — two applications of the chain
rule for `Real.exp` composed with a linear function — with no numerical approximation.

## Contents

* `hasDerivAt_exp_neg_half` — pointwise first derivative of the pole leg: `HasDerivAt
  (fun t => Real.exp (−t/2)) (Real.exp (−t/2) · (−½)) t`, built from `hasDerivAt_id'`,
  `HasDerivAt.const_mul`, and `HasDerivAt.exp`.
* `deriv_exp_neg_half` — the same fact at function level: `deriv (fun t => exp(−t/2)) = fun
  t => exp(−t/2) · (−½)`, by `funext` against `hasDerivAt_exp_neg_half`.
* `zero_energy_pole_leg` — **(a)**, the target identity at `s₀ = ½`: differentiating
  `deriv_exp_neg_half` a second time (via `HasDerivAt.mul_const`) and clearing signs with
  `ring` gives `deriv (deriv (fun t => exp(−t/2))) w = ¼ · exp(−w/2)`.
* `hasDerivAt_exp_linear`, `deriv_exp_linear` — the same two steps for the general linear
  exponent `fun t => Real.exp (−(s·t))`, any `s : ℝ`.
* `zero_energy_general` — **(b)**, the tower-mode version: `deriv (deriv (fun t =>
  exp(−(s·t)))) w = s² · exp(−(s·w))` for every `s w : ℝ`, covering every rung
  `s_m = 2m + ½` of the Matsubara tower (and every other real `s`) at once.
* `zero_energy_pole_leg_eq_general_half` — the two identities are not merely analogous: the
  functions being differentiated in (a) and (b) at `s = ½` are literally equal
  (`−((½)·t) = −t/2`), so (a) is machine-checked to be the `s = ½` member of the family
  (b) names — the "first tower mode" reading of the ledger quote, verified rather than
  asserted.

## Source pointers

- `Mathlib.Analysis.SpecialFunctions.ExpDeriv` — `Real.hasDerivAt_exp`, `HasDerivAt.exp`
  (composition of `HasDerivAt` with `Real.exp`).
- `Mathlib.Analysis.Calculus.Deriv.Basic` — `hasDerivAt_id'`, `HasDerivAt.deriv`.
- `Mathlib.Analysis.Calculus.Deriv.Mul` — `HasDerivAt.const_mul`, `HasDerivAt.mul_const`.
- `../../proof.md`, "THE TWO THEOREMS, RUN — ONE SYMBOL, TWO CLASSICAL SKELETONS, ONE EXACT
  BRIDGE" and "97 LANDED — THE SZEGŐ PREDICTION FAILED, AND THE FAILURE COLLAPSED THE TWO
  THEOREMS INTO ONE" (2026-07-02) — the informal statements formalized here.
- `../../proof.md`, "THE TUROK STRUCTURE LANDS EXACTLY" (2026-07-02, day) — the Matsubara
  tower mode positions `s_m = 2m + ½`.
- Sibling module: `ClassicalRH/Confluence/RankOneInterlacing.lean` formalizes the OTHER half
  of the same ledger entry (the rank-one interlacing collapse of Theorem 1 into Theorem 2);
  this file is the zero-energy bridge identity underlying Theorem 2 itself.
-/

namespace ClassicalRH.Confluence.ZeroEnergyBridge

/-! ## (a) The pole leg at the first tower mode `s₀ = ½` -/

/-- Pointwise first derivative of the pole leg `e^{−t/2}`: `HasDerivAt (fun t => Real.exp
(−t/2)) (Real.exp (−t/2) · (−½)) t`. Built by identifying `fun t => −t/2` with `fun t =>
(−½) · t` (a `HasDerivAt.const_mul` instance of the identity, `hasDerivAt_id'`) and
composing with `Real.exp` via `HasDerivAt.exp`. -/
theorem hasDerivAt_exp_neg_half (t : ℝ) :
    HasDerivAt (fun t : ℝ => Real.exp (-t / 2)) (Real.exp (-t / 2) * (-(1 / 2 : ℝ))) t := by
  have hlin : HasDerivAt (fun t : ℝ => -t / 2) (-(1 / 2 : ℝ)) t := by
    have h := (hasDerivAt_id' (𝕜 := ℝ) t).const_mul (-(1 / 2 : ℝ))
    simp only [mul_one] at h
    have heq : (fun y : ℝ => -(1 / 2 : ℝ) * y) = fun y : ℝ => -y / 2 := by funext y; ring
    rwa [heq] at h
  exact hlin.exp

/-- The pole leg's first derivative at function level: `deriv (fun t => Real.exp (−t/2)) =
fun t => Real.exp (−t/2) · (−½)`, by `funext` against the pointwise fact
`hasDerivAt_exp_neg_half`. -/
theorem deriv_exp_neg_half :
    deriv (fun t : ℝ => Real.exp (-t / 2)) = fun t => Real.exp (-t / 2) * (-(1 / 2 : ℝ)) :=
  funext fun t => (hasDerivAt_exp_neg_half t).deriv

/-- **(a) The zero-energy bridge identity at the first tower mode `s₀ = ½`**
(`proof.md`, "THE TWO THEOREMS, RUN"): `(−d²/dw² + ¼)·e^{−w/2} = 0`, i.e.
`deriv (deriv (fun t => Real.exp (−t/2))) w = ¼ · Real.exp (−w/2)` — the pole leg is the
exact zero-energy state of `−∂² + ¼`. Proved by differentiating `deriv_exp_neg_half` a
second time (`HasDerivAt.mul_const`) and clearing the sign `(−½)·(−½) = ¼` with `ring`. -/
theorem zero_energy_pole_leg (w : ℝ) :
    deriv (deriv (fun t => Real.exp (-t / 2))) w = (1 / 4 : ℝ) * Real.exp (-w / 2) := by
  rw [deriv_exp_neg_half]
  have hfinal := (hasDerivAt_exp_neg_half w).mul_const (-(1 / 2 : ℝ))
  rw [hfinal.deriv]
  ring

/-! ## (b) The general tower-mode version, every `s : ℝ` -/

/-- Pointwise first derivative of the general tower mode `e^{−st}`: `HasDerivAt (fun t =>
Real.exp (−(s·t))) (Real.exp (−(s·t)) · (−s)) t`. Same construction as
`hasDerivAt_exp_neg_half`, with the constant `−½` replaced by the general `−s`. -/
theorem hasDerivAt_exp_linear (s t : ℝ) :
    HasDerivAt (fun t : ℝ => Real.exp (-(s * t))) (Real.exp (-(s * t)) * (-s)) t := by
  have hlin : HasDerivAt (fun t : ℝ => -(s * t)) (-s) t := by
    have h := (hasDerivAt_id' (𝕜 := ℝ) t).const_mul (-s)
    simp only [mul_one] at h
    have heq : (fun x : ℝ => -s * x) = fun x : ℝ => -(s * x) := by funext x; ring
    rwa [heq] at h
  exact hlin.exp

/-- The general tower mode's first derivative at function level: `deriv (fun t => Real.exp
(−(s·t))) = fun t => Real.exp (−(s·t)) · (−s)`. -/
theorem deriv_exp_linear (s : ℝ) :
    deriv (fun t : ℝ => Real.exp (-(s * t))) = fun t => Real.exp (-(s * t)) * (-s) :=
  funext fun t => (hasDerivAt_exp_linear s t).deriv

/-- **(b) The zero-energy bridge identity, every tower mode at once** (`proof.md`, "THE TWO
THEOREMS, RUN": the Matsubara tower has mode positions `s_m = 2m + ½`, `m ≥ 0` — "THE TUROK
STRUCTURE LANDS EXACTLY"): for every `s : ℝ`, `(−d²/dw² + s²)·e^{−sw} = 0`, i.e.
`deriv (deriv (fun t => Real.exp (−(s·t)))) w = s² · Real.exp (−(s·w))`. Same two-step
differentiation as `zero_energy_pole_leg`, with `−s` in place of `−½`; `(−s)·(−s) = s²` by
`ring`. Specializing `s := s_m = 2m + ½` recovers the zero-energy statement at every rung of
the tower; `s := ½` (`m = 0`) recovers the pole leg exactly
(`zero_energy_pole_leg_eq_general_half`). -/
theorem zero_energy_general (s : ℝ) : ∀ w : ℝ,
    deriv (deriv (fun t => Real.exp (-(s * t)))) w = s ^ 2 * Real.exp (-(s * w)) := by
  intro w
  rw [deriv_exp_linear s]
  have hfinal := (hasDerivAt_exp_linear s w).mul_const (-s)
  rw [hfinal.deriv]
  ring

/-! ## The two identities are one family, machine-checked -/

/-- **(a) is the `s = ½` member of family (b), on the nose.** The functions differentiated
in `zero_energy_pole_leg` and in `zero_energy_general (1/2)` are literally equal
(`−((½)·t) = −t/2`, closed by `ring` under the `Real.exp` congruence), so their double
derivatives at any `w` agree. This is the machine-checked form of the ledger's "the pole
leg is the exact zero-energy state ... at the first tower mode `s₀ = ½`": `s₀ = ½` is not
an analogy, it is the same function. -/
theorem zero_energy_pole_leg_eq_general_half (w : ℝ) :
    deriv (deriv (fun t => Real.exp (-t / 2))) w
      = deriv (deriv (fun t => Real.exp (-((1 / 2 : ℝ) * t)))) w := by
  have hfe : (fun t : ℝ => Real.exp (-t / 2)) = fun t : ℝ => Real.exp (-((1 / 2 : ℝ) * t)) := by
    funext t; congr 1; ring
  rw [hfe]

end ClassicalRH.Confluence.ZeroEnergyBridge
