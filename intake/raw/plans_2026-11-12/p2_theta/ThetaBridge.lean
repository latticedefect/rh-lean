/-
Copyright (c) 2026 the Brandt-FCC-Kerr framework authors.
Released under Apache 2.0 license.
-/
import Vendor.Nov01.Polya
import SpherePacking.ModularForms.DimensionFormulas
import SpherePacking.ModularForms.JacobiTheta
import SpherePacking.ModularForms.Lv1Lv2Identities
import SpherePacking.ForMathlib.ExpBounds
import Mathlib.NumberTheory.ModularForms.JacobiTheta.OneVariable

/-!
# `RH.Thesis.ThetaBridge` — the two corpora share the theta function, so its theorems transfer

**REBUILD RULE (verbatim, binds this file).** SEARCH SPHERE PACKING FIRST — the vendored
Sphere-Packing-Lean corpus (and Mathlib under it) almost always already contains or has
REDUCED what you are about to build. Before any build, derivation, or agent dispatch:
(1) search the corpus under MATHEMATICAL names (not our project names — the nomenclature
differs); (2) name the corpus file whose reduction the work stands on; (3) if no file can be
named, the search has not happened — stop and search. Absence claims require an exhaustive
SHOWN search (terms listed). THE THIRD CORPUS: our own sibling namespaces — `ClassicalRH/`,
`RiemannHypothesis/`, `PrimeNumberTheoremAnd/` — are corpora under the SAME rule.

## The identity, and why it was worth testing

`SpherePacking/ModularForms/JacobiTheta.lean` defines `Θ₃ τ = ∑' n : ℤ, cexp(π i n² τ)`. Mathlib
defines `jacobiTheta τ = ∑' n : ℤ, cexp(π i n² τ)`. These are the SAME SERIES, and both files
independently prove they equal `jacobiTheta₂ 0 τ` (`Θ₃_as_jacobiTheta₂`, `jacobiTheta_eq_jacobiTheta₂`).
Composing gives the bridge in one line.

That matters because our Pólya kernel is built on `jacobiTheta` through
`RiemannHypothesis/PolyaKernelSchwartz.jacobiTheta_I_mul_eq` (`jacobiTheta (I t) = 1 + 2ψ(t)`). So
**every theorem the sphere-packing corpus proves about `Θ₃` is a theorem about our `ψ`** — the corpus
and this tree were working on the same function under two names, and nothing connected them until now.

## What transfers immediately

`Θ₃_ne_zero` is the one with no Mathlib counterpart: Mathlib has no nonvanishing statement for
`jacobiTheta` at all (searched `jacobiTheta.*ne_zero`, `jacobiTheta.*_pos` — absent). The corpus proves
it (via `H₃_ne_zero`, `H₃ = Θ₃⁴`), so we get it for free.

Also imported and confirmed usable: `SpherePacking.ForMathlib.exists_bound_pow_mul_exp_neg_mul`
(`∃ C, ∀ x ≥ 0, xᵏ e^{−bx} ≤ C`) and `exp_neg_pi_div_mul_exp_neg_pi_mul_le`
(`e^{−π/t}·e^{−πxt} ≤ e^{−2π√x}`, AM–GM) — the polynomial-beats-exponential tools our own
`HankelTower`/`LevyFloor` work re-derived by hand.
-/

namespace RH.Thesis.ThetaBridge

open Complex UpperHalfPlane SpherePacking.ModularForms

noncomputable section

/-- **The bridge.** The sphere-packing corpus's `Θ₃` is Mathlib's `jacobiTheta`. -/
theorem theta3_eq_jacobiTheta (τ : UpperHalfPlane) : Θ₃ τ = jacobiTheta (τ : ℂ) := by
  rw [Θ₃_as_jacobiTheta₂, jacobiTheta_eq_jacobiTheta₂]

/-- The point of the imaginary axis our Pólya kernel is evaluated at, as an element of `ℍ`. -/
def imAxis (t : ℝ) (ht : 0 < t) : UpperHalfPlane :=
  ⟨Complex.I * (t : ℂ), by
    simp only [Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, one_mul, zero_add]
    exact ht⟩

/-- **Our `ψ` IS the corpus's `Θ₃` on the imaginary axis.** Composes the bridge with
`PolyaKernelSchwartz.jacobiTheta_I_mul_eq`. -/
theorem theta3_imAxis_eq (t : ℝ) (ht : 0 < t) :
    Θ₃ (imAxis t ht) = 1 + 2 * (RH.Thesis.Polya.HZero.psi t : ℂ) := by
  rw [theta3_eq_jacobiTheta]
  exact RH.Thesis.Polya.HZero.jacobiTheta_I_mul_eq t ht

/-- `Θ₃ ≠ 0` on `ℍ` — the corpus proves `H₃ = Θ₃⁴ ≠ 0`; take fourth roots. -/
theorem theta3_ne_zero (τ : UpperHalfPlane) : Θ₃ τ ≠ 0 := by
  have h := H₃_ne_zero τ
  rw [H₃] at h
  exact fun hz => h (by rw [hz]; ring)

/-- **Nonvanishing of `jacobiTheta` on `ℍ`, transferred from the corpus.** Mathlib has no such
statement; the sphere-packing corpus proves it via `H₃ = Θ₃⁴ ≠ 0`. -/
theorem jacobiTheta_ne_zero (τ : UpperHalfPlane) : jacobiTheta (τ : ℂ) ≠ 0 := by
  rw [← theta3_eq_jacobiTheta]; exact theta3_ne_zero τ

/-- **Consequence for our kernel**: `1 + 2ψ(t) ≠ 0` for every `t > 0`. -/
theorem one_add_two_psi_ne_zero (t : ℝ) (ht : 0 < t) :
    (1 : ℂ) + 2 * (RH.Thesis.Polya.HZero.psi t : ℂ) ≠ 0 := by
  rw [← theta3_imAxis_eq t ht]; exact theta3_ne_zero _

/-- **`jacobiTheta → 1` at the cusp**, transferred from `Θ₃_tendsto_atImInfty`. -/
theorem jacobiTheta_tendsto_atImInfty :
    Filter.Tendsto (fun τ : UpperHalfPlane => jacobiTheta (τ : ℂ)) UpperHalfPlane.atImInfty (nhds 1) := by
  have := Θ₃_tendsto_atImInfty
  refine this.congr fun τ => ?_
  exact theta3_eq_jacobiTheta τ

/-- **Jacobi's quartic identity, in Mathlib's `jacobiTheta`**: `Θ₂⁴ + Θ₄⁴ = jacobiTheta⁴`. The
corpus proves `H₂ + H₄ = H₃`; the bridge turns the right-hand side into Mathlib's object. -/
theorem jacobi_quartic (τ : UpperHalfPlane) :
    Θ₂ τ ^ 4 + Θ₄ τ ^ 4 = jacobiTheta (τ : ℂ) ^ 4 := by
  have h := congrFun jacobi_identity τ
  simp only [Pi.add_apply, H₂, H₃, H₄] at h
  rw [← theta3_eq_jacobiTheta]
  exact h

/-- **The discriminant as a theta product, in Mathlib's `jacobiTheta`.** From the corpus's
`Delta_eq_H₂_H₃_H₄`. -/
theorem delta_eq_theta_product (τ : UpperHalfPlane) :
    Delta τ = (Θ₂ τ ^ 4 * jacobiTheta (τ : ℂ) ^ 4 * Θ₄ τ ^ 4) ^ 2 / 256 := by
  have h := Delta_eq_H₂_H₃_H₄ τ
  simp only [H₂, H₃, H₄] at h
  rw [← theta3_eq_jacobiTheta]
  exact h


/-! ## The 8 / 16 / 24 chain in one identity

Tom, 2026-09-04: "sphere packing is all connected... 8d, 24d, oscillating maybe in 16d... 16 is
transition jitterbug and it's all projected."

The corpus has `Dim8` and `Dim24` and **nothing 16-dimensional** — checked. That is the mathematics,
not an omission: the Cohn–Elkies bound is sharp in 8 and 24 (unique answer, `E₈` and Leech) and is NOT
sharp in 16, where two even unimodular lattices exist, `E₈ ⊕ E₈` and `D₁₆⁺` — the two heterotic
strings. Our own record already carries the 16-dimensional object as the heterotic partition function
`φ₋₄ = E₄²/Δ = Θ_{E₈}²/η²⁴ = Θ_{E₈⊕E₈}/η²⁴` (`proof.md` entry at line 2351).

All three dimensions are now reachable in one statement: the corpus proves `E₄ = Θ_{E₈}`
(`ModularForms.E₄_eq_thetaE4`, the 8-dimensional input), the corpus proves
`Δ = (H₂H₃H₄)²/256` (the 24-dimensional weight), and the bridge above turns `H₃` into Mathlib's
`jacobiTheta`. Squaring `Θ_{E₈}` is the `E₈ ⊕ E₈` doubling — the 16.
-/

/-- **The heterotic (16-dimensional) partition function written in `jacobiTheta`.** Numerator is the
`E₈` theta squared — the `E₈ ⊕ E₈` doubling; denominator is the discriminant as a theta product.
Eight, sixteen and twenty-four in a single identity, all in Mathlib's `jacobiTheta`. -/
theorem heterotic_eq_jacobiTheta (τ : UpperHalfPlane) :
    thetaE4 τ ^ 2 / Delta τ
      = thetaE4 τ ^ 2 * 256 / (Θ₂ τ ^ 4 * jacobiTheta (τ : ℂ) ^ 4 * Θ₄ τ ^ 4) ^ 2 := by
  rw [delta_eq_theta_product τ]
  field_simp

/-- **Why 16 is the transition, from the corpus's own dimension formula.** `dim M_k(Γ(1)) = 1` for
even `4 ≤ k < 12` — in particular at **`k = 8`**, the weight of a 16-dimensional lattice's theta
series. Two even unimodular lattices exist in dimension 16, `E₈ ⊕ E₈` and `D₁₆⁺`, and both give
weight-8 level-1 forms with constant term 1; a one-dimensional space forces them EQUAL. That is
Milnor's isospectral non-isometric pair: at 16 the theta series stops distinguishing the lattices.
The degeneracy at the transition is not new zeros — it is loss of resolution. -/
theorem weight_eight_rank_one : Module.rank ℂ (ModularForm (CongruenceSubgroup.Gamma 1) 8) = 1 :=
  weight_eight_one_dimensional 8 (by norm_num) (by decide) (by norm_num)

/-- The corpus's polynomial-beats-exponential bound, confirmed usable from this base. This is the
tool `RHClose/HankelTower.lean` and `RHClose/LevyFloor.lean` each re-derived by hand. -/
theorem poly_exp_bounded (k : ℕ) {b : ℝ} (hb : 0 < b) :
    ∃ C, ∀ x : ℝ, 0 ≤ x → x ^ k * Real.exp (-b * x) ≤ C :=
  SpherePacking.ForMathlib.exists_bound_pow_mul_exp_neg_mul k hb

/-- The corpus's AM–GM exponential bound: `e^{−π/t}·e^{−πxt} ≤ e^{−2π√x}`, uniformly in `t > 0`.
The double-exponential shape our Pólya decay bound carries. -/
theorem amgm_exp_bound (x t : ℝ) (hx : 0 ≤ x) (ht : 0 < t) :
    Real.exp (-Real.pi / t) * Real.exp (-Real.pi * x * t) ≤ Real.exp (-2 * Real.pi * Real.sqrt x) :=
  SpherePacking.ForMathlib.exp_neg_pi_div_mul_exp_neg_pi_mul_le x t hx ht

end

end RH.Thesis.ThetaBridge
