import Mathlib.NumberTheory.LSeries.HurwitzZeta
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Analysis.MellinTransform

/-!
# `HurwitzMembership` — the theta/periodization sector membership fact (C7)

Work order C7 (`CARVE_NEW_PROOF.md`), feeding `proof.md`'s "THE MEMBERSHIP CLOSES
CLASSICALLY" entry and the v2 paper's §6.3 ("The Invariance Proposition (proved), and the
classical membership"): the Berry–Keating–Bender–Brody–Müller (BBM) eigenfunctions are Hurwitz
zeta functions, and Hurwitz's own 1882 construction exhibits them, *by Mathlib's own
definition*, as Mellin transforms of a theta/periodization kernel. This file is re-export and
glue — unwrapping `Mathlib.NumberTheory.LSeries.HurwitzZeta{,Even}`'s construction into the
exact shape the transport axiom (C8, `Transport.lean`) needs to consume. No new mathematics: the
membership is Mathlib's construction, not a new theorem.

## The six facts, and their role in the confluence chain

1. `theta_kernel_is_jacobi` — the even kernel *is* (a normalization of) `jacobiTheta₂`: Mathlib
   builds `evenKernel` directly from the two-variable Jacobi theta function, not merely proves
   it equals one. This is the "kernel is a theta function" half of sector membership.
2. `kernel_is_periodization` — the kernel *is* the periodization sum
   `Σ_{n∈ℤ} exp(−π(n+a)²t)` of shifted Gaussians: the "additive sector" reading of §6.3, the
   same object as `proof.md`'s `Σ_{n≥1} e^{−(x+n)t}` kernel family.
2'. `kernel_is_cosine_periodization` — the dual (multiplicative-facing) periodization,
   `cosKernel a t − 1 = Σ_{n≥1} 2cos(2πan)e^{−πn²t}`, the odd/even-swapped half of the same
   Stone–von Neumann pair (`hasSum_nat_cosKernel₀`).
3. `kernel_poisson` — the kernel's Poisson/modular transformation
   `evenKernel a x = x^{−1/2} · cosKernel a (1/x)`: the S-move on the sector, the "canonical
   intertwiner" of §6.3 (Poisson summation = the Stone–von Neumann intertwiner exchanging the
   additive and multiplicative polarizations).
4. `hurwitz_is_mellin_of_kernel` — the completed even Hurwitz zeta *is* (one half of, up to the
   `1/2` from `f := ofReal ∘ evenKernel a` vs. the doubled sum) the Mellin transform of the
   kernel minus its constant term at ∞: unwraps `completedHurwitzZetaEven`'s definition through
   `hurwitzEvenFEPair : WeakFEPair ℂ` and `WeakFEPair.hasMellin`. This is the literal "ζ(z,a) is
   the Mellin transform of the periodization kernel" formula of `proof.md`/§6.3, in Mathlib's own
   coordinates.
5. `hurwitz_functional_equation` / `hurwitz_functional_equation_uncompleted` — the `s ↔ 1 − s`
   law for the completed and un-completed Hurwitz zeta, re-exporting
   `completedHurwitzZetaEven_one_sub` and `hurwitzZeta_one_sub`.
6. `hurwitz_at_zero_is_riemann` — the boundary value: at the trivial shift `a = 0`, the Hurwitz
   zeta collapses to the Riemann zeta, `HurwitzZeta.hurwitzZeta_zero`. This is the "removal of
   the clock" bridge of §6.2/§6.4: the BBM eigenvalue condition `ψ(0) = 0` selects the
   nontrivial zeros of exactly this `a = 0` specialization.

## Framework reading (one paragraph, per the work order)

These six facts are the "membership" input consumed by the transport axiom (C8): they exhibit
the dressed (BBM) eigenfunctions — Hurwitz zeta functions `ζ(z, a)` — as living inside the
theta/periodization sector *by Mathlib's own construction*, not by an added hypothesis. The
kernel (fact 1) is a theta function; it is the periodization sum (facts 2/2'); Poisson summation
is its S-move (fact 3); the completed Hurwitz zeta is literally the Mellin transform of this
kernel (fact 4), with the usual `s ↔ 1 − s` law surviving the Mellin transform (fact 5); and at
the photon/Eisenstein specialization `a = 0` this whole apparatus reduces to the Riemann zeta
itself (fact 6), whose pole at `t → 0` is exactly the kernel's constant term at `∞` — the
`ψ(0) = 0` bookkeeping of `proof.md` script 78. C8 (`Transport.lean`) takes this membership,
together with C1 (the Eichler/Deligne metric) and C4–C6 (the Invariance Proposition), as its
hypotheses; its one axiom is *not* the membership (which is closed here) but the self-adjointness
of the dressed generator in the η-weighted space.

## Source pointers

- `Mathlib.NumberTheory.LSeries.HurwitzZetaEven` — `evenKernel`, `cosKernel`, `evenKernel_def`,
  `hasSum_int_evenKernel`, `hasSum_nat_cosKernel₀`, `evenKernel_functional_equation`,
  `hurwitzEvenFEPair`, `completedHurwitzZetaEven`, `completedHurwitzZetaEven_one_sub`.
- `Mathlib.NumberTheory.LSeries.HurwitzZeta` — `hurwitzZeta`, `hurwitzZeta_one_sub`,
  `expZeta_one_sub`.
- `Mathlib.NumberTheory.LSeries.RiemannZeta` — `riemannZeta`, `HurwitzZeta.hurwitzZeta_zero`.
- `Mathlib.NumberTheory.LSeries.AbstractFuncEq` — `WeakFEPair`, `WeakFEPair.hasMellin`, the
  general Mellin/functional-equation machinery `hurwitzEvenFEPair` instantiates.
- `../proof.md`, "THE MEMBERSHIP CLOSES CLASSICALLY" (2026-07-01, 19:30) and §6.3/§6.4 of
  `Riemann Hypothesis as Vacuum Stability -- The Confluence on B2(167).md` — the informal
  statement this file formalizes.
-/

namespace ClassicalRH.Confluence.HurwitzMembership

open HurwitzZeta

/-! ## 1. The kernel IS the Jacobi theta function

`evenKernel` is not merely *proved equal to* a theta function after the fact — Mathlib
*constructs* it as (the real part of, then lifted off) `jacobiTheta₂`. `evenKernel_def` exposes
this construction as an equation. -/

/-- **The theta kernel is `jacobiTheta₂`, verbatim.** Re-export of `HurwitzZeta.evenKernel_def`:
for real `a, x`, the even Hurwitz kernel at `(a, x)` equals `exp(−πa²x) · jacobiTheta₂(aix, ix)`
— the kernel *is* a value of the two-variable Jacobi theta function, by construction. -/
alias theta_kernel_is_jacobi := HurwitzZeta.evenKernel_def

/-! ## 2. The kernel is the periodization sum of shifted Gaussians

The "additive sector" reading: the kernel is literally `Σ_{n∈ℤ} exp(−π(n+a)²t)`, a member of the
periodization kernel family used throughout `proof.md`'s membership argument. -/

/-- **The kernel is the periodization sum over `ℤ` of shifted Gaussians.** Re-export of
`HurwitzZeta.hasSum_int_evenKernel`: for `t > 0`, `evenKernel a t` is the sum over `n : ℤ` of
`exp(−π(n+a)²t)` — the kernel-family membership fact underlying the additive-sector reading of
`proof.md`'s Hurwitz formula `e^{−(x+1)t}/(1−e^{−t}) = Σ_{n≥1} e^{−(x+n)t}`. -/
alias kernel_is_periodization := HurwitzZeta.hasSum_int_evenKernel

/-- **The dual (cosine) kernel's periodization, with the constant mode removed.** Re-export of
`HurwitzZeta.hasSum_nat_cosKernel₀`: `cosKernel a t − 1` is the sum over `n ≥ 1` of
`2 cos(2πa(n+1)) exp(−π(n+1)²t)` — the multiplicative-facing half of the same Stone–von Neumann
pair, with the Eisenstein/photon mode (`= 1`, the constant term at `∞`) subtracted off exactly as
`proof.md` script 78's `ψ(0) = 0` bookkeeping requires. -/
alias kernel_is_cosine_periodization := HurwitzZeta.hasSum_nat_cosKernel₀

/-! ## 3. The kernel's Poisson/modular transformation

Poisson summation exchanging the additive kernel `evenKernel` and the multiplicative-facing
`cosKernel` — the canonical Stone–von Neumann intertwiner of §6.3, "the same duality that welded
§4". -/

/-- **The kernel's Poisson/modular ("S-move") transformation.** Re-export of
`HurwitzZeta.evenKernel_functional_equation`: `evenKernel a x = x^{-1/2} · cosKernel a (1/x)` —
the sector's modularity, i.e. Poisson summation viewed as the canonical intertwiner between the
additive and multiplicative polarizations of the Heisenberg group's unique irreducible
representation (Stone–von Neumann/Weil, `proof.md` §6.3). -/
alias kernel_poisson := HurwitzZeta.evenKernel_functional_equation

/-! ## 4. The completed Hurwitz zeta IS the Mellin transform of the kernel

The literal membership formula: unwrap `completedHurwitzZetaEven`'s definition
(`(hurwitzEvenFEPair a).Λ (s / 2) / 2`) through `WeakFEPair.hasMellin` to expose it as a Mellin
transform of `evenKernel` (minus its constant term at `∞`, `f₀ = if a = 0 then 1 else 0` — the
Eisenstein/photon mode of §6.2). This is exactly Hurwitz's 1882 formula
`Γ(z)ζ(z,x+1) = ∫₀^∞ t^{z-1} e^{-(x+1)t}/(1-e^{-t}) dt` in Mathlib's normalization (weight
`k = 1/2`, doubled sum, `s = 2z`). -/

/-- **The completed even Hurwitz zeta is the Mellin transform of the theta kernel.** For
`1 < s.re` (comfortably inside the region where `hurwitzEvenFEPair a`'s `WeakFEPair.hasMellin`
applies at the halved variable `s / 2`), `completedHurwitzZetaEven a s` equals (one half of) the
Mellin transform, at `s / 2`, of `evenKernel a` with its constant term at `∞`
(`if a = 0 then 1 else 0`, the Eisenstein/photon direction of §6.2) removed. This is the
membership formula in Mathlib's own coordinates: the BBM eigenfunctions `ζ(z, a)` are, by this
equation, literally Mellin transforms of a periodization/theta kernel — the theta sector, by
construction, not by an added hypothesis. -/
theorem hurwitz_is_mellin_of_kernel (a : UnitAddCircle) {s : ℂ} (hs : 1 < s.re) :
    completedHurwitzZetaEven a s =
      mellin (fun t : ℝ => (evenKernel a t : ℂ) - (if a = 0 then (1 : ℂ) else 0)) (s / 2) / 2 := by
  have hs' : (1 : ℝ) / 2 < (s / 2).re := by
    rw [Complex.div_ofNat_re]; linarith
  have hmellin := (hurwitzEvenFEPair a).hasMellin hs'
  have hdef : completedHurwitzZetaEven a s = (hurwitzEvenFEPair a).Λ (s / 2) / 2 := rfl
  rw [hdef]
  exact congrArg (· / 2) hmellin.2.symm

/-- **Corollary: the Gamma-factor form for the un-completed even Hurwitz zeta.** For `1 < s.re`
(so in particular `s ≠ 0`), `Γ_ℝ(s) · hurwitzZetaEven a s` equals the same Mellin transform —
the "(a Gamma-factor times) the Mellin transform" reading of the membership formula, using
`hurwitzZetaEven_def_of_ne_or_ne` to trade the completed zeta for the plain one. -/
theorem hurwitzZetaEven_gamma_eq_mellin (a : UnitAddCircle) {s : ℂ} (hs : 1 < s.re) :
    Complex.Gammaℝ s * hurwitzZetaEven a s =
      mellin (fun t : ℝ => (evenKernel a t : ℂ) - (if a = 0 then (1 : ℂ) else 0)) (s / 2) / 2 := by
  rw [← hurwitz_is_mellin_of_kernel a hs,
    hurwitzZetaEven_def_of_ne_or_ne (Or.inr (by intro h; rw [h] at hs; norm_num at hs)),
    mul_div_cancel₀ _ (Complex.Gammaℝ_ne_zero_of_re_pos (zero_lt_one.trans hs))]

/-! ## 5. The `s ↔ 1 − s` functional equation

Re-exported unconditionally for the completed even zeta (`completedHurwitzZetaEven_one_sub` has
no side hypotheses at all), and re-exported with its Mathlib hypotheses for the un-completed full
Hurwitz zeta (`hurwitzZeta_one_sub`) and the exponential zeta (`expZeta_one_sub`). -/

/-- **The `s ↔ 1 − s` law for the completed even Hurwitz zeta** (unconditional — no poles to
avoid at this level of completion). Re-export of `HurwitzZeta.completedHurwitzZetaEven_one_sub`:
`completedHurwitzZetaEven a (1 − s) = completedCosZeta a s`. -/
alias hurwitz_functional_equation := HurwitzZeta.completedHurwitzZetaEven_one_sub

/-- **The `s ↔ 1 − s` law for the un-completed (full, even + odd) Hurwitz zeta.** Re-export of
`HurwitzZeta.hurwitzZeta_one_sub`, with its two Mathlib hypotheses (`s` avoiding the trivial-zero
locus `-ℕ`, and `a ≠ 0 ∨ s ≠ 1` avoiding the pole). -/
alias hurwitz_functional_equation_uncompleted := HurwitzZeta.hurwitzZeta_one_sub

/-- **The `s ↔ 1 − s` law for the exponential zeta** (the odd-sector dual of
`hurwitz_functional_equation_uncompleted`). Re-export of `HurwitzZeta.expZeta_one_sub`. -/
alias expZeta_functional_equation := HurwitzZeta.expZeta_one_sub

/-! ## 6. The boundary value: `a = 0` collapses to the Riemann zeta

The photon/Eisenstein specialization: at `a = 0` the entire Hurwitz apparatus above reduces to
the Riemann zeta itself, so the BBM eigenvalue condition `ψ(0) = 0` (which selects the
*nontrivial* zeros in the confluence chain) is exactly a statement about `riemannZeta`. -/

/-- **The Hurwitz zeta at `a = 0` IS the Riemann zeta.** Re-export of
`HurwitzZeta.hurwitzZeta_zero`: `hurwitzZeta 0 = riemannZeta`, definitionally exact (Mathlib
*defines* `riemannZeta := hurwitzZetaEven 0`, and this identifies the full — even + odd —
Hurwitz zeta at `a = 0` with it). This is the boundary bridge BBM's eigenfunction condition
consumes: the sector membership proved in facts 1–5 above, specialized to `a = 0`, is precisely
membership data for `riemannZeta`'s own nontrivial zeros. -/
alias hurwitz_at_zero_is_riemann := HurwitzZeta.hurwitzZeta_zero

end ClassicalRH.Confluence.HurwitzMembership
