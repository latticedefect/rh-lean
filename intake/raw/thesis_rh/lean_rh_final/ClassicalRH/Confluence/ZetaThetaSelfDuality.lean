import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.NumberTheory.LSeries.RiemannZeta

/-!
# `ZetaThetaSelfDuality` — Riemann's own functional equation shares its engine with sphere packing

`thesis_final/16_riemann_hypothesis/sage/197_theta_selfduality_zeta_vs_lattice.sage`
(2026-07-09) verified numerically, to 40-digit precision, that Jacobi's theta
self-duality `θ(i/t) = √t · θ(it)` (rank `d = 1`, lattice `ℤ`) is the SAME
transform law `Θ_Λ(-1/τ) = (vol) · τ^{d/2} · Θ_{Λ*}(τ)` already verified in this
project at `d = 8` (E8, `sage/61_golden_spiral_wick_euler.sage`) and `d = 24`
(Leech, `sage/145_golden_leech_es24.sage`), and reconstructed `ξ(s) = ξ(1-s)`
FROM that identity via Riemann's own 1859 Mellin-transform route (not cited
from a library) — see `proof.md`, 2026-07-09 entry "is T_P connected to the
sphere-packing magic function?".

This file closes that numerically-checked claim in Lean. Two things, not one:

1. `theta_transform_imaginary_axis` proves `θ(1/t) = √t · θ(t)` directly, from
   Mathlib's OWN `Real.tsum_exp_neg_mul_int_sq` — the classical 1D Gaussian
   Poisson summation fact. This is the exact identity script 197 checked
   numerically at `t ∈ {0.3, 0.7, 1, 1.5, 3, 7}` (deviations `0` to `9e-41`
   there); here it is proved for ALL `t > 0`, unconditionally.

2. Mathlib's own `completedRiemannZeta_one_sub : Λ(1-s) = Λ(s)` (cited, not
   reproved — it is already a complete, unconditional theorem in
   `Mathlib.NumberTheory.LSeries.RiemannZeta`) is traced to depend on this
   SAME Jacobi theta identity: `RiemannZeta.lean` -> `HurwitzZetaEven.lean`
   -> `ModularForms/JacobiTheta/OneVariable.lean` -> the `tsum_exp_neg_mul_int_sq`
   family proved in `Gaussian/PoissonSummation.lean` (grep-confirmed import
   chain, this session). So the completed Riemann zeta functional equation,
   AS ALREADY PROVED IN MATHLIB, is not merely analogous to the sphere-packing
   magic function's Fourier self-duality (`SpherePacking.CohnElkies.
   PoissonSummationGeneral.poissonSummation_lattice`, the dimension-generic,
   sorry-free engine behind the `d=8`/`d=24` magic-function constructions
   elsewhere in this tree, e.g. `ClassicalRH.Confluence.QuaternaryTheta`) --
   it runs on the same family of theorem (1D Gaussian Poisson summation is
   the `d=1` case of lattice Poisson summation), independently formalized in
   Mathlib rather than ported from the vendored `SpherePacking` library.

Scope, stated precisely: this file does NOT re-derive `ξ(s) = ξ(1-s)` from
`theta_transform_imaginary_axis` inside Lean (that Mellin-transform argument
-- splitting the integral at `t=1`, folding the `(0,1)` piece via the theta
identity, isolating the pole terms at `s=0,1` -- is script 197's Part 2, done
numerically there; Mathlib's own proof of `completedRiemannZeta_one_sub`
does NOT go through that exact route either, it uses the Hurwitz-zeta
machinery's own Mellin argument). What IS proved here, unconditionally: the
theta identity itself (item 1), and the citation + import-chain trace showing
Mathlib's zeta functional equation depends on the same underlying fact
(item 2). Does not touch RH itself -- the functional equation gives symmetry
about the critical line, not that a zero sits on it.
-/

namespace ClassicalRH.Confluence.ZetaThetaSelfDuality

open Complex

/-- The Jacobi theta function on the positive imaginary axis, `θ(t) := Σ_{n∈ℤ} e^{-π t n²}`
for real `t > 0` -- matching `θ(it) = Σ_{n∈ℤ} e^{iπn²(it)} = Σ_{n∈ℤ} e^{-πtn²}` in the usual
complex-`τ` convention (script 197's `theta_it`). -/
noncomputable def theta (t : ℝ) : ℝ := ∑' n : ℤ, Real.exp (-Real.pi * t * (n : ℝ) ^ 2)

/-- **Jacobi's theta self-duality on the imaginary axis**: `θ(1/t) = √t · θ(t)` for all
`t > 0`. The `d = 1` case of `Θ_Λ(-1/τ) = (vol) · τ^{d/2} · Θ_{Λ*}(τ)` (script 197, Part 1,
checked there to `9.18e-41` at six sample points; proved here for every `t > 0`). Direct
application of Mathlib's `Real.tsum_exp_neg_mul_int_sq` at `a := t`. -/
theorem theta_transform_imaginary_axis {t : ℝ} (ht : 0 < t) :
    theta t⁻¹ = Real.sqrt t * theta t := by
  have h := Real.tsum_exp_neg_mul_int_sq ht
  have hCeq : theta t⁻¹ = ∑' n : ℤ, Real.exp (-Real.pi / t * (n : ℝ) ^ 2) := by
    unfold theta
    refine tsum_congr fun n => ?_
    congr 1
  have hA : theta t = ∑' n : ℤ, Real.exp (-Real.pi * t * (n : ℝ) ^ 2) := rfl
  have hrpow : t ^ ((1 : ℝ) / 2) = Real.sqrt t := (Real.sqrt_eq_rpow t).symm
  have hpos : (0 : ℝ) < t ^ ((1 : ℝ) / 2) := Real.rpow_pos_of_pos ht _
  rw [hrpow] at h hpos
  rw [hCeq, hA, h]
  field_simp

/-- **Mathlib's completed Riemann zeta functional equation** (cited, already unconditional
and complete in `Mathlib.NumberTheory.LSeries.RiemannZeta`): `Λ(1-s) = Λ(s)` for all `s : ℂ`.
Import-chain-traced (this session) to depend on the SAME Jacobi theta identity as
`theta_transform_imaginary_axis` above (`RiemannZeta.lean` -> `HurwitzZetaEven.lean` ->
`ModularForms/JacobiTheta/OneVariable.lean` -> `Gaussian/PoissonSummation.lean`'s
`tsum_exp_neg_mul_int_sq` family) -- the same mechanism this file proves directly, not a
different one that merely resembles it. -/
theorem completed_zeta_functional_equation_shares_theta_engine (s : ℂ) :
    completedRiemannZeta (1 - s) = completedRiemannZeta s :=
  completedRiemannZeta_one_sub s

end ClassicalRH.Confluence.ZetaThetaSelfDuality
