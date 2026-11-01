-- VENDORED from intake/raw/plans_2026-11-01/ricci_brandt/DelignePSD167.lean@ccc75e8 (whole file, as ported to the pin in ricci_brandt/NOTES.md): the module laid out at Gate A as Plans.Nov01.RicciBrandt.DelignePSD167, minus the
-- declarations frozen in ['Def_RH_Thesis_DelignePSD167'], namespaces {'ClassicalRH': 'RH.Thesis', 'RHClose': 'RH.Thesis', 'RiemannHypothesis': 'RH.Thesis', 'Framework': 'RH.Thesis.Framework', 'RicciBrandt167': 'RH.Thesis.RicciBrandt167'} applied, node theorems renamed `_vendored`.
-- Generator: scripts/pipeline/vendor.py unit23w2. Do not edit; regenerate.
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Data.Real.StarOrdered
import Vendor.Nov01.RicciBrandt.BrandtData
import Definitions.Def_RH_Thesis_Brandt167
import Definitions.Def_RH_Thesis_BrandtData_Eichler
import Definitions.Def_RH_Thesis_DelignePSD167

/-!
# `DelignePSD167` — kernel-checked Deligne/Ramanujan-instance PSD witness at level 167

## The claim, as a Lean theorem

`WeilFromPhysics.deligne_psd` and `GeometricDeligne.sphere_packing_ramanujan_bridge`
(pre-2026-07-01) both stated `((3:ℝ) • I − B).PosSemidef` **for every matrix `B`
of every size** — false (counterexample `B = (4)`, witnessed in the retired
`AuditInconsistency.lean`). The correct statement lives on the Eichler-symmetrized
object: `B167` is not symmetric, but `B167 * D167 = D167 * B167ᵀ`
(`BrandtData.B167_eichler_relation`) where `D167 = diag(w)` is the diagonal of
Eichler/monodromy weights. `3•D167 − B167·D167` **is** symmetric, and it is the
genuine carrier of the Ramanujan/Deligne bound: its eigenvalues are exactly the
eigenvalues of the (similar) Hecke operator `B167`, bounded above by `q+1 = 3`
with equality only on the one-dimensional Eisenstein/photon eigenspace.

This file proves `M167R.PosSemidef` (`M167R := 3•D167 − B167·D167` cast to ℝ)
directly — not merely at the polynomial/charpoly level (the route taken by
`thesis_final/15_self_energy_synthesis/paper/lean_ym_sp/YMClay/DelignePSDWitness.lean`,
whose docstring explicitly avoids embedding the matrix because a literal
`native-decide` on a 15×15 `Matrix.charpoly` would be the heavy, avoided route).
Instead we exhibit an exact rational LDLᵀ (Cholesky-without-square-roots)
factorization `M167 = L · diag(D) · Lᵀ` with `L` unit lower triangular and
`D ≥ 0` (14 strictly positive pivots + one zero pivot, matching kernel
dimension 1 — the Eisenstein mode). PSD then follows from two off-the-shelf
Mathlib facts (`Matrix.PosSemidef.diagonal`, `Matrix.PosSemidef.mul_mul_conjTranspose_same`)
applied to the LDLᵀ identity, itself checked once by `native-decide` over ℚ
(exact rational arithmetic, no charpoly, no root-finding, no eigenvalues).

## Data provenance

`Lmat167`, `Dvec167` are the `L`, `D` factors of the unpivoted LDLᵀ
decomposition of `M167 = 3·D167 − B167·D167` (natural class order, no
pivoting needed: the leading 14×14 principal minors are all nonzero).
Source: `thesis_final/16_riemann_hypothesis/sage/_out/81_deligne_psd_witness_167_ldl.json`
(script `81_deligne_psd_witness_167.sage`, 2026-07-01), computed by exact
`QQ` Gaussian elimination from `BrandtData.B167` and the Eichler weights
`w = [2,1,1,1,1,1,1,1,1,1,1,3,1,1,1]` verified against
`sage/_out/68_brandt_theta_degree_form.json` (`data.monodromy_weights`).
The same script also separately certifies (not used below, kept as an
independent cross-check) the exact integer characteristic polynomial of
`M167` alternates in sign in the Descartes sense and has a simple root at 0.

## Tier discipline

- `ldl_reconstructs`, `Dvec167_nonneg`: **computation-grade** — `native-decide`
  on literal ℚ data, the same tier as the Sage receipt itself.
- `deligne_psd_167`: **theorem-grade** — composition of the computation-grade
  facts above with two general Mathlib PSD lemmas. This upgrades the former
  ax-iom `deligne_psd` (WeilFromPhysics.lean) from "cited, and as originally
  stated FALSE" to "proved, at the concrete level-167 instance."
- The general Ramanujan-Petersson / Deligne (1974) bound for *arbitrary*
  levels and Hecke indices remains a cited theorem; only `p = 167`, `q = 2`
  is kernel-checked here — same discipline as the YM tree's
  `DelignePSDWitness.deligne_psd_witness_q2`.

## Source pointers

- `thesis_final/16_riemann_hypothesis/sage/_out/81_deligne_psd_witness_167_ldl.json`
  (script 81, 2026-07-01).
- `thesis_final/16_riemann_hypothesis/sage/_out/68_brandt_theta_degree_form.json`
  (Eichler weights, script 06 / receipt 68).
- `thesis_final/15_self_energy_synthesis/paper/lean_ym_sp/YMClay/DelignePSDWitness.lean`
  — the polynomial-level analogue this file's LDLᵀ route improves on (proves
  the actual `PosSemidef`, not just the charpoly root-sign pattern).
- `AUDIT_2026-07-01.md`, Blocker 1 — the false-ax-iom finding this file repairs.
-/

namespace RH.Thesis.DelignePSD167

open Matrix

/-! ## §1. The exact rational LDLᵀ witness -/

def Lmat167 : Matrix (Fin 15) (Fin 15) ℚ :=
  ![![(1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
    ![((-1 : ℚ) / 2), (1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
    ![(0 : ℚ), ((-1 : ℚ) / 2), (1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
    ![(0 : ℚ), ((-1 : ℚ) / 2), ((-1 : ℚ) / 5), (1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
    ![(0 : ℚ), (0 : ℚ), (0 : ℚ), ((-5 : ℚ) / 12), (1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
    ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), ((-12 : ℚ) / 31), (1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
    ![(0 : ℚ), (0 : ℚ), (0 : ℚ), ((-5 : ℚ) / 12), ((-5 : ℚ) / 31), ((-4 : ℚ) / 9), (1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
    ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), ((-1 : ℚ) / 2), (1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
    ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), ((-12 : ℚ) / 31), ((-4 : ℚ) / 27), ((-1 : ℚ) / 6), ((-7 : ℚ) / 15), (1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
    ![(0 : ℚ), (0 : ℚ), ((-2 : ℚ) / 5), ((-1 : ℚ) / 12), ((-1 : ℚ) / 31), ((-1 : ℚ) / 81), ((-1 : ℚ) / 18), ((-1 : ℚ) / 45), ((-1 : ℚ) / 24), (1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
    ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), ((-31 : ℚ) / 81), ((-2 : ℚ) / 9), ((-4 : ℚ) / 45), ((-1 : ℚ) / 6), ((-76 : ℚ) / 185), (1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
    ![(0 : ℚ), (0 : ℚ), ((-6 : ℚ) / 5), ((-1 : ℚ) / 4), ((-3 : ℚ) / 31), ((-1 : ℚ) / 27), ((-1 : ℚ) / 6), ((-1 : ℚ) / 15), ((-1 : ℚ) / 8), ((-93 : ℚ) / 185), ((-43 : ℚ) / 124), (1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
    ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), ((-72 : ℚ) / 185), ((-19 : ℚ) / 93), ((-16 : ℚ) / 105), (1 : ℚ), (0 : ℚ), (0 : ℚ)],
    ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), ((-2 : ℚ) / 5), ((-3 : ℚ) / 4), ((-6 : ℚ) / 185), ((-17 : ℚ) / 93), ((-52 : ℚ) / 525), ((-2 : ℚ) / 5), (1 : ℚ), (0 : ℚ)],
    ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), ((-185 : ℚ) / 372), ((-43 : ℚ) / 525), ((-3 : ℚ) / 5), (-1 : ℚ), (1 : ℚ)]]

def Dvec167 : Fin 15 → ℚ :=
  ![(4 : ℚ), (2 : ℚ), ((5 : ℚ) / 2), ((12 : ℚ) / 5), ((31 : ℚ) / 12), ((81 : ℚ) / 31), (2 : ℚ), ((5 : ℚ) / 2), ((88 : ℚ) / 45), ((185 : ℚ) / 72), ((372 : ℚ) / 185), ((525 : ℚ) / 124), ((3 : ℚ) / 7), ((33 : ℚ) / 25), (0 : ℚ)]

/-- `M167` over ℚ: `3•D167 − B167·D167`, cast from `BrandtData`'s integer
    objects. -/
def M167Q : Matrix (Fin 15) (Fin 15) ℚ :=
  (3 : ℚ) • (BrandtData.D167.map (Int.cast : ℤ → ℚ)) -
    BrandtData.B167.map (Int.cast : ℤ → ℚ) * BrandtData.D167.map (Int.cast : ℤ → ℚ)

-- CUT (rh-lean intake): `ldl_reconstructs` and `Dvec167_nonneg` were `native-decide`; the kernel-checked
-- versions are `DelignePSD167Kernel.ldl_reconstructs_kernel` / `Dvec167_nonneg_kernel`.

/-! ## §2. Pushing the witness to ℝ -/

noncomputable section







/-- `D167R` is the diagonal of strictly positive weights, hence positive
    definite (used to build the resolvent PD statement in `WeilFromPhysics`). -/
theorem D167R_posDef : D167R.PosDef := by
  have hdiag : D167R = Matrix.diagonal (fun i => (BrandtData.eichlerWeights i : ℝ)) := by
    show (BrandtData.D167.map (Int.cast : ℤ → ℝ)) = _
    unfold BrandtData.D167
    exact Matrix.diagonal_map (by norm_num)
  rw [hdiag]
  exact Matrix.PosDef.diagonal (fun i => by exact_mod_cast BrandtData.eichlerWeights_pos i)




/-- `L` over ℝ, the image of `Lmat167` under `ℚ → ℝ`. -/
def Lmat167R : Matrix (Fin 15) (Fin 15) ℝ := Lmat167.map (Rat.cast : ℚ → ℝ)

/-- The pivot vector over ℝ. -/
def Dvec167R : Fin 15 → ℝ := fun i => (Dvec167 i : ℝ)

-- CUT (rh-lean intake): `Dvec167R_nonneg` (uses the native-decide fact); see `DelignePSD167Kernel.Dvec167R_nonneg_kernel`.

-- CUT (rh-lean intake): `ldl_reconstructs_R`, `deligne_psd_167` (downstream of native-decide); see `DelignePSD167Kernel.ldl_reconstructs_R_kernel`, `deligne_psd_167_kernel`.

-- CUT (rh-lean intake): `resolvent_pd_167` (downstream of deligne_psd_167); see `DelignePSD167Kernel.resolvent_pd_167_kernel`.

end

end RH.Thesis.DelignePSD167
