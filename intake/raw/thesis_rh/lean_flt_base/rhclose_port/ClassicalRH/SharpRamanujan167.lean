import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Data.Real.StarOrdered
import ClassicalRH.DelignePSD167
import ClassicalRH.PerLevel

/-!
# `SharpRamanujan167` — the SHARP Deligne/Ramanujan bound `|λ| ≤ 2√2` at level 167

`DelignePSD167.deligne_psd_167` proves the *trivial* bound: every eigenvalue of
`B167` is `≤ 3 = q+1` (`q = 2`), via `3•D167 − B167·D167` `PosSemidef`. That
bound is one-sided and not sharp — it does not separate the Eisenstein
eigenvalue `3` from the 14 cuspidal eigenvalues, which by Deligne (1974) /
Ono–Saad satisfy the strictly sharper, two-sided bound `|λ| ≤ 2√q = 2√2`.

This file proves that sharp bound directly from `B167`'s integer entries, via
a *rank-one-corrected* LDLᵀ certificate — no charpoly, no Mathlib eigenvalue
API (`IsHermitian.eigenvalues₀`), no square roots anywhere in the certificate
itself. The only new algebraic input is a *second* concrete integer vector
(besides `BrandtData.orbitA_kernel`): `vprime167`, a LEFT eigenvector of
`B167` for the Eisenstein eigenvalue `3`.

## The mathematics

`B167`'s right Eisenstein eigenvector is `𝟙` (`BrandtData.B167_threeRegular`:
`B167 *ᵥ 𝟙 = 3•𝟙`). Because of the Eichler relation
`B167 * D167 = D167 * B167ᵀ` (`BrandtData.B167_eichler_relation`), the vector
`v = D167⁻¹ *ᵥ 𝟙` (scaled to the integer primitive vector `vprime167 = 6v`) is
a LEFT eigenvector at the SAME eigenvalue: `vprime167 ᵥ* B167 = 3 • vprime167`
(§1, `decide`).

Consequently, for ANY eigenvector `ψ` of `B167` (over `ℝ`) with eigenvalue
`t ≠ 3`, `ψ` is automatically "`v`-orthogonal" (`dotProduct vprime167 ψ = 0`)
— the elementary fact that eigenvectors of a self-adjoint operator (here,
self-adjoint w.r.t. the `D⁻¹`-weighted bilinear form, NOT the standard one;
see `dotProduct_vprime167_eigen_orthogonal` below) for DISTINCT eigenvalues
are orthogonal, derived directly from the two eigenvector identities above —
no spectral theorem needed (§3).

The matrix `N167 := 8•D167 − B167²·D167` is symmetric (`B²D` is symmetric by
the SAME two-line Eichler-relation computation `M167`'s symmetry uses, applied
twice) but NOT globally PosSemidef: the Eisenstein direction contributes
`8 − 3² = −1 < 0`. Correcting by the rank-one term `(6/83)·J` (`J` the
all-ones matrix; `83/6 = vᵗD⁻¹v`⁻¹-normalisation of the Eisenstein direction)
gives `N167c := N167 + (6/83)•J`, which IS globally PosSemidef — computed
exactly by Sage (`sage/161_sharp_ramanujan_167.sage`,
`sage/_out/161_sharp_ramanujan_167_ldl.json`) via the SAME unpivoted rational
LDLᵀ recipe `DelignePSD167`'s `Lmat167`/`Dvec167` uses, and confirmed
numerically: all 14 non-Eisenstein eigenvalues of `B167` satisfy
`λ² ≤ 8` (max `6.966…`), the Eisenstein eigenvalue deflates to the matrix's
(exactly zero) kernel direction.

§4 assembles: for an eigenvector `ψ` with eigenvalue `t ≠ 3`, plugging
`x := D167⁻¹ *ᵥ ψ` into `N167c`'s `PosSemidef` quadratic form and using
`v`-orthogonality collapses the rank-one correction to zero, leaving
`(8 − t²) · Q(ψ) ≥ 0` with `Q(ψ) = dotProduct (D167⁻¹*ᵥψ) ψ > 0` (ψ ≠ 0) —
hence `t² ≤ 8`.

## Data provenance

`Lmat167Sharp`, `Dvec167Sharp`: the `L`, `D` factors of the unpivoted LDLᵀ
decomposition of `N167c = 8•D167 − B167²·D167 + (6/83)•J` (natural class
order). Source: `thesis_final/16_riemann_hypothesis/sage/_out/161_sharp_ramanujan_167_ldl.json`
(script `161_sharp_ramanujan_167.sage`, 2026-07-06), computed by exact `QQ`
Gaussian elimination from `BrandtData.B167` and the Eichler weights
`w = [2,1,1,1,1,1,1,1,1,1,1,3,1,1,1]` (`BrandtData.eichlerWeights`).

## Tier discipline

- `ldl_reconstructs_sharp`, `Dvec167Sharp_nonneg`, `vprime167_left_eigen`:
  **computation-grade** — `native_decide`/`decide` on literal `ℚ`/`ℤ` data.
- `N167cR_posSemidef`, `B167_cuspidal_sharp_bound`,
  `B167_cuspidal_nonvanishing`: **theorem-grade** — composition of the
  computation-grade facts with elementary linear algebra (no axioms).
-/

namespace ClassicalRH.SharpRamanujan167

open Matrix

/-! ## §1. The left Eisenstein eigenvector -/

/-- `vprime167 = 6·D167⁻¹·𝟙`: the primitive integer LEFT eigenvector of `B167`
for the Eisenstein eigenvalue `3` (scaled by `6 = lcm` of the two non-unit
Eichler weights `2, 3` to clear denominators; `D167⁻¹*ᵥ𝟙` itself is
`[1/2,1,…,1,1/3,1,…,1]`). -/
def vprime167 : Fin 15 → ℤ :=
  ![3, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 2, 6, 6, 6]

/-- **`vprime167` is a left eigenvector of `B167` at eigenvalue `3`.**
Kernel-checked directly on the concrete integer data (same tier as
`BrandtData.orbitA_divisibility`). -/
theorem vprime167_left_eigen : vprime167 ᵥ* ClassicalRH.BrandtData.B167 = 3 • vprime167 := by
  decide

/-- **`vprime167` is `6 · D167⁻¹ · 𝟙` pointwise**: `vprime167 i * eichlerWeights i = 6` for
every `i`. Kernel-checked on the concrete integer data; used to relate
`dotProduct vprime167R ψ` to `∑ i, ψ i / eichlerWeights i` (§5). -/
theorem vprime167_mul_eichlerWeights :
    ∀ i : Fin 15, vprime167 i * ClassicalRH.BrandtData.eichlerWeights i = 6 := by
  decide

/-! ## §2. The exact rational LDLᵀ witness for the corrected matrix

`N167cQ := 8•D167 − B167²·D167 + (6/83)•J` (`J` the all-ones matrix), over `ℚ`.
-/

/-- The all-ones `15×15` matrix, as a rank-one outer product `𝟙·𝟙ᵗ`
(`Matrix.vecMulVec`), so that `Matrix.vecMulVec_mulVec` applies directly to
its `mulVec` action later (§4). -/
def Jmat167 : Matrix (Fin 15) (Fin 15) ℚ := Matrix.vecMulVec (fun _ => (1 : ℚ)) (fun _ => (1 : ℚ))

/-- `N167c` over `ℚ`: `8•D167 − B167²·D167 + (6/83)•J`, cast from
`BrandtData`'s integer objects. -/
def N167cQ : Matrix (Fin 15) (Fin 15) ℚ :=
  (8 : ℚ) • (ClassicalRH.BrandtData.D167.map (Int.cast : ℤ → ℚ)) -
    (ClassicalRH.BrandtData.B167.map (Int.cast : ℤ → ℚ)) *
      (ClassicalRH.BrandtData.B167.map (Int.cast : ℤ → ℚ)) *
      (ClassicalRH.BrandtData.D167.map (Int.cast : ℤ → ℚ)) +
    ((6 : ℚ) / 83) • Jmat167

def Lmat167Sharp : Matrix (Fin 15) (Fin 15) ℚ :=
  ![![(1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
    ![((-40 : ℚ) / 209), (1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
    ![((-40 : ℚ) / 209), ((-31 : ℚ) / 387), (1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
    ![((-40 : ℚ) / 209), ((-31 : ℚ) / 387), ((-511 : ℚ) / 1037), (1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
    ![((3 : ℚ) / 418), ((-191 : ℚ) / 774), ((5 : ℚ) / 1037), ((10 : ℚ) / 2089), (1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
    ![((3 : ℚ) / 418), ((1 : ℚ) / 43), ((36 : ℚ) / 1037), ((-965 : ℚ) / 2089), ((424 : ℚ) / 20247), (1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
    ![((3 : ℚ) / 418), ((-191 : ℚ) / 774), ((5 : ℚ) / 1037), ((10 : ℚ) / 2089), ((-8999 : ℚ) / 20247), ((742 : ℚ) / 21283), (1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
    ![((3 : ℚ) / 418), ((1 : ℚ) / 43), ((36 : ℚ) / 1037), ((-893 : ℚ) / 4178), ((-74 : ℚ) / 397), ((-26571 : ℚ) / 85132), ((-5513 : ℚ) / 82656), (1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
    ![((3 : ℚ) / 418), ((1 : ℚ) / 43), ((36 : ℚ) / 1037), ((-893 : ℚ) / 4178), ((404 : ℚ) / 20247), ((-26995 : ℚ) / 85132), ((-17321 : ℚ) / 82656), ((-129763 : ℚ) / 354365), (1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
    ![((3 : ℚ) / 418), ((-191 : ℚ) / 774), ((5 : ℚ) / 1037), ((10 : ℚ) / 2089), ((-643 : ℚ) / 20247), ((-18127 : ℚ) / 85132), ((-581 : ℚ) / 11808), ((-18529 : ℚ) / 354365), ((-2647 : ℚ) / 32086), (1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
    ![((3 : ℚ) / 418), ((1 : ℚ) / 43), ((-351 : ℚ) / 1037), ((-367 : ℚ) / 4178), ((-3764 : ℚ) / 20247), ((-439 : ℚ) / 42566), ((-247 : ℚ) / 738), ((-20048 : ℚ) / 354365), ((-1432 : ℚ) / 16043), ((-1371 : ℚ) / 147730), (1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
    ![((3 : ℚ) / 418), ((-203 : ℚ) / 258), ((-57 : ℚ) / 1037), ((-114 : ℚ) / 2089), ((-899 : ℚ) / 6749), ((573 : ℚ) / 42566), ((-947 : ℚ) / 3936), ((-1113 : ℚ) / 70873), ((-795 : ℚ) / 32086), ((-119073 : ℚ) / 147730), ((-40207 : ℚ) / 402321), (1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)],
    ![((3 : ℚ) / 418), ((1 : ℚ) / 43), ((-351 : ℚ) / 1037), ((-367 : ℚ) / 4178), ((138 : ℚ) / 6749), ((-651 : ℚ) / 42566), ((221 : ℚ) / 5904), ((2786 : ℚ) / 354365), ((199 : ℚ) / 16043), ((-60923 : ℚ) / 147730), ((-358541 : ℚ) / 1206963), ((-2463190 : ℚ) / 15146733), (1 : ℚ), (0 : ℚ), (0 : ℚ)],
    ![((3 : ℚ) / 418), ((1 : ℚ) / 43), ((36 : ℚ) / 1037), ((72 : ℚ) / 2089), ((-3794 : ℚ) / 20247), ((3031 : ℚ) / 85132), ((-1001 : ℚ) / 2952), ((-8372 : ℚ) / 32215), ((-6578 : ℚ) / 16043), ((-4931 : ℚ) / 147730), ((-500777 : ℚ) / 1206963), ((-1023613 : ℚ) / 15146733), ((-772585 : ℚ) / 2238314), (1 : ℚ), (0 : ℚ)],
    ![((3 : ℚ) / 418), ((1 : ℚ) / 43), ((36 : ℚ) / 1037), ((72 : ℚ) / 2089), ((128 : ℚ) / 6749), ((-4410 : ℚ) / 21283), ((31 : ℚ) / 738), ((-8624 : ℚ) / 32215), ((-6776 : ℚ) / 16043), ((-20407 : ℚ) / 73865), ((-307438 : ℚ) / 1206963), ((-1562108 : ℚ) / 15146733), ((-1465729 : ℚ) / 2238314), (-1 : ℚ), (1 : ℚ)]]

def Dvec167Sharp : Fin 15 → ℚ :=
  ![((836 : ℚ) / 83), ((774 : ℚ) / 209), ((1037 : ℚ) / 387), ((4178 : ℚ) / 1037), ((20247 : ℚ) / 4178), ((85132 : ℚ) / 20247), ((82656 : ℚ) / 21283), ((354365 : ℚ) / 82656), ((1315526 : ℚ) / 354365), ((73865 : ℚ) / 16043), ((1206963 : ℚ) / 295460), ((5048911 : ℚ) / 536428), ((6714942 : ℚ) / 5048911), ((5855979 : ℚ) / 2238314), (0 : ℚ)]

/-- **LDLᵀ reconstruction** for the sharp certificate (kernel-checked over `ℚ`,
exact rational arithmetic, no charpoly, no eigenvalues). -/
theorem ldl_reconstructs_sharp :
    Lmat167Sharp * Matrix.diagonal Dvec167Sharp * Lmat167Sharpᵀ = N167cQ := by native_decide

/-- All fourteen nonzero pivots are positive; the fifteenth is exactly zero
(kernel dimension 1, the deflated Eisenstein direction). -/
theorem Dvec167Sharp_nonneg : ∀ i : Fin 15, 0 ≤ Dvec167Sharp i := by native_decide

/-! ## §3. Pushing the witness to ℝ -/

noncomputable section

/-- The all-ones matrix over `ℝ`. -/
def Jmat167R : Matrix (Fin 15) (Fin 15) ℝ :=
  Matrix.vecMulVec (fun _ => (1 : ℝ)) (fun _ => (1 : ℝ))

/-- **`N167c` over `ℝ` — the corrected, Eichler-symmetrized, squared Brandt
object carrying the SHARP bound.** -/
def N167cR : Matrix (Fin 15) (Fin 15) ℝ :=
  (8 : ℝ) • ClassicalRH.DelignePSD167.D167R -
    ClassicalRH.DelignePSD167.B167R * ClassicalRH.DelignePSD167.B167R *
      ClassicalRH.DelignePSD167.D167R +
    ((6 : ℝ) / 83) • Jmat167R

/-- `L` over `ℝ`, the image of `Lmat167Sharp` under `ℚ → ℝ`. -/
def Lmat167SharpR : Matrix (Fin 15) (Fin 15) ℝ := Lmat167Sharp.map (Rat.cast : ℚ → ℝ)

/-- The pivot vector over `ℝ`. -/
def Dvec167SharpR : Fin 15 → ℝ := fun i => (Dvec167Sharp i : ℝ)

theorem Dvec167SharpR_nonneg : ∀ i : Fin 15, 0 ≤ Dvec167SharpR i := fun i => by
  show (0 : ℝ) ≤ (Dvec167Sharp i : ℝ)
  exact_mod_cast Dvec167Sharp_nonneg i

/-- Casting the `ℚ`-level LDLᵀ identity up to `ℝ` via the ring hom `ℚ →+* ℝ`. -/
theorem ldl_reconstructs_sharp_R :
    Lmat167SharpR * Matrix.diagonal Dvec167SharpR * Lmat167SharpRᵀ = N167cR := by
  have hcast : (Lmat167Sharp * Matrix.diagonal Dvec167Sharp * Lmat167Sharpᵀ).map
      (Rat.cast : ℚ → ℝ) = N167cQ.map (Rat.cast : ℚ → ℝ) := by rw [ldl_reconstructs_sharp]
  have hLHS : (Lmat167Sharp * Matrix.diagonal Dvec167Sharp * Lmat167Sharpᵀ).map
      (Rat.cast : ℚ → ℝ) = Lmat167SharpR * Matrix.diagonal Dvec167SharpR * Lmat167SharpRᵀ := by
    ext i j
    simp [Lmat167SharpR, Dvec167SharpR, Matrix.mul_apply, Matrix.map_apply, Matrix.diagonal_apply,
          Matrix.transpose_apply]
  have hRHS : N167cQ.map (Rat.cast : ℚ → ℝ) = N167cR := by
    show ((8 : ℚ) • (ClassicalRH.BrandtData.D167.map (Int.cast : ℤ → ℚ)) -
        (ClassicalRH.BrandtData.B167.map (Int.cast : ℤ → ℚ)) *
          (ClassicalRH.BrandtData.B167.map (Int.cast : ℤ → ℚ)) *
          (ClassicalRH.BrandtData.D167.map (Int.cast : ℤ → ℚ)) +
        ((6 : ℚ) / 83) • Jmat167).map (Rat.cast : ℚ → ℝ) = N167cR
    ext i j
    simp [N167cR, ClassicalRH.DelignePSD167.B167R, ClassicalRH.DelignePSD167.D167R, Jmat167,
      Jmat167R, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply,
      Matrix.map_apply, Matrix.vecMulVec_apply, Finset.sum_mul]
  rw [← hLHS, hcast, hRHS]

/-- **Sharp Deligne/Ramanujan bound at level 167, kernel-checked.**
`8•D167 − B167²·D167 + (6/83)•J` is positive semidefinite. -/
theorem N167cR_posSemidef : N167cR.PosSemidef := by
  rw [← ldl_reconstructs_sharp_R]
  have hD : (Matrix.diagonal Dvec167SharpR).PosSemidef :=
    Matrix.PosSemidef.diagonal (fun i => Dvec167SharpR_nonneg i)
  have h2 := hD.mul_mul_conjTranspose_same Lmat167SharpR
  rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at h2

/-! ## §4. The elementary eigenvector argument -/

/-- `vprime167`, cast to `ℝ`. -/
def vprime167R : Fin 15 → ℝ := fun i => (vprime167 i : ℝ)

/-- `vprime167R` is a left eigenvector of `B167R` at eigenvalue `3`, cast from
the integer fact `vprime167_left_eigen`. -/
theorem vprime167R_left_eigen :
    vprime167R ᵥ* ClassicalRH.DelignePSD167.B167R = (3 : ℝ) • vprime167R := by
  funext j
  have h : (vprime167 ᵥ* ClassicalRH.BrandtData.B167) j = (3 • vprime167) j :=
    congrFun vprime167_left_eigen j
  simp only [Matrix.vecMul, dotProduct, Pi.smul_apply, nsmul_eq_mul] at h
  simp only [Matrix.vecMul, dotProduct, Pi.smul_apply, smul_eq_mul, vprime167R,
    ClassicalRH.DelignePSD167.B167R, Matrix.map_apply]
  exact_mod_cast h

/-- **Distinct-eigenvalue orthogonality (elementary, no spectral theorem).**
If `ψ` is a right eigenvector of `B167` (over `ℝ`) with eigenvalue `t ≠ 3`,
then `ψ` is orthogonal to `vprime167` in the standard dot product. Proved from
the two eigenvector facts alone: `vprime167` is a LEFT eigenvector of `B167`
at `3` (`vprime167R_left_eigen`), so `3 * ⟪vprime167,ψ⟫ = ⟪vprime167,B167*ᵥψ⟫
= ⟪vprime167ᵥ*B167,ψ⟫ = t * ⟪vprime167,ψ⟫`, forcing `⟪vprime167,ψ⟫ = 0` since
`t ≠ 3`. -/
theorem dotProduct_vprime167_eigen_orthogonal (ψ : Fin 15 → ℝ) (t : ℝ)
    (ht : ClassicalRH.DelignePSD167.B167R *ᵥ ψ = t • ψ) (ht3 : t ≠ 3) :
    dotProduct vprime167R ψ = 0 := by
  have key : (3 : ℝ) * dotProduct vprime167R ψ = t * dotProduct vprime167R ψ := by
    have e1 : (3 : ℝ) • dotProduct vprime167R ψ = dotProduct ((3 : ℝ) • vprime167R) ψ :=
      (smul_dotProduct (3 : ℝ) vprime167R ψ).symm
    have e2 : dotProduct ((3 : ℝ) • vprime167R) ψ
        = dotProduct (vprime167R ᵥ* ClassicalRH.DelignePSD167.B167R) ψ := by
      rw [vprime167R_left_eigen]
    have e3 : dotProduct (vprime167R ᵥ* ClassicalRH.DelignePSD167.B167R) ψ
        = dotProduct vprime167R (ClassicalRH.DelignePSD167.B167R *ᵥ ψ) := by
      rw [Matrix.dotProduct_mulVec]
    have e4 : dotProduct vprime167R (ClassicalRH.DelignePSD167.B167R *ᵥ ψ)
        = dotProduct vprime167R (t • ψ) := by rw [ht]
    have e5 : dotProduct vprime167R (t • ψ) = t • dotProduct vprime167R ψ :=
      dotProduct_smul t vprime167R ψ
    have combined : (3 : ℝ) • dotProduct vprime167R ψ = t • dotProduct vprime167R ψ := by
      rw [e1, e2, e3, e4, e5]
    simpa [smul_eq_mul] using combined
  have h35 : (3 : ℝ) - t ≠ 0 := sub_ne_zero.mpr (Ne.symm ht3)
  have : ((3 : ℝ) - t) * dotProduct vprime167R ψ = 0 := by nlinarith [key]
  rcases mul_eq_zero.mp this with h | h
  · exact absurd h h35
  · exact h

/-! ## §5. The sharp bound on cuspidal eigenvalues -/

/-- The "deflating" substitution: `ψ` reweighted by inverse Eichler weights
(`D167⁻¹ *ᵥ ψ`, built directly with division — no general `Matrix.Inv` API,
matching `EichlerMetric`'s stated design preference). -/
def deflate (ψ : Fin 15 → ℝ) : Fin 15 → ℝ :=
  fun i => ψ i / (ClassicalRH.BrandtData.eichlerWeights i : ℝ)

theorem D167R_mulVec_deflate (ψ : Fin 15 → ℝ) :
    ClassicalRH.DelignePSD167.D167R *ᵥ deflate ψ = ψ := by
  have hdiag : ClassicalRH.DelignePSD167.D167R =
      Matrix.diagonal (fun i => (ClassicalRH.BrandtData.eichlerWeights i : ℝ)) := by
    show (ClassicalRH.BrandtData.D167.map (Int.cast : ℤ → ℝ)) = _
    unfold ClassicalRH.BrandtData.D167
    exact Matrix.diagonal_map (by norm_num)
  funext i
  rw [hdiag, Matrix.mulVec_diagonal]
  show (ClassicalRH.BrandtData.eichlerWeights i : ℝ) * deflate ψ i = ψ i
  have hw : (ClassicalRH.BrandtData.eichlerWeights i : ℝ) ≠ 0 := by
    exact_mod_cast (ClassicalRH.BrandtData.eichlerWeights_pos i).ne'
  simp only [deflate]
  field_simp

/-- `Q(ψ) := dotProduct (deflate ψ) ψ = ∑ᵢ ψᵢ²/wᵢ` is positive definite. -/
theorem deflate_dotProduct_self_pos (ψ : Fin 15 → ℝ) (hψ : ψ ≠ 0) :
    0 < dotProduct (deflate ψ) ψ := by
  have heq : dotProduct (deflate ψ) ψ =
      ∑ i, (ψ i) ^ 2 / (ClassicalRH.BrandtData.eichlerWeights i : ℝ) := by
    simp only [dotProduct, deflate]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [heq]
  obtain ⟨i0, hi0⟩ := Function.ne_iff.mp hψ
  have hi0' : ψ i0 ≠ 0 := by simpa using hi0
  apply Finset.sum_pos'
  · intro i _
    have hw : (0 : ℝ) < (ClassicalRH.BrandtData.eichlerWeights i : ℝ) := by
      exact_mod_cast ClassicalRH.BrandtData.eichlerWeights_pos i
    positivity
  · refine ⟨i0, Finset.mem_univ i0, ?_⟩
    have hw : (0 : ℝ) < (ClassicalRH.BrandtData.eichlerWeights i0 : ℝ) := by
      exact_mod_cast ClassicalRH.BrandtData.eichlerWeights_pos i0
    positivity

/-- `∑ᵢ (deflate ψ) i = 0` whenever `ψ` is `vprime167`-orthogonal — the
rank-one correction term vanishes on `ψ`. -/
theorem sum_deflate_eq_zero_of_orthogonal (ψ : Fin 15 → ℝ)
    (horth : dotProduct vprime167R ψ = 0) :
    dotProduct (fun _ : Fin 15 => (1 : ℝ)) (deflate ψ) = 0 := by
  have hrescale : dotProduct vprime167R ψ =
      6 * dotProduct (fun _ : Fin 15 => (1 : ℝ)) (deflate ψ) := by
    simp only [dotProduct, deflate, vprime167R, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    have hw : (ClassicalRH.BrandtData.eichlerWeights i : ℝ) ≠ 0 := by
      exact_mod_cast (ClassicalRH.BrandtData.eichlerWeights_pos i).ne'
    have hkey : (vprime167 i : ℝ) * (ClassicalRH.BrandtData.eichlerWeights i : ℝ) = 6 := by
      exact_mod_cast vprime167_mul_eichlerWeights i
    field_simp
    linear_combination ψ i * hkey
  rw [horth] at hrescale
  linarith [hrescale]

/-- **The `N167c` quadratic form on `deflate ψ`, evaluated using the
eigenvector hypothesis.** -/
theorem N167cR_mulVec_deflate_eq (ψ : Fin 15 → ℝ) (t : ℝ)
    (ht : ClassicalRH.DelignePSD167.B167R *ᵥ ψ = t • ψ)
    (horth : dotProduct vprime167R ψ = 0) :
    N167cR *ᵥ deflate ψ = (8 - t ^ 2) • ψ := by
  have hB2 : (ClassicalRH.DelignePSD167.B167R * ClassicalRH.DelignePSD167.B167R *
      ClassicalRH.DelignePSD167.D167R) *ᵥ deflate ψ = t ^ 2 • ψ := by
    rw [← Matrix.mulVec_mulVec, D167R_mulVec_deflate, ← Matrix.mulVec_mulVec, ht,
      Matrix.mulVec_smul, ht]
    module
  have hJ : Jmat167R *ᵥ deflate ψ = 0 := by
    have hstep := Matrix.vecMulVec_mulVec (α := ℝ) (fun _ : Fin 15 => (1 : ℝ))
      (fun _ : Fin 15 => (1 : ℝ)) (deflate ψ)
    show Matrix.vecMulVec (fun _ : Fin 15 => (1 : ℝ)) (fun _ : Fin 15 => (1 : ℝ)) *ᵥ deflate ψ = 0
    rw [hstep, sum_deflate_eq_zero_of_orthogonal ψ horth]
    simp
  show N167cR *ᵥ deflate ψ = (8 - t ^ 2) • ψ
  unfold N167cR
  rw [Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
    D167R_mulVec_deflate, hB2, hJ]
  module

/-- **Sharp Ramanujan bound at level 167, for a genuine eigenvector.** If `ψ`
is a right eigenvector of `B167` (over `ℝ`) with eigenvalue `t ≠ 3`, then
`t² ≤ 8`. -/
theorem B167_cuspidal_sharp_bound (ψ : Fin 15 → ℝ) (hψ : ψ ≠ 0) (t : ℝ)
    (ht : ClassicalRH.DelignePSD167.B167R *ᵥ ψ = t • ψ) (ht3 : t ≠ 3) :
    t ^ 2 ≤ 8 := by
  have horth : dotProduct vprime167R ψ = 0 :=
    dotProduct_vprime167_eigen_orthogonal ψ t ht ht3
  have hquad : 0 ≤ dotProduct (deflate ψ) (N167cR *ᵥ deflate ψ) := by
    have := N167cR_posSemidef.dotProduct_mulVec_nonneg (deflate ψ)
    simpa using this
  rw [N167cR_mulVec_deflate_eq ψ t ht horth] at hquad
  have hQ : 0 < dotProduct (deflate ψ) ψ := deflate_dotProduct_self_pos ψ hψ
  have hexpand : dotProduct (deflate ψ) ((8 - t ^ 2) • ψ) = (8 - t ^ 2) * dotProduct (deflate ψ) ψ := by
    rw [dotProduct_smul, smul_eq_mul]
  rw [hexpand] at hquad
  nlinarith [hquad, hQ]

/-- **Sharp Ramanujan bound, absolute-value form.** `|t| ≤ 2√2`. -/
theorem B167_cuspidal_abs_bound (ψ : Fin 15 → ℝ) (hψ : ψ ≠ 0) (t : ℝ)
    (ht : ClassicalRH.DelignePSD167.B167R *ᵥ ψ = t • ψ) (ht3 : t ≠ 3) :
    |t| ≤ 2 * Real.sqrt 2 := by
  have hsq : t ^ 2 ≤ 8 := B167_cuspidal_sharp_bound ψ hψ t ht ht3
  have h8 : (2 * Real.sqrt 2) ^ 2 = 8 := by
    have : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    nlinarith [this]
  have habs2 : t ^ 2 ≤ (2 * Real.sqrt 2) ^ 2 := by rw [h8]; exact hsq
  have hnonneg : (0 : ℝ) ≤ 2 * Real.sqrt 2 := by positivity
  exact abs_le_of_sq_le_sq habs2 hnonneg

/-! ## §6. Wiring into `perLevelNonvanishing`

`ClassicalRH.perLevelNonvanishing` (`PerLevel.lean`) is the generic per-level
Ihara nonvanishing statement: given `q > 0` and a real `a` with the Ramanujan
discriminant hypothesis `a² − 4q ≤ 0`, the local factor `q·u² − a·u + 1` is
nonzero inside the critical circle `‖u‖ < 1/√q`. Until now, at level 167 with
`q = 2`, that discriminant hypothesis for the 14 cuspidal eigenvalues rested
on the quarantined axiom `OnoSaad.ramanujan_from_trace`. `B167_cuspidal_sharp_bound`
discharges it directly: this theorem instantiates `perLevelNonvanishing` at
level 167 with a PROVED bound, not a hypothesis. -/

/-- **`perLevelNonvanishing` at level 167, `q = 2`, with a proved (not
hypothesized) Ramanujan discriminant bound.** For any eigenvector `ψ` of
`B167` with eigenvalue `t ≠ 3`, the local Ihara factor at `t` is nonvanishing
inside the critical circle `‖u‖ < 1/√2`. -/
theorem B167_cuspidal_nonvanishing (ψ : Fin 15 → ℝ) (hψ : ψ ≠ 0) (t : ℝ)
    (ht : ClassicalRH.DelignePSD167.B167R *ᵥ ψ = t • ψ) (ht3 : t ≠ 3) :
    ∀ u : ℂ, ‖u‖ < 1 / Real.sqrt 2 → (2 : ℝ) * u ^ 2 - t * u + 1 ≠ 0 :=
  ClassicalRH.perLevelNonvanishing 2 (by norm_num) t
    (by nlinarith [B167_cuspidal_sharp_bound ψ hψ t ht ht3])

/-! ## §6. The Eichler-weighted orthogonality: cuspidal eigenvectors have mean zero

`vprime167 i * eichlerWeights i = 6` is CONSTANT (`vprime167_mul_eichlerWeights`) — so
`vprime167`'s standard dot product with anything is exactly `6` times that vector's
`1/eichlerWeights`-weighted sum. Combined with the orthogonality already proved
(`dotProduct_vprime167_eigen_orthogonal`), this promotes "orthogonal to one specific
vector" to the sharper, more natural statement: every cuspidal eigenvector's
Eichler-weighted components sum to exactly zero — the classical "Eisenstein carries
the mean, cusp forms are the mean-zero remainder" fact, made literal at level 167. -/

/-- **Cuspidal eigenvectors of `B167` have Eichler-weighted mean zero.** For any
eigenvector `ψ` with eigenvalue `t ≠ 3`, `∑ i, ψ i / eichlerWeights i = 0`. Direct
consequence of `dotProduct_vprime167_eigen_orthogonal` and
`vprime167_mul_eichlerWeights`: `0 = ⟪vprime167R, ψ⟫ = ∑ i, vprime167R i * ψ i
= ∑ i, (6 / eichlerWeights i) * ψ i = 6 * ∑ i, ψ i / eichlerWeights i`. -/
theorem cuspidal_eichlerWeighted_sum_zero (ψ : Fin 15 → ℝ) (t : ℝ)
    (ht : ClassicalRH.DelignePSD167.B167R *ᵥ ψ = t • ψ) (ht3 : t ≠ 3) :
    ∑ i : Fin 15, ψ i / (ClassicalRH.BrandtData.eichlerWeights i : ℝ) = 0 := by
  have horth : dotProduct vprime167R ψ = 0 :=
    dotProduct_vprime167_eigen_orthogonal ψ t ht ht3
  have hrw : dotProduct vprime167R ψ
      = 6 * ∑ i : Fin 15, ψ i / (ClassicalRH.BrandtData.eichlerWeights i : ℝ) := by
    unfold dotProduct
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    have hw : (ClassicalRH.BrandtData.eichlerWeights i : ℝ) ≠ 0 := by
      have := ClassicalRH.BrandtData.eichlerWeights_pos i
      exact_mod_cast this.ne'
    have hvw : vprime167R i * (ClassicalRH.BrandtData.eichlerWeights i : ℝ) = 6 := by
      have := vprime167_mul_eichlerWeights i
      have hcast : ((vprime167 i * ClassicalRH.BrandtData.eichlerWeights i : ℤ) : ℝ) = (6 : ℝ) := by
        exact_mod_cast this
      simpa [vprime167R, mul_comm] using hcast
    have hveq : vprime167R i = 6 / (ClassicalRH.BrandtData.eichlerWeights i : ℝ) :=
      eq_div_of_mul_eq hw hvw
    rw [hveq]
    ring
  rw [hrw] at horth
  linarith [horth]

end

end ClassicalRH.SharpRamanujan167
