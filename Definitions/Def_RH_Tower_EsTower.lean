-- GENERATED definitions from intake/raw/plans_2026-11-02/es_tower/EsTower.lean@37fa95b3 (whole file; commit 37fa95b3, the Eichler-Shimura tower data and its Ramanujan, Hodge and pencil lemmas) :: RH.EsTower.lap, RH.EsTower.lap_apply, RH.EsTower.lap_form, RH.EsTower.lap_quad, RH.EsTower.lap_symm, RH.EsTower.lap_mulVec_m, RH.EsTower.lap_psd, RH.EsTower.symA, RH.EsTower.ESWeilDatum, RH.EsTower.ESWeilDatum.V, RH.EsTower.ESWeilDatum.acg, RH.EsTower.ESWeilDatum.mod, RH.EsTower.ESWeilDatum.Fr, RH.EsTower.ESWeilDatum.T, RH.EsTower.BrandtFacts, RH.EsTower.BrandtFacts.mk, RH.EsTower.BrandtFacts.q_prime, RH.EsTower.BrandtFacts.primes_prime, RH.EsTower.BrandtFacts.m_pos, RH.EsTower.BrandtFacts.nonneg, RH.EsTower.BrandtFacts.rowSum, RH.EsTower.BrandtFacts.selfAdj, RH.EsTower.EichlerCorrespondence, RH.EsTower.Jm, RH.EsTower.hodgeLap, RH.EsTower.hodgeLap_apply, RH.EsTower.hodgeLap_photon_right, RH.EsTower.hodgeLap_hodge, RH.EsTower.hodgeLap_pos, RH.EsTower.pencilForm, RH.EsTower.bil_swap, RH.EsTower.bil_perm, RH.EsTower.LevelData, RH.EsTower.LevelData.mk, RH.EsTower.LevelData.q, RH.EsTower.LevelData.m, RH.EsTower.LevelData.B, RH.EsTower.LevelData.primes, RH.EsTower.LevelData.ℓ₀, RH.EsTower.LevelData.ℓ₀_mem, RH.EsTower.LevelData.facts, RH.EsTower.LevelData.fr, RH.EsTower.LevelData.fr_invol, RH.EsTower.LevelData.m_fr, RH.EsTower.LevelData.B_fr, RH.EsTower.LevelData.B_comm, RH.EsTower.LevelData.μ, RH.EsTower.LevelData.form, RH.EsTower.LevelData.K, RH.EsTower.LevelData.form_eq, RH.EsTower.LevelData.rowSum0, RH.EsTower.LevelData.K_symm, RH.EsTower.LevelData.K_fr, RH.EsTower.LevelData.BW, RH.EsTower.LevelData.BK, RH.EsTower.LevelData.sum_m_pos, RH.EsTower.LevelData.toCascadeLevel, RH.EsTower.L167data
-- (intake copy intake/raw/plans_2026-11-02/es_tower/EsTower.lean; laid out at the pin as module Plans.Nov02.EsTower = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit37 (Stage 2 spans; namespaces `RH.Plans.FillM8` -> `RH.FillM8`).
-- Do not edit; frozen at Gate A.
import Definitions.Def_RH_CascadeBridge
import Definitions.Def_RH_Thesis_Ramanujan167
import Definitions.Def_RH_WeilCS
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.CharZero.Defs
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Algebra.Group.Action.Pi
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.GroupWithZero.Action.Defs
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.NeZero
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Module.Equiv.Basic
import Mathlib.Algebra.Module.Equiv.Defs
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.Module.NatInt
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.Submodule.Defs
import Mathlib.Algebra.Module.Submodule.Lattice
import Mathlib.Algebra.Module.Submodule.LinearMap
import Mathlib.Algebra.Module.Torsion.Free
import Mathlib.Algebra.NeZero
import Mathlib.Algebra.NoZeroSMulDivisors.Basic
import Mathlib.Algebra.NoZeroSMulDivisors.Defs
import Mathlib.Algebra.Notation.Defs
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Algebra.Order.GroupWithZero.Defs
import Mathlib.Algebra.Order.Monoid.Defs
import Mathlib.Algebra.Order.Monoid.Unbundled.Basic
import Mathlib.Algebra.Order.Monoid.Unbundled.Defs
import Mathlib.Algebra.Order.Ring.Cast
import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Algebra.Order.Ring.Unbundled.Basic
import Mathlib.Algebra.Order.Star.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Ring.CompTypeclasses
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Algebra.Ring.Nat
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Complex.Basic
import Mathlib.Data.ENat.Basic
import Mathlib.Data.ENat.Defs
import Mathlib.Data.Finset.BooleanAlgebra
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.FunLike.Equiv
import Mathlib.Data.Int.Cast.Basic
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.Data.Matrix.Diagonal
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Cast.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Real.Basic
import Mathlib.Data.Real.Star
import Mathlib.Data.Set.Defs
import Mathlib.Data.Set.Insert
import Mathlib.Data.SetLike.Basic
import Mathlib.GroupTheory.GroupAction.Hom
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.LinearAlgebra.DFinsupp
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Logic.Equiv.Basic
import Mathlib.Logic.Equiv.Defs
import Mathlib.Logic.Function.Basic
import Mathlib.Logic.Nontrivial.Defs
import Mathlib.Order.Basic
import Mathlib.Order.Defs.LinearOrder
import Mathlib.Order.Defs.PartialOrder
import Mathlib.Order.Hom.Basic
import Mathlib.Order.Lattice
import Mathlib.Order.Notation
import Mathlib.RingTheory.DedekindDomain.Basic
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.SimpleRing.Basic
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Convert
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Set
import Mathlib.Tactic.SimpRw
import Theorems.Thm_RH_Thesis_Ramanujan167_brandt167_row_sum
import Theorems.Thm_RH_Thesis_Ramanujan167_brandt167_selfAdjoint
import Theorems.Thm_RH_Thesis_Ramanujan167_frob167_comm

namespace RH.EsTower

section
open scoped RealInnerProductSpace
open Matrix
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The weighted graph Laplacian `(μ − B) W`, `W = diag(1/m)` (the level-167 `M167R = (3 − B) D` with `D = diag(6/mass)`,
here with the constant `6` replaced by `1`). -/
noncomputable def lap (m : ι → ℝ) (μ : ℝ) (B : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  ((μ • (1 : Matrix ι ι ℝ)) - B) * Matrix.diagonal (fun j => (m j)⁻¹)

end

end RH.EsTower

namespace RH.EsTower

section
open scoped RealInnerProductSpace
open Matrix
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem lap_apply (m : ι → ℝ) (μ : ℝ) (B : Matrix ι ι ℝ) (i j : ι) :
    lap m μ B i j = ((if i = j then μ else 0) - B i j) * (m j)⁻¹ := by
  simp [lap, Matrix.mul_diagonal, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply]

end

end RH.EsTower

namespace RH.EsTower

section
open scoped RealInnerProductSpace
open Matrix
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem lap_form (m : ι → ℝ) (hm : ∀ i, 0 < m i) (B : Matrix ι ι ℝ) (μ : ℝ) (x : ι → ℝ) :
    x ⬝ᵥ (lap m μ B *ᵥ x) = ∑ i, (μ * x i ^ 2 / m i - ∑ j, B i j * x i * x j / m j) := by
  simp only [dotProduct, mulVec, lap_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 : ∑ j, (if i = j then μ else 0) * (m j)⁻¹ * x j = μ * (m i)⁻¹ * x i := by
    simp [ite_mul, Finset.sum_ite_eq]
  have h2 : ∑ j, ((if i = j then μ else 0) - B i j) * (m j)⁻¹ * x j
      = μ * (m i)⁻¹ * x i - ∑ j, B i j * (m j)⁻¹ * x j := by
    rw [← h1, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [h2, mul_sub, Finset.mul_sum]
  congr 1
  · field_simp
  · exact Finset.sum_congr rfl fun j _ => by field_simp

end

end RH.EsTower

namespace RH.EsTower

section
open scoped RealInnerProductSpace
open Matrix
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem lap_quad (m : ι → ℝ) (hm : ∀ i, 0 < m i) (B : Matrix ι ι ℝ) (μ : ℝ)
    (hrow : ∀ i, ∑ j, B i j = μ) (hsa : ∀ i j, m i * B i j = m j * B j i) (x : ι → ℝ) :
    2 * (x ⬝ᵥ (lap m μ B *ᵥ x))
      = ∑ i, ∑ j, B i j * (x i * m j - x j * m i) ^ 2 / (m i * m j ^ 2) := by
  have key : ∀ i j, B i j * (x i * m j - x j * m i) ^ 2 / (m i * m j ^ 2)
      = B i j * x i ^ 2 / m i - 2 * (B i j * x i * x j / m j) + B j i * x j ^ 2 / m j := by
    intro i j
    have hi := (hm i).ne'
    have hj := (hm j).ne'
    have h := hsa i j
    field_simp
    linear_combination (x j ^ 2 * m i) * h
  have lhs := lap_form m hm B μ x
  rw [lhs]
  simp only [key, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have e1 : ∑ i, ∑ j, B i j * x i ^ 2 / m i = ∑ i, μ * x i ^ 2 / m i := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_div, ← Finset.sum_mul, hrow i]
  have e2 : ∑ i, ∑ j, B j i * x j ^ 2 / m j = ∑ i, μ * x i ^ 2 / m i := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_div, ← Finset.sum_mul, hrow j]
  rw [e1, e2]
  ring

end

end RH.EsTower

namespace RH.EsTower

section
open scoped RealInnerProductSpace
open Matrix
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem lap_symm (m : ι → ℝ) (hm : ∀ i, 0 < m i) (B : Matrix ι ι ℝ) (μ : ℝ)
    (hsa : ∀ i j, m i * B i j = m j * B j i) (i j : ι) : lap m μ B i j = lap m μ B j i := by
  rw [lap_apply, lap_apply]
  by_cases h : i = j
  · subst h; rfl
  · have h' : j ≠ i := fun e => h e.symm
    simp only [h, h', if_false]
    have hi := (hm i).ne'
    have hj := (hm j).ne'
    have := hsa i j
    field_simp
    linarith

end

end RH.EsTower

namespace RH.EsTower

section
open scoped RealInnerProductSpace
open Matrix
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem lap_mulVec_m (m : ι → ℝ) (hm : ∀ i, 0 < m i) (B : Matrix ι ι ℝ) (μ : ℝ)
    (hrow : ∀ i, ∑ j, B i j = μ) : lap m μ B *ᵥ m = 0 := by
  ext i
  simp only [mulVec, dotProduct, lap_apply, Pi.zero_apply]
  have : ∀ j, ((if i = j then μ else 0) - B i j) * (m j)⁻¹ * m j = (if i = j then μ else 0) - B i j := fun j => by
    rw [mul_assoc, inv_mul_cancel₀ (hm j).ne', mul_one]
  simp only [this, Finset.sum_sub_distrib, hrow]
  simp

end

end RH.EsTower

namespace RH.EsTower

section
open scoped RealInnerProductSpace
open Matrix
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Perron–Frobenius route (no Ramanujan).** A nonnegative, mass-self-adjoint matrix with constant row sum `μ`
gives a positive semidefinite Laplacian: this is all the level-167 `BH_hodge` uses. -/
theorem lap_psd (m : ι → ℝ) (hm : ∀ i, 0 < m i) (B : Matrix ι ι ℝ) (μ : ℝ) (hnn : ∀ i j, 0 ≤ B i j)
    (hrow : ∀ i, ∑ j, B i j = μ) (hsa : ∀ i j, m i * B i j = m j * B j i) (x : ι → ℝ) :
    0 ≤ x ⬝ᵥ (lap m μ B *ᵥ x) := by
  have h := lap_quad m hm B μ hrow hsa x
  have : 0 ≤ ∑ i, ∑ j, B i j * (x i * m j - x j * m i) ^ 2 / (m i * m j ^ 2) :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      div_nonneg (mul_nonneg (hnn i j) (sq_nonneg _)) (mul_nonneg (hm i).le (sq_nonneg _))
  linarith

end

end RH.EsTower

namespace RH.EsTower

section
open scoped RealInnerProductSpace
open Matrix
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `A = D^{1/2} B D^{-1/2}`. -/
noncomputable def symA (m : ι → ℝ) (B : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j => Real.sqrt (m i) * B i j / Real.sqrt (m j)

end

end RH.EsTower

namespace RH.EsTower

section
open scoped RealInnerProductSpace

/-- **The Eichler–Shimura–Weil datum at a prime `ℓ`**: what FLT's `Pic⁰` argument and Weil's theorem supply, after the
passage to a finite-dimensional complex vector space `V` (the `ℓ'`-adic Tate module of `J₀(q) mod ℓ`, tensored to `ℂ`).
* `Fr`, `Ver`: Frobenius push-forward and pull-back (FLT `frobeniusPushforwardGeomLevelPic0`, `frobeniusPullbackGeomLevelPic0`),
  `Ver ∘ Fr = ℓ` (FLT `frobeniusPullbackGeomLevelPic0_frobeniusPushforwardGeomLevelPic0`); `Fr ∘ Ver = ℓ` follows from
  `Fr` being bijective on `Pic⁰ ` (not stated in FLT; recorded as a field).
* `T = Fr + Ver`: FLT `heckeFibreGeomLevelPic0_eq_add` (`heckeFibreGeomLevelDivisor` is defined as push + pull).
* `weil`: the eigenvalues of `Fr` have absolute value `√ℓ` (Weil's RH for curves: roots of the zeta numerator,
  `weil_conjectures_curves`, `‖a‖ = q^{i/2}` for `i = 1`). -/
structure ESWeilDatum (ℓ : ℕ) where
  V : Type
  [acg : AddCommGroup V]
  [mod : Module ℂ V]
  [fd : FiniteDimensional ℂ V]
  Fr : Module.End ℂ V
  Ver : Module.End ℂ V
  Fr_Ver : Fr * Ver = (ℓ : Module.End ℂ V)
  Ver_Fr : Ver * Fr = (ℓ : Module.End ℂ V)
  T : Module.End ℂ V
  T_eq : T = Fr + Ver
  weil : ∀ α : ℂ, Module.End.HasEigenvalue Fr α → ‖α‖ = Real.sqrt ℓ

attribute [instance] ESWeilDatum.acg ESWeilDatum.mod ESWeilDatum.fd

end

end RH.EsTower

namespace RH.EsTower

section
open scoped RealInnerProductSpace
open Matrix
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- **The Brandt-module facts at level `q`**, as they hold for the actual Brandt matrices `B_ℓ(q)` on the `H(q)`
supersingular classes (at `q = 167`, `ℓ = 2` they are `brandt167_row_sum`, `brandt167_selfAdjoint`, `mass167_sum` and
nonnegativity by `decide`): positive Eichler masses, nonnegative entries, row sum `ℓ + 1`, self-adjointness for the mass
metric. -/
structure BrandtFacts (q : ℕ) (m : ι → ℝ) (B : ℕ → Matrix ι ι ℝ) (primes : Set ℕ) : Prop where
  q_prime : q.Prime
  primes_prime : ∀ ℓ ∈ primes, ℓ.Prime ∧ ℓ ≠ q
  m_pos : ∀ i, 0 < m i
  nonneg : ∀ ℓ ∈ primes, ∀ i j, 0 ≤ B ℓ i j
  rowSum : ∀ ℓ ∈ primes, ∀ i, ∑ j, B ℓ i j = (ℓ : ℝ) + 1
  selfAdj : ∀ ℓ ∈ primes, ∀ i j, m i * B ℓ i j = m j * B ℓ j i

end

end RH.EsTower

namespace RH.EsTower

section
open scoped RealInnerProductSpace
open Matrix
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- **THE missing link (d): the Eichler correspondence, in the form the chain consumes.** Every eigenvalue `λ` of the Brandt
matrix `B_ℓ(q)` on the photon-free part (a mass-orthogonal eigenvector) is a Hecke eigenvalue of `T_ℓ` on the
Eichler–Shimura–Weil datum of `J₀(q) mod ℓ`. Mathematically: Brandt module `= M₂(Γ₀(q))` as Hecke module (Eichler's basis
problem / Jacquet–Langlands at weight 2; geometrically divisors on the supersingular points of `X₀(q)` mod `q`,
Deligne–Rapoport, with the cusp part the character group of the toric part of `J₀(q)`, Ribet), and `T_ℓ` on `J₀(q)` is
`Fr + Ver` mod `ℓ` (Eichler–Shimura). Not in Lean. -/
def EichlerCorrespondence (m : ι → ℝ) (B : ℕ → Matrix ι ι ℝ) (primes : Set ℕ) : Prop :=
  ∀ ℓ ∈ primes, ∀ (v : ι → ℝ) (lam : ℝ), v ≠ 0 → m ⬝ᵥ v = 0 → B ℓ *ᵥ v = lam • v →
    ∃ D : ESWeilDatum ℓ, Module.End.HasEigenvalue D.T (lam : ℂ)

end

end RH.EsTower

namespace RH.EsTower

section
open scoped RealInnerProductSpace
open Matrix RH.WeilCS
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The all-ones matrix. -/
def Jm : Matrix ι ι ℝ := Matrix.of fun _ _ => 1

end

end RH.EsTower

namespace RH.EsTower

section
open scoped RealInnerProductSpace
open Matrix RH.WeilCS
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- **The level-`q` Hodge form**, built like `L167.BH`: `B(x, y) = (Σ x)(Σ y) − x · Lap y`, `Lap = (μ − B) W`. -/
noncomputable def hodgeLap (m : ι → ℝ) (μ : ℝ) (B : Matrix ι ι ℝ) : LinearMap.BilinForm ℝ (ι → ℝ) :=
  Matrix.toBilin' (Jm - lap m μ B)

end

end RH.EsTower

namespace RH.EsTower

section
open scoped RealInnerProductSpace
open Matrix RH.WeilCS
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem hodgeLap_apply (m : ι → ℝ) (μ : ℝ) (B : Matrix ι ι ℝ) (x y : ι → ℝ) :
    hodgeLap m μ B x y = (∑ i, x i) * (∑ j, y j) - x ⬝ᵥ (lap m μ B *ᵥ y) := by
  rw [hodgeLap, Matrix.toBilin'_apply', Matrix.sub_mulVec, dotProduct_sub]
  congr 1
  simp [Jm, dotProduct, mulVec, Finset.sum_mul]

end

end RH.EsTower

namespace RH.EsTower

section
open scoped RealInnerProductSpace
open Matrix RH.WeilCS
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem hodgeLap_photon_right (m : ι → ℝ) (hm : ∀ i, 0 < m i) (μ : ℝ) (B : Matrix ι ι ℝ)
    (hrow : ∀ i, ∑ j, B i j = μ) (x : ι → ℝ) :
    hodgeLap m μ B x m = (∑ i, x i) * (∑ j, m j) := by
  rw [hodgeLap_apply, lap_mulVec_m m hm B μ hrow]
  simp

end

end RH.EsTower

namespace RH.EsTower

section
open scoped RealInnerProductSpace
open Matrix RH.WeilCS
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- **`HodgeHyp` at every level, by Perron–Frobenius alone** (nonnegative entries, constant row sum, mass
self-adjointness): the photon `m` is the ample class and every class `B`-orthogonal to it has non-positive square. No
Ramanujan, no Eichler–Shimura. This is exactly the content of `L167.BH_hodge`. -/
theorem hodgeLap_hodge [Nonempty ι] (m : ι → ℝ) (hm : ∀ i, 0 < m i) (B : Matrix ι ι ℝ) (μ : ℝ)
    (hnn : ∀ i j, 0 ≤ B i j) (hrow : ∀ i, ∑ j, B i j = μ) (hsa : ∀ i j, m i * B i j = m j * B j i) :
    HodgeHyp (hodgeLap m μ B) m := by
  intro D hD
  have hpos : 0 < ∑ j, m j := Finset.sum_pos (fun j _ => hm j) Finset.univ_nonempty
  rw [hodgeLap_photon_right m hm μ B hrow] at hD
  have hsum : ∑ i, D i = 0 := by
    rcases mul_eq_zero.mp hD with h | h
    · exact h
    · exact absurd h hpos.ne'
  rw [hodgeLap_apply, hsum]
  have := lap_psd m hm B μ hnn hrow hsa D
  linarith

end

end RH.EsTower

namespace RH.EsTower

section
open scoped RealInnerProductSpace
open Matrix RH.WeilCS
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem hodgeLap_pos [Nonempty ι] (m : ι → ℝ) (hm : ∀ i, 0 < m i) (B : Matrix ι ι ℝ) (μ : ℝ)
    (hrow : ∀ i, ∑ j, B i j = μ) : 0 < hodgeLap m μ B m m := by
  have hpos : 0 < ∑ j, m j := Finset.sum_pos (fun j _ => hm j) Finset.univ_nonempty
  rw [hodgeLap_photon_right m hm μ B hrow]
  exact mul_pos hpos hpos

end

end RH.EsTower

namespace RH.EsTower

section
open scoped RealInnerProductSpace
open Matrix RH.WeilCS
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- **The pencil Hodge form** (task (i), the level-generic version of the certificate `N = 83·M(8 − B²) + m mᵀ`, with the
sign of a Hodge index form): `P(v, w) = (m·v)(m·w) − (b² ⟨v,w⟩_m − ⟨B v, B w⟩_m)`, `⟨v,w⟩_m = Σ mᵢ vᵢ wᵢ`. -/
noncomputable def pencilForm (m : ι → ℝ) (b : ℝ) (B : Matrix ι ι ℝ) : LinearMap.BilinForm ℝ (ι → ℝ) :=
  Matrix.toBilin' (vecMulVec m m - (b ^ 2) • Matrix.diagonal m + Bᵀ * Matrix.diagonal m * B)

end

end RH.EsTower

namespace RH.EsTower

section
open scoped RealInnerProductSpace
open Matrix RH.WeilCS RH.CascadeBridge
variable {ι : Type} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem bil_swap (K : Matrix ι ι ℝ) (hK : ∀ i j, K i j = K j i) (x y : ι → ℝ) :
    x ⬝ᵥ (K *ᵥ y) = y ⬝ᵥ (K *ᵥ x) := by
  simp only [dotProduct, mulVec, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hK i j]; ring

end

end RH.EsTower

namespace RH.EsTower

section
open scoped RealInnerProductSpace
open Matrix RH.WeilCS RH.CascadeBridge
variable {ι : Type} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem bil_perm (σ : ι → ι) (hσ : Function.Involutive σ) (K : Matrix ι ι ℝ)
    (hK : ∀ i j, K (σ i) (σ j) = K i j) (x y : ι → ℝ) :
    (fun i => x (σ i)) ⬝ᵥ (K *ᵥ (fun j => y (σ j))) = x ⬝ᵥ (K *ᵥ y) := by
  let e : Equiv.Perm ι := hσ.toPerm σ
  have h1 : ∀ i, (K *ᵥ (fun j => y (σ j))) i = (K *ᵥ y) (σ i) := fun i => by
    simp only [mulVec, dotProduct]
    have := Equiv.sum_comp e (fun j => K (σ i) j * y j)
    calc ∑ j, K i j * y (σ j) = ∑ j, K (σ i) (σ j) * y (σ j) := by
          exact Finset.sum_congr rfl fun j _ => by rw [hK i j]
      _ = ∑ j, K (σ i) j * y j := this
  simp only [dotProduct, h1]
  exact Equiv.sum_comp e (fun i => x i * (K *ᵥ y) i)

end

end RH.EsTower

namespace RH.EsTower

section
open scoped RealInnerProductSpace
open Matrix RH.WeilCS RH.CascadeBridge
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Everything needed to assemble the level-`q` cascade level: Brandt facts at the Hecke primes, the Fricke
(Atkin–Lehner = Frobenius) involution `fr` on the supersingular classes, and one base prime `ℓ₀` building the form. -/
structure LevelData (ι : Type) [Fintype ι] [DecidableEq ι] where
  q : ℕ
  m : ι → ℝ
  B : ℕ → Matrix ι ι ℝ
  primes : Set ℕ
  ℓ₀ : ℕ
  ℓ₀_mem : ℓ₀ ∈ primes
  facts : BrandtFacts q m B primes
  fr : ι → ι
  fr_invol : Function.Involutive fr
  m_fr : ∀ i, m (fr i) = m i
  B_fr : ∀ ℓ ∈ primes, ∀ i j, B ℓ (fr i) (fr j) = B ℓ i j
  B_comm : ∀ ℓ ∈ primes, B ℓ * B ℓ₀ = B ℓ₀ * B ℓ

end

end RH.EsTower

namespace RH.EsTower.LevelData

section
open scoped RealInnerProductSpace
open Matrix RH.WeilCS RH.CascadeBridge
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable (L : LevelData ι)

/-- `μ = ℓ₀ + 1`. -/
def μ : ℝ := (L.ℓ₀ : ℝ) + 1

end

end RH.EsTower.LevelData

namespace RH.EsTower.LevelData

section
open scoped RealInnerProductSpace
open Matrix RH.WeilCS RH.CascadeBridge
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable (L : LevelData ι)

/-- The Hodge form of the level. -/
noncomputable def form : LinearMap.BilinForm ℝ (ι → ℝ) := hodgeLap L.m L.μ (L.B L.ℓ₀)

end

end RH.EsTower.LevelData

namespace RH.EsTower.LevelData

section
open scoped RealInnerProductSpace
open Matrix RH.WeilCS RH.CascadeBridge
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable (L : LevelData ι)

/-- The kernel matrix `J − Lap`. -/
noncomputable def K : Matrix ι ι ℝ := Jm - lap L.m L.μ (L.B L.ℓ₀)

end

end RH.EsTower.LevelData

namespace RH.EsTower.LevelData

section
open scoped RealInnerProductSpace
open Matrix RH.WeilCS RH.CascadeBridge
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable (L : LevelData ι)

theorem form_eq (x y : ι → ℝ) : L.form x y = x ⬝ᵥ (L.K *ᵥ y) := by
  show Matrix.toBilin' (Jm - lap L.m L.μ (L.B L.ℓ₀)) x y = _
  rw [Matrix.toBilin'_apply']
  rfl

end

end RH.EsTower.LevelData

namespace RH.EsTower.LevelData

section
open scoped RealInnerProductSpace
open Matrix RH.WeilCS RH.CascadeBridge
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable (L : LevelData ι)

theorem rowSum0 : ∀ i, ∑ j, L.B L.ℓ₀ i j = L.μ := fun i => by
  rw [L.facts.rowSum L.ℓ₀ L.ℓ₀_mem i]; rfl

end

end RH.EsTower.LevelData

namespace RH.EsTower.LevelData

section
open scoped RealInnerProductSpace
open Matrix RH.WeilCS RH.CascadeBridge
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable (L : LevelData ι)

theorem K_symm (i j : ι) : L.K i j = L.K j i := by
  simp only [K, Matrix.sub_apply, Jm, Matrix.of_apply]
  rw [lap_symm L.m L.facts.m_pos _ L.μ (L.facts.selfAdj L.ℓ₀ L.ℓ₀_mem) i j]

end

end RH.EsTower.LevelData

namespace RH.EsTower.LevelData

section
open scoped RealInnerProductSpace
open Matrix RH.WeilCS RH.CascadeBridge
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable (L : LevelData ι)

theorem K_fr (i j : ι) : L.K (L.fr i) (L.fr j) = L.K i j := by
  simp only [K, Matrix.sub_apply, Jm, Matrix.of_apply, lap_apply, L.m_fr, L.B_fr L.ℓ₀ L.ℓ₀_mem]
  have : (L.fr i = L.fr j) ↔ (i = j) := L.fr_invol.injective.eq_iff
  simp only [this]

end

end RH.EsTower.LevelData

namespace RH.EsTower.LevelData

section
open scoped RealInnerProductSpace
open Matrix RH.WeilCS RH.CascadeBridge
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable (L : LevelData ι)

theorem BW (ℓ : ℕ) (hℓ : ℓ ∈ L.primes) :
    L.B ℓ * Matrix.diagonal (fun j => (L.m j)⁻¹) = Matrix.diagonal (fun j => (L.m j)⁻¹) * (L.B ℓ)ᵀ := by
  ext i j
  simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.transpose_apply]
  have hi := (L.facts.m_pos i).ne'
  have hj := (L.facts.m_pos j).ne'
  have := L.facts.selfAdj ℓ hℓ i j
  field_simp
  linarith

end

end RH.EsTower.LevelData

namespace RH.EsTower.LevelData

section
open scoped RealInnerProductSpace
open Matrix RH.WeilCS RH.CascadeBridge
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable (L : LevelData ι)

theorem BK (ℓ : ℕ) (hℓ : ℓ ∈ L.primes) : L.B ℓ * L.K = L.K * (L.B ℓ)ᵀ := by
  have hJ : L.B ℓ * Jm = Jm * (L.B ℓ)ᵀ := by
    ext i j
    simp only [Matrix.mul_apply, Jm, Matrix.of_apply, mul_one, one_mul, Matrix.transpose_apply]
    rw [L.facts.rowSum ℓ hℓ i, L.facts.rowSum ℓ hℓ j]
  have hc : L.B ℓ * (L.μ • (1 : Matrix ι ι ℝ) - L.B L.ℓ₀) = (L.μ • (1 : Matrix ι ι ℝ) - L.B L.ℓ₀) * L.B ℓ := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul,
      L.B_comm ℓ hℓ]
  have hl : L.B ℓ * lap L.m L.μ (L.B L.ℓ₀) = lap L.m L.μ (L.B L.ℓ₀) * (L.B ℓ)ᵀ := by
    rw [lap, ← Matrix.mul_assoc, hc, Matrix.mul_assoc, L.BW ℓ hℓ, ← Matrix.mul_assoc]
  rw [K, Matrix.mul_sub, Matrix.sub_mul, hJ, hl]

end

end RH.EsTower.LevelData

namespace RH.EsTower.LevelData

section
open scoped RealInnerProductSpace
open Matrix RH.WeilCS RH.CascadeBridge
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable (L : LevelData ι)

theorem sum_m_pos [Nonempty ι] : 0 < ∑ j, L.m j := Finset.sum_pos (fun j _ => L.facts.m_pos j) Finset.univ_nonempty

end

end RH.EsTower.LevelData

namespace RH.EsTower.LevelData

section
open scoped RealInnerProductSpace
open Matrix RH.WeilCS RH.CascadeBridge
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable (L : LevelData ι)

/-- **The cascade level at prime `q`**, built like `level167`: `V = ℝ^{H(q)}`, `B = J − (μ − B_{ℓ₀}) W`, photon the Eichler
mass vector, `F` the Fricke involution, `T ℓ = B_ℓᵀ`. `hodge` is Perron–Frobenius (`hodgeLap_hodge`). -/
noncomputable def toCascadeLevel [Nonempty ι] : CascadeLevel where
  V := ι → ℝ
  B := L.form
  H := L.m
  F := LinearMap.funLeft ℝ ℝ L.fr
  T := fun ℓ => Matrix.toLin' (L.B ℓ)ᵀ
  level := L.q
  level_prime := L.facts.q_prime
  primes := L.primes
  primes_prime := L.facts.primes_prime
  symm := fun a b => by
    rw [form_eq, form_eq]; exact bil_swap L.K L.K_symm a b
  pos := hodgeLap_pos L.m L.facts.m_pos (L.B L.ℓ₀) L.μ L.rowSum0
  hodge := hodgeLap_hodge L.m L.facts.m_pos (L.B L.ℓ₀) L.μ (L.facts.nonneg L.ℓ₀ L.ℓ₀_mem) L.rowSum0
    (L.facts.selfAdj L.ℓ₀ L.ℓ₀_mem)
  F_invol := fun v => by ext i; simp [LinearMap.funLeft_apply, L.fr_invol i]
  F_isom := fun a b => by
    rw [form_eq, form_eq]
    exact bil_perm L.fr L.fr_invol L.K L.K_fr a b
  F_H := by ext i; simp [LinearMap.funLeft_apply, L.m_fr i]
  T_selfAdj := fun ℓ hℓ a b => by
    rw [form_eq, form_eq]
    simp only [Matrix.toLin'_apply]
    have e1 : ((L.B ℓ)ᵀ *ᵥ a) ⬝ᵥ (L.K *ᵥ b) = a ⬝ᵥ ((L.B ℓ * L.K) *ᵥ b) := by
      rw [Matrix.mulVec_transpose, ← Matrix.mulVec_mulVec, ← Matrix.dotProduct_mulVec]
    have e2 : a ⬝ᵥ (L.K *ᵥ ((L.B ℓ)ᵀ *ᵥ b)) = a ⬝ᵥ ((L.K * (L.B ℓ)ᵀ) *ᵥ b) := by
      rw [Matrix.mulVec_mulVec]
    rw [e1, e2, L.BK ℓ hℓ]
  T_F := fun ℓ hℓ a => by
    ext i
    simp only [Matrix.toLin'_apply, LinearMap.funLeft_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    have := Equiv.sum_comp (L.fr_invol.toPerm L.fr) (fun j => L.B ℓ j (L.fr i) * a j)
    simp only [Function.Involutive.coe_toPerm] at this
    rw [← this]
    exact Finset.sum_congr rfl fun j _ => by rw [L.B_fr ℓ hℓ j i]
  T_H := fun ℓ hℓ => by
    ext i
    simp only [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.smul_apply, smul_eq_mul]
    have : ∀ j, L.B ℓ j i * L.m j = L.m i * L.B ℓ i j := fun j => by
      rw [mul_comm, ← L.facts.selfAdj ℓ hℓ i j]
    simp only [this, ← Finset.mul_sum, L.facts.rowSum ℓ hℓ i]
    ring

end

end RH.EsTower.LevelData

namespace RH.EsTower

section
open scoped RealInnerProductSpace
open Matrix RH.Thesis.Ramanujan167

/-- **Sanity check: the generic builder applies to the sealed level-167 data** (`ι = Fin 15`, `m = mass167`,
`B_2 = brandt167`, `fr = frob167`, `primes = {2}`). The `BrandtFacts` are the sealed `brandt167_row_sum`,
`brandt167_selfAdjoint`, kernel-decided nonnegativity and positivity; so `BrandtFacts` is not vacuous and `toCascadeLevel`
is the generic form of `level167` (same photon, same Fricke, same `T 2 = B₂ᵀ`; the Laplacian differs from `M167R` by the
constant `6`). -/
noncomputable def L167data : LevelData (Fin 15) where
  q := 167
  m := fun i => (mass167 i : ℝ)
  B := fun _ => brandt167.map (Int.cast : ℤ → ℝ)
  primes := {2}
  ℓ₀ := 2
  ℓ₀_mem := Set.mem_singleton 2
  facts :=
    { q_prime := by norm_num
      primes_prime := fun ℓ hℓ => by
        rw [Set.mem_singleton_iff.mp hℓ]; exact ⟨Nat.prime_two, by norm_num⟩
      m_pos := fun i => by
        have : ∀ i, 0 < mass167 i := by decide +kernel
        exact_mod_cast this i
      nonneg := fun ℓ _ i j => by
        have : ∀ i j : Fin 15, (0 : ℤ) ≤ brandt167 i j := by
          intro i j; fin_cases i <;> fin_cases j <;> decide
        simp only [Matrix.map_apply]
        exact_mod_cast this i j
      rowSum := fun ℓ hℓ i => by
        rw [Set.mem_singleton_iff.mp hℓ]
        have h := congrFun (brandt167_row_sum) i
        simp only [mulVec, dotProduct, mul_one] at h
        have : ((∑ j, brandt167 i j : ℤ) : ℝ) = 3 := by exact_mod_cast h
        push_cast at this
        simp only [Matrix.map_apply]
        rw [this]; norm_num
      selfAdj := fun ℓ _ i j => by
        have h := congrFun (congrFun brandt167_selfAdjoint i) j
        simp only [Matrix.diagonal_mul, Matrix.transpose_apply] at h
        simp only [Matrix.map_apply]
        exact_mod_cast h }
  fr := frob167
  fr_invol := fun i => by
    have : ∀ i, frob167 (frob167 i) = i := by decide
    exact this i
  m_fr := fun i => by
    have : ∀ i, mass167 (frob167 i) = mass167 i := by decide
    simp only [this]
  B_fr := fun ℓ _ i j => by
    have h := congrFun (congrFun frob167_comm i) j
    simp only [Matrix.submatrix_apply] at h
    simp only [Matrix.map_apply, h]
  B_comm := fun ℓ _ => rfl

end

end RH.EsTower
