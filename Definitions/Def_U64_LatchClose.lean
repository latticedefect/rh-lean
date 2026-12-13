-- GENERATED definitions from intake/raw/plans_2026-11-20/level_join/LatchClose.lean@48449bde7 (whole file; commit 48449bde7, plans 2026-11-20/level join: LatchClose) :: RH.LatchClose.Side, RH.LatchClose.Vec, RH.LatchClose.BrandtLevel, RH.LatchClose.cCoef, RH.LatchClose.Zmat, RH.LatchClose.eCoef, RH.LatchClose.specOp, RH.LatchClose.sgnR, RH.LatchClose.signOp, RH.LatchClose.Q5, RH.LatchClose.goldenSector, RH.LatchClose.goldenProj, RH.LatchClose.G, RH.LatchClose.QE, RH.LatchClose.phi4Witness, RH.LatchClose.phi4Lower, RH.LatchClose.primesUpTo, RH.LatchClose.rieszWeight
-- (intake copy intake/raw/plans_2026-11-20/level_join/LatchClose.lean; laid out at the pin as module Plans.Nov20.LatchClose = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Definitions.Def_RH_NaturalHodge
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Algebra.Group.Action.Pi
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.GroupWithZero.Action.Defs
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.Nat
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Module.Equiv.Defs
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.Submodule.Defs
import Mathlib.Algebra.Module.Submodule.Lattice
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Algebra.Ring.CompTypeclasses
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Algebra.Star.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.InnerProductSpace.Symmetric
import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.Normed.Lp.WithLp
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.RCLike.Lemmas
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.ENNReal.Basic
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.FunLike.Equiv
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Real.Basic
import Mathlib.Data.SetLike.Basic
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.DFinsupp
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Trace
import Mathlib.NumberTheory.ArithmeticFunction.Defs
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.NumberTheory.Real.GoldenRatio
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Defs
import Mathlib.Order.Interval.Finset.Defs
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Order.Lattice
import Mathlib.Order.Nat
import Mathlib.RingTheory.Finiteness.Defs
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
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Basic
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.MetricSpace.Pseudo.Constructions
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs
import Vendor.Whole.Nov11.BornFloor

namespace RH.LatchClose

noncomputable section
open Matrix RH.Thesis
open scoped InnerProductSpace

/-- The side conditions of the latch on a window: level `y > 1`, `v` and its Hecke image at `q` windows, pole moment `0`. -/
def Side (q : ℕ) (y : ℝ) (v : ℝ → ℝ) : Prop :=
  1 < y ∧ IsWindow y v ∧ IsWindow y (RH.NaturalHodge.heckeW q v) ∧ poleMoment v = 0

end

end RH.LatchClose

namespace RH.LatchClose

noncomputable section
open Matrix RH.Thesis
open scoped InnerProductSpace

/-- The thesis's ambient space of a level of rank `n`. -/
abbrev Vec (n : ℕ) := EuclideanSpace ℝ (Fin n)

end

end RH.LatchClose

namespace RH.LatchClose

noncomputable section
open Matrix RH.Thesis
open scoped InnerProductSpace

/-- The thesis's Brandt level (the sealed copy in `RH.BornFloor`): a Hermitian Hecke family `Tm`, with the photon an
eigenvector of `Tm 2` at eigenvalue `qp1`. -/
abbrev BrandtLevel := RH.BornFloor.BrandtLevel

end

end RH.LatchClose

namespace RH.LatchClose

noncomputable section
open Matrix RH.Thesis
open scoped InnerProductSpace

/-- `c_m = Λ(m) m^{-1/2} g(log m)`: the window-weighted prime coefficient, as in the prime comb of the Weil form. -/
def cCoef (g : ℝ → ℝ) (m : ℕ) : ℝ :=
  (ArithmeticFunction.vonMangoldt m) * (m : ℝ) ^ (-(1 : ℝ) / 2) * g (Real.log (m : ℝ))

end

end RH.LatchClose

namespace RH.LatchClose

noncomputable section
open Matrix RH.Thesis
open scoped InnerProductSpace

/-- The level's witness matrix `Z = Σ_{1 ≤ m ≤ ⌊x⌋} c_m T_m`. -/
def Zmat (bl : BrandtLevel) (x : ℝ) (g : ℝ → ℝ) : Matrix (Fin bl.dim) (Fin bl.dim) ℝ :=
  ∑ m ∈ Finset.Icc 1 ⌊x⌋₊, cCoef g m • bl.Tm m

end

end RH.LatchClose

namespace RH.LatchClose

noncomputable section
open Matrix RH.Thesis
open scoped InnerProductSpace

/-- The photon normalization `e = Σ_{1 ≤ m ≤ ⌊x⌋} c_m σ₁(m)/√m`. -/
def eCoef (_bl : BrandtLevel) (x : ℝ) (g : ℝ → ℝ) : ℝ :=
  ∑ m ∈ Finset.Icc 1 ⌊x⌋₊, cCoef g m * (ArithmeticFunction.sigma 1 m : ℝ) / Real.sqrt (m : ℝ)

end

end RH.LatchClose

namespace RH.LatchClose

noncomputable section
open Matrix RH.Thesis
open scoped InnerProductSpace

/-- The functional calculus of a symmetric operator on `Vec n`: `φ` applied to its eigenvalues on its eigenbasis. -/
def specOp {n : ℕ} {T : Vec n →ₗ[ℝ] Vec n} (hT : T.IsSymmetric) (hn : Module.finrank ℝ (Vec n) = n)
    (φ : ℝ → ℝ) : Vec n →ₗ[ℝ] Vec n :=
  (hT.eigenvectorBasis hn).toBasis.constr ℝ (fun i => φ (hT.eigenvalues hn i) • hT.eigenvectorBasis hn i)

end

end RH.LatchClose

namespace RH.LatchClose

noncomputable section
open Matrix RH.Thesis
open scoped InnerProductSpace

/-- The sign function, `+1` at `0`. -/
def sgnR (t : ℝ) : ℝ := if 0 ≤ t then 1 else -1

end

end RH.LatchClose

namespace RH.LatchClose

noncomputable section
open Matrix RH.Thesis
open scoped InnerProductSpace

/-- The sign of the level's Hecke-2 operator, by the functional calculus. -/
def signOp (bl : BrandtLevel) : Vec bl.dim →ₗ[ℝ] Vec bl.dim :=
  specOp (Matrix.isSymmetric_toEuclideanLin_iff.mpr (bl.Tm_hermitian 2)) finrank_euclideanSpace_fin sgnR

end

end RH.LatchClose

namespace RH.LatchClose

noncomputable section
open Matrix RH.Thesis
open scoped InnerProductSpace

/-- The Born–Krein term `Q₅ = (12/(p−1)) (Tr(sgn(T₂) Z²) − e²)`. -/
def Q5 (bl : BrandtLevel) (x : ℝ) (g : ℝ → ℝ) : ℝ :=
  (12 / ((bl.p : ℝ) - 1)) *
    (LinearMap.trace ℝ (Vec bl.dim) (signOp bl ∘ₗ (Zmat bl x g ^ 2).toEuclideanLin) - eCoef bl x g ^ 2)

end

end RH.LatchClose

namespace RH.LatchClose

noncomputable section
open Matrix RH.Thesis
open scoped InnerProductSpace

/-- The golden sector: the sum of the eigenspaces of `T₂` at the roots `φ⁻¹` and `−φ` of `T² + T − 1`. -/
def goldenSector (bl : BrandtLevel) : Submodule ℝ (Vec bl.dim) :=
  Module.End.eigenspace (bl.Tm 2).toEuclideanLin Real.goldenRatio⁻¹ ⊔
    Module.End.eigenspace (bl.Tm 2).toEuclideanLin (-Real.goldenRatio)

end

end RH.LatchClose

namespace RH.LatchClose

noncomputable section
open Matrix RH.Thesis
open scoped InnerProductSpace

/-- The orthogonal projection onto the golden sector. -/
def goldenProj (bl : BrandtLevel) : Vec bl.dim →ₗ[ℝ] Vec bl.dim :=
  ((goldenSector bl).starProjection : Vec bl.dim →ₗ[ℝ] Vec bl.dim)

end

end RH.LatchClose

namespace RH.LatchClose

noncomputable section
open Matrix RH.Thesis
open scoped InnerProductSpace

/-- The golden witness `G = (12/(p−1)) Tr((P Z P)²)`, `P` the golden projection, `Z` the witness matrix. -/
def G (bl : BrandtLevel) (x : ℝ) (g : ℝ → ℝ) : ℝ :=
  (12 / ((bl.p : ℝ) - 1)) * LinearMap.trace ℝ (Vec bl.dim)
    ((goldenProj bl ∘ₗ (Zmat bl x g).toEuclideanLin ∘ₗ goldenProj bl) ∘ₗ
      (goldenProj bl ∘ₗ (Zmat bl x g).toEuclideanLin ∘ₗ goldenProj bl))

end

end RH.LatchClose

namespace RH.LatchClose

noncomputable section
open Matrix RH.Thesis
open scoped InnerProductSpace

/-- The boson witness `QE = (12/(p−1)) (Tr(Z²) − e²)`. -/
def QE (bl : BrandtLevel) (x : ℝ) (g : ℝ → ℝ) : ℝ :=
  (12 / ((bl.p : ℝ) - 1)) *
    (LinearMap.trace ℝ (Vec bl.dim) ((Zmat bl x g ^ 2).toEuclideanLin) - eCoef bl x g ^ 2)

end

end RH.LatchClose

namespace RH.LatchClose

noncomputable section
open Matrix RH.Thesis
open scoped InnerProductSpace

/-- The thesis's φ⁴-completed witness `Q₅ + (3/4) QE + 2 G`. -/
def phi4Witness (bl : BrandtLevel) (x : ℝ) (g : ℝ → ℝ) : ℝ :=
  Q5 bl x g + (3 / 4) * QE bl x g + 2 * G bl x g

end

end RH.LatchClose

namespace RH.LatchClose

noncomputable section
open Matrix RH.Thesis
open scoped InnerProductSpace

/-- The φ⁴ lower-bound form on a level: `(3/4) QE + 2 G`, the φ⁴ witness without its Born–Krein term. Proof path: the
nonnegative level quantity the latch is closed from. -/
def phi4Lower (bl : BrandtLevel) (x : ℝ) (g : ℝ → ℝ) : ℝ :=
  (3 / 4) * QE bl x g + 2 * G bl x g

end

end RH.LatchClose

namespace RH.LatchClose

noncomputable section
open Matrix RH.Thesis
open scoped InnerProductSpace

/-- The primes `p ≤ X`. -/
def primesUpTo (X : ℝ) : Finset ℕ := (Finset.Iic ⌊X⌋₊).filter Nat.Prime

end

end RH.LatchClose

namespace RH.LatchClose

noncomputable section
open Matrix RH.Thesis
open scoped InnerProductSpace

/-- The Riesz weight `log p · (X/p − 1)`. -/
def rieszWeight (X : ℝ) (p : ℕ) : ℝ := Real.log p * (X / p - 1)

end

end RH.LatchClose
