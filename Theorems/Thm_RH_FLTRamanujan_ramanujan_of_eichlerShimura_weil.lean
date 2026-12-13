-- GENERATED statement from intake/raw/plans_2026-11-19/flt_ramanujan/RamanujanFromWeil.lean@0c7dfaf9f (whole file; commit 0c7dfaf9f, plans 2026-11-19/flt ramanujan: RamanujanFromWeil) :: RH.FLTRamanujan.ramanujan_of_eichlerShimura_weil
-- (intake copy intake/raw/plans_2026-11-19/flt_ramanujan/RamanujanFromWeil.lean; laid out at the pin as module Plans.Nov19.RamanujanFromWeil = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_FLTRamanujan_ramanujan_of_eichlerShimura_weil
import Definitions.Def_U64_LatticeClasses
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.Algebra.Hom
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.GroupWithZero.Action.Defs
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.Module.NatInt
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.FunLike.Equiv
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.Logic.Equiv.Defs

namespace RH.FLTRamanujan

section
open Polynomial Matrix

/-- **Door: Eichler–Shimura and Weil on any abelian group, with a Hecke-equivariant copy of the family's cusp space,
give Ramanujan for the family.** `σ` (Frobenius) is onto with `σ² − Tσ + q = 0` and `P(σ) = 0`, `P` monic with every
complex root of norm `√q`; `htransfer` says every integer polynomial that kills `T` kills the count matrix on the
mass-zero vectors. On the proof path: `hES` is FLT's `frobeniusQuadratic_tateModule_jZero`, `hPσ` and `hroots` its Weil
polynomial for `X_H` mod `q` carried to `J₀` by the reduction theorems and the `JH ⊤ ≃ JZero` bridge, `htransfer` its
toric part of `J₀(p)` as the supersingular character lattice (`exists_cartierAnchor_toricMonodromyPart_ssHeckeFamilyC`)
with the supersingular matrix read as the family's count. -/
@[blueprint "thm:rh-fltramanujan-ramanujan-of-eichlershimura-weil"]
theorem ramanujan_of_eichlerShimura_weil {ι : Type*} [Fintype ι] [DecidableEq ι]
    (F : YangMills.HalfStepFamily ι) (P : ℤ[X]) (hP : P.Monic) (hq : 0 < F.q)
    (hroots : ∀ z : ℂ, (P.map (Int.castRingHom ℂ)).IsRoot z → ‖z‖ = Real.sqrt F.q)
    {G : Type*} [AddCommGroup G] (σ T : Module.End ℤ G) (hσ : Function.Surjective σ)
    (hES : ∀ x, σ (σ x) - T (σ x) + F.q • x = 0) (hPσ : ∀ x, aeval σ P x = 0)
    (htransfer : ∀ R : ℤ[X], (∀ x, aeval T R x = 0) → ∀ u : ι → ℝ, ∑ i, F.mass i * u i = 0 →
      aeval (Matrix.of fun i j => (F.count i j : ℝ)) (R.map (Int.castRingHom ℝ)) *ᵥ u = 0) :
    F.Ramanujan := by p2m_exact_reverting @P2MW.S_RH_FLTRamanujan_ramanujan_of_eichlerShimura_weil.solution

end

end RH.FLTRamanujan
