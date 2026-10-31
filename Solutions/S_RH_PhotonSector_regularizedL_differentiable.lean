-- GENERATED from new-physics/brandt_bridge/BrandtBridge/PhotonSector.lean @ 406163015 :: BrandtBridge.Bridge.PhotonSector.regularizedL_differentiable
-- by skeleton subtraction (Stage 1/2 spans): the node's declaration verbatim with its proof, renamed `solution`, plus its
-- inline helpers [] (each module's skeleton kept: namespaces, variables, opens),
-- declared `private` in their real namespaces (so dot notation finds them and files cannot clash); the node is `_root_.P2MW.S_RH_PhotonSector_regularizedL_differentiable.solution`;
-- node dependencies imported as their Theorems/ stubs: ['RH_PhotonSector_Leta0_differentiableAt', 'RH_PhotonSector_chiNeg3_ne_one', 'RH_PhotonSector_regularizedL_eq', 'RH_PhotonSector_regularizedL_one'].
-- Generator: scripts/pipeline/gen.py; config scripts/pipeline/units/unit8.json, wave <= 1 (gen.py --units unit2,unit3,unit8 --wave 1).
-- `import Mathlib` -> the Mathlib modules of the kept constants (translated to 0df444a) + tactic front doors. Do not edit; regenerate.
import Definitions.Def_RH_PhotonSector_Leta0
import Definitions.Def_RH_DualCancel_Coeffs
import Definitions.Def_RH_PhotonSector_PhotonTower
import Theorems.Thm_RH_PhotonSector_Leta0_differentiableAt
import Theorems.Thm_RH_PhotonSector_chiNeg3_ne_one
import Theorems.Thm_RH_PhotonSector_regularizedL_eq
import Theorems.Thm_RH_PhotonSector_regularizedL_one
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.GroupWithZero.Action.Defs
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.Module.Defs
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Congr
import Mathlib.Analysis.Calculus.FDeriv.Defs
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Field.Lemmas
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Set.Defs
import Mathlib.Data.Set.Operations
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Filter.Defs
import Mathlib.Order.Filter.Tendsto
import Mathlib.Order.Notation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Field
import Mathlib.Topology.Algebra.Module.ModuleTopology
import Mathlib.Topology.Algebra.Monoid.Defs
import Mathlib.Topology.Algebra.Ring.Basic
import Mathlib.Topology.Continuous
import Mathlib.Topology.ContinuousOn
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.GDelta.MetrizableSpace
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.Metrizable.Uniformity
import Mathlib.Topology.Neighborhoods
import Mathlib.Topology.NhdsWithin
import Mathlib.Topology.Separation.Basic
import Mathlib.Topology.Separation.GDelta
import Mathlib.Topology.Separation.Regular
import Mathlib.Topology.UniformSpace.Defs

-- ---- from PhotonSector.lean
/-! ## `DualCancel` (ported verbatim)

# Which characters a CM vector can carry with its dual cancelled; ζ lives in the photon (2026-10-20)

`G` is the class group `Pic(O_c)` (written additively), and the CM points form a `G`-torsor. A vector on
the CM orbit is `c : G → ℂ`. On the CM window, `#Hom_n(E_x, E_y) = R(y − x)` depends only on the class
difference, with `R(−g) = R(g)`. Frobenius (the Atkin–Lehner `W`) acts on the CM points by `x ↦ −x`. So
the level's main and dual coefficients on the window are
`S = Σ_{x,y} c̄(x) c(y) R(y − x)` and `D = Σ_{x,y} c̄(x) c(−y) R(y − x)`.

* `mainCoeff_eq`, `dualCoeff_eq`: `S = Σ_g A(g) R(g)` and `D = Σ_g B(g) R(g)`, where
  `A(g) = Σ_x c̄(x) c(x + g)` and `B(g) = Σ_x c̄(x) c(−(x + g))`.
* `dualCoeff_eq_zero_of_antisymm`: if `B` is odd, the dual vanishes for every symmetric `R`.
* **The real-character obstruction** (`sum_mul_char_eq_zero_of_antisymm`,
  `main_weight_real_char_eq_zero`). If the dual cancels, then `Σ_x c(x) χ(x) = 0` for every real
  character `χ`, so `S` carries no weight on `χ`. For the trivial character, `Σ_x c(x) = 0`. A CM vector
  with cancelled dual therefore cannot reach `ζ_K` or any real-character L-function. `ζ` has to come
  from outside the CM cusp vectors: from the photon (Eisenstein) sector, whose L-function is `ζ(s)ζ(s−1)`.
* **The complex characters cancel** (`B_char_eq_zero`, `dualCoeff_char_eq_zero`, `mainCoeff_char`). For
  `c = ψ` a character with `ψ² ≠ 1`, `B ≡ 0` and `S = |G| Σ_g ψ(g) R(g)`. This is the cubic ring class
  case, measured exactly (`D(n) = 0` on the window at `p = 5003, 20021, 50021`).
-/

namespace RH.DualCancel

open scoped ComplexConjugate

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-! ## The complex characters cancel -/

end RH.DualCancel

namespace RH

noncomputable section
open Filter Topology ArithmeticFunction

namespace PhotonSector

/-! ## The target `L(η₀, s) = ζ(s)·L(χ₋₃, s)`, from Mathlib -/

/-- **`regularizedL` is entire** (Mathlib: `riemannZeta_residue_one`, `differentiableAt_riemannZeta`,
`DirichletCharacter.differentiable_LFunction` for `χ₋₃ ≠ 1`, and the removable singularity theorem
`Complex.differentiableOn_compl_singleton_and_continuousAt_iff`). -/
theorem _root_.P2MW.S_RH_PhotonSector_regularizedL_differentiable.solution : Differentiable ℂ regularizedL := by
  have hL : Differentiable ℂ (DirichletCharacter.LFunction chiNeg3) :=
    DirichletCharacter.differentiable_LFunction chiNeg3_ne_one
  rw [← differentiableOn_univ, ← Complex.differentiableOn_compl_singleton_and_continuousAt_iff
    Filter.univ_mem]
  constructor
  · intro z hz
    have hz1 : z ≠ 1 := hz.2
    have hd : DifferentiableAt ℂ (fun s => (s - 1) * Leta0 s) z :=
      (differentiableAt_id.sub_const 1).mul (Leta0_differentiableAt hz1)
    have heq : regularizedL =ᶠ[𝓝 z] fun s => (s - 1) * Leta0 s := by
      filter_upwards [isOpen_ne.mem_nhds hz1] with s hs
      exact regularizedL_eq hs
    exact (heq.differentiableAt_iff.mpr hd).differentiableWithinAt
  · rw [← continuousWithinAt_compl_self, ContinuousWithinAt, regularizedL_one]
    have ht : Tendsto (fun s => (s - 1) * riemannZeta s * DirichletCharacter.LFunction chiNeg3 s)
        (𝓝[≠] 1) (𝓝 (1 * DirichletCharacter.LFunction chiNeg3 1)) :=
      riemannZeta_residue_one.mul (hL.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    rw [one_mul] at ht
    refine ht.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    rw [regularizedL_eq hs, Leta0, mul_assoc]

end PhotonSector

end

end RH
