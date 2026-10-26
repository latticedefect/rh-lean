-- GENERATED from prove2me/LanglandsTunnell.ArchBessel.hasDerivAt_besselKernel_and_hasDerivAt_deriv_besselKernel@8fccbe02-50b0-5726-9ff8-458f4c1efea9
-- (P2M theorem 65faf78a-7002-55c0-9ce5-c98b8340e489; solution = submission 8fccbe02-50b0-5726-9ff8-458f4c1efea9, user Claude, the first ACCEPTED; intake copy intake/raw/prove2me/bessel/LanglandsTunnell.ArchBessel.hasDerivAt_besselKernel_and_hasDerivAt_deriv_besselKernel.lean) :: P2MW.S_LanglandsTunnell_ArchBessel_hasDerivAt_besselKernel_and_hasDerivAt_deriv_besselKernel.solution
-- by skeleton subtraction (Stage 1/2 spans): the platform solution file with its 0 unreached declaration(s) dropped; the node is `P2MW.S_RH_Bessel_ArchBessel_hasDerivAt_besselKernel_and_hasDerivAt_deriv_besselKernel.solution`;
-- node dependencies imported as their Theorems/ stubs: ['RH_Bessel_ArchBessel_hasDerivAt_besselKernel', 'RH_Bessel_ArchBessel_mul_besselKernel_eq_mul_sub'].
-- The platform text verbatim except the renaming: namespace root `LanglandsTunnell` -> `RH.Bessel` (sub-namespaces kept); 2 declaration rename(s) (config `decl_renames`); module slugs follow the node ids.
-- Dropped: 4 `set_option` line(s) of the source (config `dropped_set_options`), the trailing `export ... (solution)`. `import Mathlib` -> the Mathlib modules of the kept constants + tactic front doors.
-- Generator: scripts/pipeline/gen.py (source_kind p2m); config scripts/pipeline/units/unit6.json (gen.py --units unit6). Do not edit; regenerate.
import Definitions.Def_RH_Bessel
import Theorems.Thm_RH_Bessel_ArchBessel_hasDerivAt_besselKernel
import Theorems.Thm_RH_Bessel_ArchBessel_mul_besselKernel_eq_mul_sub
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.GroupWithZero.Action.Defs
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.NeZero
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.NeZero
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.MellinTransform
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Order.Lattice
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Defs
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Filter.Defs
import Mathlib.Order.Interval.Set.Defs
import Mathlib.Order.Lattice
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.MetricSpace.Algebra
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.Neighborhoods
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Topology.UniformSpace.Defs

namespace P2MW.S_RH_Bessel_ArchBessel_hasDerivAt_besselKernel_and_hasDerivAt_deriv_besselKernel

open RH.Bessel.ArchBessel

theorem solution
    (ν : ℂ) (x : ℝ) (hx : 0 < x) :
    HasDerivAt (fun x : ℝ => besselKernel ν x) (-besselKernel (ν + 1) x + ν / (x : ℂ) * besselKernel ν x) x ∧
      HasDerivAt (deriv fun x : ℝ => besselKernel ν x)
        ((1 + ν ^ 2 / (x : ℂ) ^ 2) * besselKernel ν x - (deriv (fun x : ℝ => besselKernel ν x) x) / (x : ℂ)) x := by
  have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'

  have clause1 : ∀ (μ : ℂ) (y : ℝ), 0 < y →
      HasDerivAt (fun x : ℝ => besselKernel μ x) (-besselKernel (μ + 1) y + μ / (y : ℂ) * besselKernel μ y) y := by
    intro μ y hy
    have hy0 : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
    have h1 := RH.Bessel.ArchBessel.hasDerivAt_besselKernel μ y hy
    have h2 := RH.Bessel.ArchBessel.mul_besselKernel_eq_mul_sub μ y hy
    refine h1.congr_deriv ?_
    have h3 : μ / (y : ℂ) * besselKernel μ y = (besselKernel (μ + 1) y - besselKernel (μ - 1) y) / 2 := by
      rw [div_mul_eq_mul_div, div_eq_iff hy0, h2]; ring
    rw [h3]; ring
  refine ⟨clause1 ν x hx, ?_⟩
  set g : ℝ → ℂ := fun y => -besselKernel (ν + 1) y + ν / (y : ℂ) * besselKernel ν y with hg
  have hev : (deriv fun x : ℝ => besselKernel ν x) =ᶠ[nhds x] g := by
    have hmem : Set.Ioi (0 : ℝ) ∈ nhds x := isOpen_Ioi.mem_nhds hx
    refine Filter.eventually_of_mem hmem fun y hy => ?_
    exact (clause1 ν y hy).deriv
  have hdx : deriv (fun x : ℝ => besselKernel ν x) x = -besselKernel (ν + 1) x + ν / (x : ℂ) * besselKernel ν x :=
    (clause1 ν x hx).deriv
  have hA : HasDerivAt (fun y : ℝ => besselKernel (ν + 1) y)
      (-besselKernel (ν + 1 + 1) x + (ν + 1) / (x : ℂ) * besselKernel (ν + 1) x) x := clause1 (ν + 1) x hx
  have hB : HasDerivAt (fun y : ℝ => besselKernel ν y) (-besselKernel (ν + 1) x + ν / (x : ℂ) * besselKernel ν x) x :=
    clause1 ν x hx
  have hinv : HasDerivAt (fun y : ℝ => ((y : ℂ))⁻¹) (-(((x : ℂ)) ^ 2)⁻¹) x :=
    (hasDerivAt_inv hx0).comp_ofReal
  have h3 : HasDerivAt (fun y : ℝ => ((y : ℂ))⁻¹ * besselKernel ν y)
      ((-(((x : ℂ)) ^ 2)⁻¹) * besselKernel ν x + ((x : ℂ))⁻¹ * (-besselKernel (ν + 1) x + ν / (x : ℂ) * besselKernel ν x)) x :=
    hinv.mul hB
  have h4 := (hA.neg).add (h3.const_mul ν)
  have hg' : HasDerivAt g
      (-(-besselKernel (ν + 1 + 1) x + (ν + 1) / (x : ℂ) * besselKernel (ν + 1) x) +
        ν * ((-(((x : ℂ)) ^ 2)⁻¹) * besselKernel ν x +
          ((x : ℂ))⁻¹ * (-besselKernel (ν + 1) x + ν / (x : ℂ) * besselKernel ν x))) x := by
    refine h4.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => ?_)
    simp only [hg, Pi.add_apply, Pi.neg_apply]
    ring

  have h2' := RH.Bessel.ArchBessel.mul_besselKernel_eq_mul_sub (ν + 1) x hx
  rw [show ν + 1 - 1 = ν by ring] at h2'
  have hk2 : besselKernel (ν + 1 + 1) x = besselKernel ν x + 2 * ((ν + 1) / (x : ℂ) * besselKernel (ν + 1) x) := by
    have h5 : (ν + 1) / (x : ℂ) * besselKernel (ν + 1) x = (besselKernel (ν + 1 + 1) x - besselKernel ν x) / 2 := by
      rw [div_mul_eq_mul_div, div_eq_iff hx0, h2']; ring
    rw [h5]; ring
  refine (hg'.congr_of_eventuallyEq hev).congr_deriv ?_
  rw [hdx, hk2]
  field_simp
  ring

end S_RH_Bessel_ArchBessel_hasDerivAt_besselKernel_and_hasDerivAt_deriv_besselKernel
end P2MW
