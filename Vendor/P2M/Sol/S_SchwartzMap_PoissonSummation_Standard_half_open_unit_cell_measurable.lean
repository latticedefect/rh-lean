import Mathlib
import Vendor.P2M.Definitions.Def_SpherePacking
import P2M.Util -- rule WRAP: p2m_open

namespace P2MW.S_SchwartzMap_PoissonSummation_Standard_half_open_unit_cell_measurable -- rule WRAP: raw platform solution laid under its own namespace (vendor_p2m.py)
p2m_open "SchwartzMap SchwartzMap.PoissonSummation SchwartzMap.PoissonSummation.Standard" -- rule WRAP: the root namespaces the file works in stay open

set_option autoImplicit true
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 800000
open scoped BigOperators
open MeasureTheory
open SchwartzMap
open TopologicalSpace MeasureTheory
variable {d : ℕ}
open SchwartzMap.PoissonSummation SchwartzMap.PoissonSummation.Standard
open UnitAddTorus
namespace SchwartzMap.PoissonSummation.Standard
theorem _root_.P2MW.S_SchwartzMap_PoissonSummation_Standard_half_open_unit_cell_measurable.solution : MeasurableSet (halfOpenUnitCell (d := d)) := by
  have hset :
      halfOpenUnitCell (d := d) = ⋂ i : Fin d, {x : (EuclideanSpace ℝ (Fin d)) | x i ∈ Set.Ioc (0 : ℝ) 1} := by
    ext x
    simp [halfOpenUnitCell]
  have hcoord :
      ∀ i : Fin d, MeasurableSet {x : (EuclideanSpace ℝ (Fin d)) | x i ∈ Set.Ioc (0 : ℝ) 1} := by
    intro i
    have hproj : Measurable fun x : (EuclideanSpace ℝ (Fin d)) => x i := by
      simpa using!
        (PiLp.continuous_apply (p := (2 : ENNReal)) (β := fun _ : Fin d => ℝ) i).measurable
    exact hproj measurableSet_Ioc
  simpa [hset] using! MeasurableSet.iInter (ι := Fin d) hcoord
end SchwartzMap.PoissonSummation.Standard
