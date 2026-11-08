import ActualEnergy
import Mathlib.LinearAlgebra.Dimension.Finrank

namespace DesertOctavian.V166

abbrev Plane := ℝ × ℝ
abbrev Model := V149.Place → Plane

def planeNorm (v : Plane) : ℝ := v.1 ^ 2 + v.2 ^ 2
def planeInner (v w : Plane) : ℝ := v.1 * w.1 + v.2 * w.2
def planeMul (v w : Plane) : Plane :=
  (v.1 * w.1 - v.2 * w.2, v.1 * w.2 + v.2 * w.1)
def modelNorm (x : Model) : ℝ := ∑ p, planeNorm (x p)
def modelInner (x y : Model) : ℝ := ∑ p, planeInner (x p) (y p)
def modelMul (a x : Model) : Model := fun p => planeMul (a p) (x p)
noncomputable def modelSingle (p : V149.Place) (v : Plane) : Model :=
  Pi.single p v

def ModelMixes (F : Model →ₗ[ℝ] Model) (p q : V149.Place) : Prop :=
  ∃ v : Plane, F (modelSingle q v) p ≠ 0

end DesertOctavian.V166
