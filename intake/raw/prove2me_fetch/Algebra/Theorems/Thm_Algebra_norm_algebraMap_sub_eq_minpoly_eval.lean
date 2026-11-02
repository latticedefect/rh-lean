import Mathlib.RingTheory.Norm.Transitivity

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false

theorem Algebra.norm_algebraMap_sub_eq_minpoly_eval {F F' : Type*} [Field F] [Field F'] [Algebra F F'] [Module.Finite F F'] (x : F') (hdeg : (minpoly F x).natDegree = Module.finrank F F') (c : F) : Algebra.norm F (algebraMap F F' c - x) = (minpoly F x).eval c := by sorry
