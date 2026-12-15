-- PORT: from the math.inc Sphere-Packing-Lean corpus, thesis copy `intake/raw/thesis_rh/lean_rh_final/SpherePacking/ForMathlib/VolumeOfBalls.lean`
-- (Lean v4.28.0 there, v4.33.1 / Mathlib 0df444a here). Tom, 2026-12-14: "copy it from sphere packing".
-- PORT: every `-- PORT:` line below marks a change from that file; nothing else differs.
-- PORT: `module` dropped (the tree's Vendor files are not on the module system)
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls  -- PORT: was `public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls`

namespace SPPort  -- PORT: every name of this file is under `SPPort` (no clash with Mathlib or the tree)


/-!
# Volume of balls

This file proves results such as `EuclideanSpace.volume_ball_pos` and
`EuclideanSpace.volume_ball_lt_top`.
-/

open Metric MeasureTheory

variable {r : ℝ} {ι : Type*} [Fintype ι]

/-- The Lebesgue volume of a nontrivial Euclidean ball is positive. -/
theorem EuclideanSpace.volume_ball_pos [Nonempty ι] (x : EuclideanSpace ℝ ι) (hr : 0 < r) :  -- PORT: dropped `public` (module visibility)
    0 < volume (ball x r) := by
  simpa using measure_ball_pos (μ := volume) x hr

/-- The Lebesgue volume of a Euclidean ball is finite. -/
theorem EuclideanSpace.volume_ball_lt_top  -- PORT: dropped `public` (module visibility)
    [NullSingletonClass (volume : Measure (EuclideanSpace ℝ ι))] (x : EuclideanSpace ℝ ι) :  -- PORT: was `[NoAtoms …]`; `NoAtoms` is a deprecated alias of `NullSingletonClass` at our pin and no longer passes as a class binder
    volume (ball x r) < ⊤ := by
  simpa using measure_ball_lt_top (μ := volume) (x := x) (r := r)

end SPPort  -- PORT: see the namespace line
