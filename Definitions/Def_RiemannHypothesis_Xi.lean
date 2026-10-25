-- GENERATED from thesis_final/16_riemann_hypothesis/lean_rh_final/RiemannHypothesis/Xi.lean @ new-physics 677706748
-- by skeleton subtraction (scripts/extract_decl_graph.lean + extract_sketch_info.lean spans). Def bundle: xi; module docstring dropped; project imports -> Definitions.
-- Do not edit; regenerate.
import Definitions.Def_RiemannHypothesis_Zeros
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.Analysis.Complex.JensenFormula
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.MeasureTheory.Integral.ExpDecay


namespace RiemannHypothesis.Xi

open Complex

/-- **ξ, entire**: `ξ(s) = s(s−1)/2·Λ₀(s) + ½`, which equals
`s(s−1)/2 · completedRiemannZeta s` away from `{0, 1}` and has
`ξ(0) = ξ(1) = ½`. Zeros of ξ = nontrivial zeros of ζ. -/
noncomputable def xi (s : ℂ) : ℂ :=
  s * (s - 1) / 2 * completedRiemannZeta₀ s + 1 / 2

end RiemannHypothesis.Xi
