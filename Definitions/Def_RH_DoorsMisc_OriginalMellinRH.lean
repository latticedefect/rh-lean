-- GENERATED definitions from intake/raw/plans_2026-11-01/collab/OriginalMellinRH.lean@30c89ebd (whole file; commit 30c89ebd, the twisted-bound door (Seth Schultz) and its no-go) :: RH.Collab.Mellin.zetaReg, RH.Collab.Mellin.zetaSing, RH.Collab.Mellin.vonM, RH.Collab.Mellin.psum, RH.Collab.Mellin.mellinCont, RH.Collab.Mellin.twist, RH.Collab.Mellin.symTwist, RH.Collab.Mellin.Ppair
-- (intake copy intake/raw/plans_2026-11-01/collab/OriginalMellinRH.lean; laid out at the pin as module Plans.Nov01.OriginalMellinRH = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit42 (Stage 2 spans; namespaces `ConnesVS` -> `RH.ConnesVS`, `Doubling` -> `RH.Doubling`).
-- Do not edit; frozen at Gate A.
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Data.Complex.Basic
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.Logic.Function.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.NumberTheory.ArithmeticFunction.Defs
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Interval.Finset.Defs
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Order.Interval.Set.Defs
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
import Mathlib.Topology.Defs.Filter

namespace RH.Collab.Mellin

section
open Complex Filter Topology Asymptotics MeasureTheory Set ComplexConjugate

/-- `(s - 1) ζ(s)`, with its limit `1` at `s = 1`. -/
noncomputable def zetaReg : ℂ → ℂ := Function.update (fun s => (s - 1) * riemannZeta s) 1 1

end

end RH.Collab.Mellin

namespace RH.Collab.Mellin

section
open Complex Filter Topology Asymptotics MeasureTheory Set ComplexConjugate

/-- `ζ(s) - 1/(s - 1)`, continued to `s = 1`. -/
noncomputable def zetaSing : ℂ → ℂ := dslope zetaReg 1

end

end RH.Collab.Mellin

namespace RH.Collab.Mellin

section
open Complex Filter Topology Asymptotics MeasureTheory Set ComplexConjugate

/-- The von Mangoldt function as complex coefficients. -/
noncomputable def vonM : ℕ → ℂ := fun n => (ArithmeticFunction.vonMangoldt n : ℂ)

end

end RH.Collab.Mellin

namespace RH.Collab.Mellin

section
open Complex Filter Topology Asymptotics MeasureTheory Set ComplexConjugate

/-- Partial sums of coefficients, as a function of a real cutoff. -/
noncomputable def psum (g : ℕ → ℂ) (x : ℝ) : ℂ := ∑ k ∈ Finset.Icc 1 ⌊x⌋₊, g k

end

end RH.Collab.Mellin

namespace RH.Collab.Mellin

section
open Complex Filter Topology Asymptotics MeasureTheory Set ComplexConjugate

/-- `w ∫_1^∞ (Σ_{k ≤ x} g k) x^{-(w+1)} dx`. -/
noncomputable def mellinCont (g : ℕ → ℂ) (w : ℂ) : ℂ :=
  w * ∫ x in Ioi (1 : ℝ), psum g x * (x : ℂ) ^ (-(w + 1))

end

end RH.Collab.Mellin

namespace RH.Collab.Mellin

section
open Complex Filter Topology Asymptotics MeasureTheory Set ComplexConjugate

/-- Coefficients twisted by `n^{-s}`. -/
noncomputable def twist (a : ℕ → ℂ) (s : ℂ) : ℕ → ℂ := fun n => a n * (n : ℂ) ^ (-s)

end

end RH.Collab.Mellin

namespace RH.Collab.Mellin

section
open Complex Filter Topology Asymptotics MeasureTheory Set ComplexConjugate

/-- The real (cosine) part of the twist at height `t`, doubled:
`a(n) (n^{-(1/2+it)} + n^{-(1/2-it)})`. -/
noncomputable def symTwist (a : ℕ → ℂ) (t : ℝ) : ℕ → ℂ :=
  twist a (1 / 2 + t * I) + twist a (1 / 2 - t * I)

end

end RH.Collab.Mellin

namespace RH.Collab.Mellin

section
open Complex Filter Topology Asymptotics MeasureTheory Set ComplexConjugate

/-- `zetaReg (1/2 + it + w) · zetaReg (1/2 - it + w)`, an entire function of `w`. -/
noncomputable def Ppair (t : ℝ) (w : ℂ) : ℂ :=
  zetaReg (1 / 2 + t * I + w) * zetaReg (1 / 2 - t * I + w)

end

end RH.Collab.Mellin
