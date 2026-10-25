/-
Copyright (c) 2026 the Brandt-FCC-Kerr framework authors.
Released under Apache 2.0 license.
-/
import Framework.Vendored.FourLevelPackage
import Framework.Vendored.SpinCountsByDecide
import Framework.Vendored.CoxeterExponentsCheck
import Framework.Vendored.BernoulliPrimeIdentities
import Framework.Vendored.IntegerMassGapPositivity
import Framework.Vendored.WalkCountsHashimoto
import Framework.Vendored.GoldenIdentity
import Framework.Vendored.ThroatMeasureFromMathlib
import Framework.Vendored.ViazovskaCCMTemplate
import Framework.Vendored.LeeYangScaffold
import Framework.Vendored.FoldUnfoldOperator
import Framework.Vendored.YangMillsAtLevel167
import Framework.Vendored.RiemannHypothesisAtLevel167
import Framework.Vendored.OneOSReconstructionTwoPrizes
-- SpherePackingWire excluded pending `require «SpherePacking»` in lakefile

/-!
# `Framework.Vendored` — typed-substrate bridges to external Lean ecosystems

This namespace aggregates the framework's vendored / bridge files connecting
to four external Lean substrates:

- **Mathlib** (mature): completedRiemannZeta, Gammaℝ, ModularForm, CuspForm,
  GoldenRatio, Petersson, Eisenstein series, JacobiTheta, q-expansions.
- **Sphere-Packing-Lean** (sorry-free at d=8, d=24): Viazovska's magic
  functions, E_8 and Leech optimality + uniqueness, Cohn-Elkies LP bound.
- **math-inc/RiemannHypothesisCurves** (sorry-free): Bombieri-Stepanov for
  hyperelliptic curves over F_q (parallel route to framework's graph-RH).
- **FLT** (Imperial College / Buzzard, partial): Hurwitz quaternions,
  Fujisaki finite-dim, abstract Hecke commutativity.

See `thesis_final/scratch/_global/flt_math_overlap_final.md` for the full
math-vs-math comparison and architectural reasoning.
-/
