-- GENERATED definitions from intake/raw/plans_2026-11-02/berrykeating/BKPlancherel.lean@ae5c0c8c (whole file except the chunks of the pasted duplicates (config spans); commit ae5c0c8c, the throat spectral side by Mellin-Plancherel) :: RH.Plans.BerryKeating.Plancherel.psi, RH.Plans.BerryKeating.Plancherel.specM
-- (intake copy intake/raw/plans_2026-11-02/berrykeating/BKPlancherel.lean; laid out at the pin as module Plans.Nov02.BKPlancherel = config preamble + lines 1-37, 56-56, 64-496 of the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit30 (Stage 2 spans; namespaces `RH.Plans.BerryKeating` -> `RH.BerryKeating`, `RH.Plans.LaxMilgram` -> `RH.LaxMilgram`, `RH.Plans.LPMargin` -> `RH.LPMargin`).
-- Do not edit; frozen at Gate A.
import Definitions.Def_RH_Thesis_Throat_Dilate
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Fourier.Notation
import Mathlib.Analysis.MellinTransform
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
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

namespace RH.BerryKeating.Plancherel

section
open RH.BerryKeating
open Real MeasureTheory RH.Thesis.Throat
open scoped FourierTransform

/-- The log-variable ground state `ψ(u) = e^{−u/2} ξ(e^{−u})` (complex valued). -/
noncomputable def psi (u : ℝ) : ℂ := ((Real.exp (-(1 / 2) * u) * xi (Real.exp (-u)) : ℝ) : ℂ)

end

end RH.BerryKeating.Plancherel

namespace RH.BerryKeating.Plancherel

section
open RH.BerryKeating
open Real MeasureTheory RH.Thesis.Throat
open scoped FourierTransform

/-- The Mellin spectrum of the ground state on the critical line: `𝓜ξ(½ + it)`. -/
noncomputable def specM (t : ℝ) : ℂ := mellin (fun u => ((xi u : ℝ) : ℂ)) (1 / 2 + (t : ℂ) * Complex.I)

end

end RH.BerryKeating.Plancherel
