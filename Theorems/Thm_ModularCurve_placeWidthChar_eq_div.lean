-- GENERATED statement from intake/raw/plans_2026-11-19/flt_ramanujan/FLTDefs/Def_ModularCurve_PlaceWidthChar.lean@87d2d1783 (whole file; commit 87d2d1783, plans 2026-11-19/flt ramanujan: Def_ModularCurve_PlaceWidthChar) :: ModularCurve.placeWidthChar_eq_div
-- (intake copy intake/raw/plans_2026-11-19/flt_ramanujan/FLTDefs/Def_ModularCurve_PlaceWidthChar.lean; laid out at the pin as module Plans.Nov19.FLTDefs.Def_ModularCurve_PlaceWidthChar = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_ModularCurve_placeWidthChar_eq_div
import Definitions.Def_U64_Def_ModularCurve_PlaceWidthChar
import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Field.Subfield.Defs
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.Nat
import Mathlib.Algebra.Order.Group.Int
import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Algebra.Ring.Subring.Defs
import Mathlib.Data.Int.ConditionallyCompleteOrder
import Mathlib.Data.Int.Order.Basic
import Mathlib.Data.SetLike.Basic
import Mathlib.FieldTheory.IntermediateField.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Defs
import Mathlib.Order.ConditionallyCompletePartialOrder.Defs
import Mathlib.Order.Lattice
import Mathlib.RingTheory.HahnSeries.Multiplication
import Mathlib.RingTheory.HahnSeries.PowerSeries
import Mathlib.RingTheory.HahnSeries.Summable
import Mathlib.RingTheory.LaurentSeries
import Mathlib.RingTheory.MvPowerSeries.Basic
import Vendor.FLT.Definitions.Def_AlgebraicCurve_DivisorClassGroup
import Vendor.FLT.Definitions.Def_AlgebraicCurve_PlaceEvaluation
import Vendor.FLT.Definitions.Def_ModularCurve_CharLSpecialFibreLevelNDictionary
import Vendor.FLT.Definitions.Def_ModularCurve_JqCoeff
import Vendor.FLT.Definitions.Def_ModularCurve_PlaceWidth
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false

namespace ModularCurve

noncomputable section
open AlgebraicCurve

@[blueprint "thm:modularcurve-placewidthchar-eq-div"]
theorem placeWidthChar_eq_div {K : Type*} [Field K] [DecidableEq K] (q N : ℕ) [NeZero N]
    (w : Place K (modularFunctionFieldC K N)) :
    placeWidthChar q N w = jWidthChar q (w.evalAt (jGeomGen K N)) / placeRamificationJ N w := by p2m_exact_reverting @P2MW.S_ModularCurve_placeWidthChar_eq_div.solution

end

end ModularCurve
