-- GENERATED statement from intake/raw/plans_2026-11-05/hammer/DeBruijnWired.lean@a3f53b2a (whole file; commit a3f53b2a, the de Bruijn-Newman flow side: FillM13 and FillDeBruijn wired together) :: RH.Plans.Hammer.DeBruijnWired.RH.Plans.FillDeBruijn.realRooted_of_zero_free
-- (intake copy intake/raw/plans_2026-11-05/hammer/DeBruijnWired.lean; laid out at the pin as module Plans.Nov05.DeBruijnWired = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit38 (Stage 2 spans; namespaces `RH.Plans.Hammer` -> `RH.Hammer`, `RH.Plans.DoorDeBruijn` -> `RH.DoorDeBruijn`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Hammer_DeBruijnWired_RH_Plans_FillDeBruijn_realRooted_of_zero_free
import Definitions.Def_RH_Thesis_Polya
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Defs.Filter

namespace RH.Hammer.DeBruijnWired.RH.Plans.FillDeBruijn

section
open Complex MeasureTheory Set Pointwise
open Polynomial Complex
open MeasureTheory Set Filter Topology

/-- A zero-free half-plane $\mathrm{Re}\,s>\theta$ ($\theta\ge\tfrac12$) makes the de Bruijn flow $H_t$ real-rooted for all $t\ge(\theta-\tfrac12)^2/2$. Proof path: rh_of_realRooted_near_zero (real-rootedness of H t at times t ≥ 0 arbitrarily close to 0 implies RH) — a zero-free region Re s > θ gives RealRooted t for t ≥ (θ-½)²/2. -/
@[blueprint "thm:rh-hammer-debruijnwired-rh-plans-filldebruijn-realrooted-of-zero-free"]
theorem realRooted_of_zero_free {θ : ℝ} (hθ : 1 / 2 ≤ θ)
    (hzf : ∀ s : ℂ, θ < s.re → riemannZeta s ≠ 0) :
    ∀ t : ℝ, (θ - 1 / 2) ^ 2 / 2 ≤ t → RH.Thesis.Polya.RealRooted t := by p2m_exact_reverting @P2MW.S_RH_Hammer_DeBruijnWired_RH_Plans_FillDeBruijn_realRooted_of_zero_free.solution

end

end RH.Hammer.DeBruijnWired.RH.Plans.FillDeBruijn
