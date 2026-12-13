-- GENERATED statement from intake/raw/plans_2026-12-13/rh_tie_out/TieOut.lean@ (whole file; commit , the tie-outs: every statement equivalent to RH or GRH, every door input and open statement that follows, each from RH or GRH) :: RH.TieOut.Door.WiringAuto.door_96.in6
-- (intake copy intake/raw/plans_2026-12-13/rh_tie_out/TieOut.lean; laid out at the pin as module Plans.Dec13.TieOut = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit65 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_TieOut_Door_WiringAuto_door_96_in6
import Definitions.Def_RH_Thesis_Transfer
import Definitions.Def_RH_Triangle_Horn
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.NumberTheory.LSeries.RiemannZeta

section

/-- `RiemannHypothesis` gives the hypothesis `a` of the door `RH.WiringAuto.door_96`, for the binders before it. On the proof path it ties the door's input to the root's statement. -/
@[blueprint "thm:rh-tieout-door-wiringauto-door-96-in6"]
theorem RH.TieOut.Door.WiringAuto.door_96.in6 (h : RiemannHypothesis) :
    ∀ {adm : (ℝ → ℝ) → Prop} {Dn : ℕ → RH.Horn.TraceData} {Dc : RH.Horn.TraceData},
      RH.Horn.HornLimit adm Dn Dc →
        RH.Horn.PositivityDescends adm Dn Dc →
          (∀ (x : ℝ), 1 < x → x ≤ 2 → RH.Thesis.Transfer.PFLevel x) →
            ∀ (x : ℝ),
              2 ≤ x → RH.Thesis.Transfer.PFLevel x → ∀ (y : ℝ), x ≤ y → y ≤ x + 1 → RH.Thesis.Transfer.PFLevel y := by p2m_exact_reverting @P2MW.S_RH_TieOut_Door_WiringAuto_door_96_in6.solution

end
