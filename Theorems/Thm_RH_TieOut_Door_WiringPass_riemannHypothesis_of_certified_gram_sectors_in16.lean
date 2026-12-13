-- GENERATED statement from intake/raw/plans_2026-12-13/rh_tie_out/TieOut.lean@ (whole file; commit , the tie-outs: every statement equivalent to RH or GRH, every door input and open statement that follows, each from RH or GRH) :: RH.TieOut.Door.WiringPass.riemannHypothesis_of_certified_gram_sectors.in16
-- (intake copy intake/raw/plans_2026-12-13/rh_tie_out/TieOut.lean; laid out at the pin as module Plans.Dec13.TieOut = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit65 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_TieOut_Door_WiringPass_riemannHypothesis_of_certified_gram_sectors_in16
import Definitions.Def_RH_Tower_FillM8
import Definitions.Def_RH_WeilParity_WeilCriterion
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.NumberTheory.LSeries.RiemannZeta

section

/-- `RiemannHypothesis` gives the hypothesis `hW` of the door `RH.WiringPass.riemannHypothesis_of_certified_gram_sectors`, for the binders before it. On the proof path it ties the door's input to the root's statement. -/
@[blueprint "thm:rh-tieout-door-wiringpass-riemannhypothesis-of-certified-gram-sectors-in16"]
theorem RH.TieOut.Door.WiringPass.riemannHypothesis_of_certified_gram_sectors.in16 (h : RiemannHypothesis) :
    ∀ {n : ℕ} {c : RH.FillM8.BrandtCert n} {q : ℕ},
      Nat.Prime q →
        q ≠ 2 →
          c.Good q →
            ∀ (r : RH.FillM8.RamCert n),
              r.Good c →
                ∀ {n' : ℕ} {c' : RH.FillM8.BrandtCert n'} {q' : ℕ},
                  Nat.Prime q' →
                    q' ≠ 2 → c'.Good q' → ∀ (r' : RH.FillM8.RamCert n'), r'.Good c' → RH.WeilParity.WeilCriterion := by p2m_exact_reverting @P2MW.S_RH_TieOut_Door_WiringPass_riemannHypothesis_of_certified_gram_sectors_in16.solution

end
