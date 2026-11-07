-- GENERATED statement from intake/raw/plans_2026-11-03/fill/FillM8.lean@b1c6344f (lines 1-21, 967-2762; commit b1c6344f, FillM8 Parts 1-6 (Part 0, lines 22-966, is a verbatim copy of es_tower/EsTower.lean, imported instead)) :: RH.Plans.FillM8.BrandtCert.cascadeLevel_photon_sq
-- (intake copy intake/raw/plans_2026-11-03/fill/FillM8.lean; laid out at the pin as module Plans.Nov03.FillM8 = config preamble + lines 1-21, 967-2762 of the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit37 (Stage 2 spans; namespaces `RH.Plans.FillM8` -> `RH.FillM8`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_FillM8_BrandtCert_cascadeLevel_photon_sq
import Definitions.Def_RH_Tower_FillM8
import Definitions.Def_RH_CascadeBridge
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.BilinearMap

namespace RH.FillM8.BrandtCert

section
open scoped RealInnerProductSpace
open RH.WeilCS RH.CascadeBridge RH.EsTower
variable {n : ℕ} (c : BrandtCert n) {q : ℕ}

/-- The photon of the cascade level built from a good certificate has squared norm ((q − 1)/2)². Proof path: rh_of_cascadeBridge (a CascadeBridge, a directed system of levels with compatible transition maps, implies RH) — the photon self-pairing at level q is ((q-1)/2)^2. -/
@[blueprint "thm:rh-fillm8-brandtcert-cascadelevel-photon-sq"]
theorem cascadeLevel_photon_sq (hq : q.Prime) (hq2 : q ≠ 2) (hg : c.Good q) :
    (c.cascadeLevel hq hq2 hg).B (c.cascadeLevel hq hq2 hg).H (c.cascadeLevel hq hq2 hg).H
      = ((q : ℝ) - 1) ^ 2 / 4 := by p2m_exact_reverting @P2MW.S_RH_FillM8_BrandtCert_cascadeLevel_photon_sq.solution

end

end RH.FillM8.BrandtCert
