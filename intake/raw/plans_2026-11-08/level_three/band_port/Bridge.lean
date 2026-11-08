import RiemannHypothesis.FiniteCertificate
import Definitions.Def_RH_Thesis_Transfer

/-!
# Bridge: the thesis band reduction gives the DAG's `PFLevel 3`

Tom: "you could have just copied what you neeeded over and ran it and fixed it where it broke".

The band port (`band_port/RiemannHypothesis/`, the 13 thesis modules sliced to the declarations the band theorems use, compiled at
the pin) states its conclusion over the thesis's `RiemannHypothesis.IsWindow` and `RiemannHypothesis.weilForm`, which are token for
token the DAG's `RH.Thesis.IsWindow` and `RH.Thesis.weilForm`. With the five hypotheses of `stability_band_of_finite` at `x = 7/2`
(discharged in arb by `compute/receipts/2026-11-08_thesis_band_rerun`, not by the kernel), the DAG's `PFLevel 3` follows
(`pfLevel_three_of_band`): photon-free positivity at level 3, which is `widen_core` at `n = 2` (sealed `widen_core_iff`).

Intake (not built). Compile after the port (`sh band_port/build.sh` from the repository root):
`lake env sh -c 'LEAN_PATH=$LEAN_PATH:.lake/band_port_scratch lean -R intake/raw/plans_2026-11-08/level_three/band_port intake/raw/plans_2026-11-08/level_three/band_port/Bridge.lean'`.
-/

namespace RH.LevelThree.Band

open RiemannHypothesis.FiniteCertificate RiemannHypothesis.WindowL2

/-- **`PFLevel 3` from the band certificate**: the five hypotheses of the thesis's `stability_band_of_finite` at `x = 7/2` give the
DAG's photon-free positivity at level 3. -/
theorem pfLevel_three_of_band {T : ℝ} (hT : 0 < T) (J : ℕ) {lam : ℝ} (hlam : 0 ≤ lam)
    (hJ : (T * halfWidth (7 / 2)) ^ 2 ≤ ((2 * J + 1) * (2 * J + 2) : ℝ) / 2)
    (hJh : (halfWidth (7 / 2) / 2) ^ 2 ≤ ((2 * J + 1) * (2 * J + 2) : ℝ) / 2)
    (hK : ∀ p ∈ polySpace (halfWidth (7 / 2)) J, lam * ‖p‖ ^ 2 ≤ quadForm (7 / 2) T (halfWidth (7 / 2)) p)
    (hδ : tailLoss (halfWidth (7 / 2)) (7 / 2) T J ≤ RiemannHypothesis.StabilityBand.farFloor (7 / 2) T)
    (hS : crossConst (halfWidth (7 / 2)) (7 / 2) T J ^ 2
      ≤ lam * (RiemannHypothesis.StabilityBand.farFloor (7 / 2) T - tailLoss (halfWidth (7 / 2)) (7 / 2) T J)) :
    RH.Thesis.Transfer.PFLevel 3 := by
  intro g hg _
  have hg' : RiemannHypothesis.IsWindow 3 g := ⟨hg.smooth, hg.even, hg.support⟩
  exact stability_band_of_finite (x := 7 / 2) (by norm_num) hT J hlam hJ hJh hK hδ hS 3 (by norm_num) (by norm_num) g hg'

end RH.LevelThree.Band
