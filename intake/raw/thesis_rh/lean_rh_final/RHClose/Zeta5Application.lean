import RHClose.Zeta5Photon
import RHClose.Zeta5QuarterEvaluation

/-!
# Weight-five connection between the photon series and archimedean kernel

This entry module imports the actual two applications of the single external
ζ(5)-irrationality input. The joining identity itself has no proof hole.
It matches one special value / one kernel coefficient, not the all-window
cofinal limits consumed by `ClippedGlobalClose`.
-/

namespace RHClose.Zeta5Application

open RHClose.Zeta5Input RHClose.Zeta5Photon RHClose.Zeta5Archimedean
open RHClose.Zeta5QuarterEvaluation

/-- A direct prime-side / archimedean weight-five equality, retaining the
removed level factors and the mod-four π contribution. -/
theorem photon_archimedean_weight_five_weld {N : ℕ} (hN : Nat.Prime N) :
    (eulerFive N : ℝ) *
      (-(shiftedMoment 5 (1/4))/16 + (5/48 : ℝ)*Real.pi^5) =
        -2790 * normalizedPhotonFive N := by
  rw [archQuarticCoefficient_eq, normalizedPhotonFive_eq hN]
  push_cast
  ring

/-- Both arithmetic consequences use the same external theorem boundary. -/
theorem photon_and_archimedean_irrational {N : ℕ} (hN : Nat.Prime N) :
    Irrational (normalizedPhotonFive N) ∧
    Irrational (-(shiftedMoment 5 (1/4))/16 + (5/48 : ℝ)*Real.pi^5) :=
  ⟨normalizedPhotonFive_irrational hN, shifted_archQuarticCoefficient_irrational⟩

/-- The selected vacuum level, with primality discharged in Lean. -/
theorem photon167_and_archimedean_irrational :
    Irrational (normalizedPhotonFive 167) ∧
    Irrational (-(shiftedMoment 5 (1/4))/16 + (5/48 : ℝ)*Real.pi^5) :=
  photon_and_archimedean_irrational (by norm_num)

end RHClose.Zeta5Application

#print axioms RHClose.Zeta5Application.photon_archimedean_weight_five_weld
#print axioms RHClose.Zeta5Application.photon_and_archimedean_irrational
#print axioms RHClose.Zeta5Application.photon167_and_archimedean_irrational
