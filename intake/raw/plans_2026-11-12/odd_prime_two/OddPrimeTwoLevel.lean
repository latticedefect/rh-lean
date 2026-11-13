-- rh-lean's own. Joins `oddFormM_ge_of_certificate` (OddPrimeTwo.lean, this folder) to the kernel-checked certificate
-- `RH.OddPrimeTwo.Check.oddCert_nonneg` (check/OddCover.lean). Compiled by test_level.sh.
import OddPrimeTwo
import OddCover

namespace RH.OddPrimeTwo

/-- On every odd window `g` at level `11/5`, the Weil form without its pole term is at least `(7/1000)·∫ g²`: the only
prime power in the window is `2`, and its term together with the archimedean kernel keeps the odd sector positive with
margin `7/1000`. On the proof path: the odd sector of the Connes–van Suijlekom door's form at the level just past the
archimedean form's first odd crossing (`x = 2.126`), so that the prime `2` alone, not the archimedean part, carries
the odd sector there. The pole term is not part of `oddFormM`. -/
theorem oddFormM_ge_eleven_fifths {g : ℝ → ℝ} (hg : IsOddWindow (11 / 5) g) :
    (7 / 1000 : ℝ) * ∫ w, g w ^ 2 ≤ oddFormM (11 / 5) g := by
  have h := oddFormM_ge_of_certificate (fun j => (Check.certS j : ℝ)) (fun j => (Check.certD j : ℝ))
    (fun j => (Check.certE j : ℝ)) (Check.lam : ℝ) Check.certS_far Check.oddCert_nonneg hg
  have hlam : ((Check.lam : ℚ) : ℝ) = 7 / 1000 := by norm_num [Check.lam]
  rwa [hlam] at h

end RH.OddPrimeTwo

#print axioms RH.OddPrimeTwo.oddFormM_ge_eleven_fifths
