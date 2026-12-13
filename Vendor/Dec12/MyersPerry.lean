-- VENDORED from intake/raw/plans_2026-12-12/glued_genus/MyersPerry.lean@0d502360d (whole file; commit 0d502360d, plans 2026-12-12/glued genus: MyersPerry): the module laid out at Gate A as Plans.Dec12.MyersPerry, minus the
-- declarations frozen in ['Def_U64_MyersPerry'], namespaces {} applied, node theorems renamed `_vendored`.
-- Generator: scripts/pipeline/vendor.py unit64. Do not edit; regenerate.
import Vendor.Dec12.Ladder
import Vendor.Dec12.Congruence691
import Vendor.Nov17.KerrOrbits
import Vendor.Nov22.HeckeTouch
import Vendor.Dec12.GenusHalfStep
import Vendor.Nov22.ErgoTemp
import Definitions.Def_U64_Congruence691
import Definitions.Def_U64_GenusHalfStep
import Definitions.Def_U64_KerrOrbits
import Definitions.Def_U64_Ladder
import Definitions.Def_U64_MyersPerry

/-!
# The photon's centre and the rotation planes of a Myers–Perry hole

A rotating (Myers–Perry, 1986) black hole in `D` spacetime dimensions spins in `⌊(D − 1)/2⌋` independent planes; for
`D = 2n` that is `n − 1`, and its rotation group is `SO(2n − 1)` (cited, not proved here). `rotationPlanes D` is the count.

The genus photon of rank `2n` has parameter `[2n−1] ⊕ [1]` (`Ladder.lean`). `[2n−1]` is the `(2n−1)`-dimensional
irreducible representation of `SL₂`, the principal `SL₂` of `SO(2n − 1)` (standard; cited). Its top exponent is
`(2n − 2)/2 = n − 1`. Proved here against `Ladder.lean`'s own definitions:
- `ladder_top`, `photon_top_eq_rotationPlanes`: the top term of `ladder (2n−1)` is `p^{rotationPlanes (2n)}`;
- `photon_centre_rotationPlanes`, `photonEigen_rotationPlanes`: the centre `n − 1` of `photon_centre` and the `[1]`-term of
  `photonEigen` are `p^{rotationPlanes (2n)}`;
- instances (`rotationPlanes_instances`, `e8Neighbours_rotationPlanes`, `d16Neighbours_rotationPlanes`,
  `photonEigen_twelve_rotationPlanes`): rank 8, 16, 24 have `3, 7, 11` planes, the exponents of the `[1]`-terms
  `p³, p⁷, p¹¹` of their photon eigenvalues.

The extremal side is in the record and imported, not restated: `YangMills.KerrOrbits.extremal_meet` (at extremal spin the
horizon and the photon orbit meet; applied in `extremal_meet_and_photon_centre`), `RH.ErgoTemp.surface_gravity_extremal` (when the horizons meet, `κ₊ = 0`; applied in `extremal_cold_and_photon_centre`) and
`RH.HeckeTouch.touch_only_photon` (under Ramanujan, only a vector with nonzero weighted sum, the photon, reaches the touch;
applied to the glued genus in `touch_only_photon_genus`).
-/

namespace RH.GluedGenus

open Finset




/-- In even dimension `D = 2n`, `n ≥ 1`, there are `n − 1` rotation planes. -/
theorem rotationPlanes_two_mul_vendored (n : ℕ) (hn : 1 ≤ n) : rotationPlanes (2 * n) = n - 1 := by
  unfold rotationPlanes
  omega

/-- **The top of a ladder.** `[d + 1]`'s trace is its lower `d` steps plus the top step `s^d` (`p^{d/2}`). On the proof
path it names the top exponent of a ladder. -/
theorem ladder_top_vendored (d : ℕ) (s : ℝ) :
    ladder (d + 1) s = ∑ j ∈ range d, s ^ ((2 * j : ℤ) - d) + s ^ (d : ℤ) := by
  rw [ladder, sum_range_succ]
  push_cast
  congr 1
  · refine sum_congr rfl fun j _ => ?_
    congr 1
    ring
  · congr 1
    ring

/-- **The photon ladder's top step is the rotation-plane count.** For `n ≥ 1`, the top term of `[2n−1]` is
`p^{rotationPlanes (2n)} = p^{n−1}` (with `p = s²`). On the proof path it identifies the top exponent of the photon's
principal ladder with the number of rotation planes in `D = 2n`. -/
theorem photon_top_eq_rotationPlanes_vendored (n : ℕ) (hn : 1 ≤ n) (s : ℝ) :
    ladder (2 * n - 1) s =
      ∑ j ∈ range (2 * n - 2), s ^ ((2 * j : ℤ) - (2 * n - 2 : ℕ)) + (s ^ 2) ^ rotationPlanes (2 * n) := by
  have hd : 2 * n - 1 = (2 * n - 2) + 1 := by omega
  rw [hd, ladder_top_vendored, rotationPlanes_two_mul_vendored n hn, ← pow_mul, ← zpow_natCast]
  congr 2
  omega

/-- **The photon's centre is the rotation-plane count.** `photon_centre` with its centre `n − 1` written as
`rotationPlanes (2n)`: `p^{rotationPlanes (2n)} · (tr[2n−1] + tr[1]) = 1 + p + ⋯ + p^{2n−2} + p^{rotationPlanes (2n)}`. -/
theorem photon_centre_rotationPlanes_vendored (n : ℕ) (hn : 1 ≤ n) {s : ℝ} (hs : s ≠ 0) :
    (s ^ 2) ^ rotationPlanes (2 * n) * (ladder (2 * n - 1) s + ladder 1 s) =
      ∑ j ∈ range (2 * n - 1), (s ^ 2) ^ j + (s ^ 2) ^ rotationPlanes (2 * n) := by
  rw [rotationPlanes_two_mul_vendored n hn]
  exact photon_centre_vendored n hn hs

/-- The photon eigenvalue of rank `2n` is `1 + p + ⋯ + p^{2n−2} + p^{rotationPlanes (2n)}`. -/
theorem photonEigen_rotationPlanes_vendored (n : ℕ) (hn : 1 ≤ n) (p : ℕ) :
    photonEigen n p = ∑ j ∈ range (2 * n - 1), p ^ j + p ^ rotationPlanes (2 * n) := by
  rw [rotationPlanes_two_mul_vendored n hn, photonEigen]

/-- **Instances.** `D = 8, 16, 24` have `3, 7, 11` rotation planes. -/
theorem rotationPlanes_instances_vendored :
    rotationPlanes 8 = 3 ∧ rotationPlanes 16 = 7 ∧ rotationPlanes 24 = 11 := by decide

/-- Rank 8: `e8Neighbours p = 1 + ⋯ + p⁶ + p^{rotationPlanes 8}` (`p³`). -/
theorem e8Neighbours_rotationPlanes_vendored (p : ℕ) :
    e8Neighbours p = ∑ j ∈ range 7, p ^ j + p ^ rotationPlanes 8 := rfl

/-- Rank 16: `d16Neighbours p = 1 + ⋯ + p¹⁴ + p^{rotationPlanes 16}` (`p⁷`). -/
theorem d16Neighbours_rotationPlanes_vendored (p : ℕ) :
    d16Neighbours p = ∑ j ∈ range 15, p ^ j + p ^ rotationPlanes 16 := rfl

/-- Rank 24 (the Leech genus): the photon eigenvalue is `1 + ⋯ + p²² + p^{rotationPlanes 24}` (`p¹¹`). -/
theorem photonEigen_twelve_rotationPlanes_vendored (p : ℕ) :
    photonEigen 12 p = ∑ j ∈ range 23, p ^ j + p ^ rotationPlanes 24 :=
  photonEigen_rotationPlanes_vendored 12 (by norm_num) p

/-- **The extremal touch beside the photon's centre.** For every mass `M`: at the extremal spin `a = M²` the Kerr horizon
and the photon orbit meet at `M` (`YangMills.KerrOrbits.extremal_meet`, applied); and for `n ≥ 1`, `p = s²`, `s ≠ 0`, the
genus photon `[2n−1] ⊕ [1]` centred at `rotationPlanes (2n)` has eigenvalue `1 + ⋯ + p^{2n−2} + p^{rotationPlanes (2n)}`
(`photon_centre_rotationPlanes`). The Lean states the two side by side; reading the photon as the extremal hole is an
interpretation, not a theorem. On the proof path it is the door that puts the record's extremal touch and the genus's
photon centre in one statement. -/
theorem extremal_meet_and_photon_centre_vendored (M : ℝ) (n : ℕ) (hn : 1 ≤ n) {s : ℝ} (hs : s ≠ 0) :
    (YangMills.KerrOrbits.kerrHorizon M (M ^ 2) M = 0 ∧ YangMills.KerrOrbits.PhotonOrbit M (M ^ 2) M) ∧
    (s ^ 2) ^ rotationPlanes (2 * n) * (ladder (2 * n - 1) s + ladder 1 s) =
      ∑ j ∈ range (2 * n - 1), (s ^ 2) ^ j + (s ^ 2) ^ rotationPlanes (2 * n) :=
  ⟨YangMills.KerrOrbits.extremal_meet_vendored M, photon_centre_rotationPlanes_vendored n hn hs⟩

/-- **Only the photon reaches the touch, on the glued genus.** For a glued genus with `q + 1` neighbours per class at `p`
and reciprocal gluing, if its half-step family satisfies Ramanujan and `q > 1`, then a gluing eigenvector at `p` whose
eigenvalue reaches the touch, `|λ| = 2√q cosh(touch(q + 1))`, has nonzero mass-weighted sum `∑ᵢ vᵢ / |Aut i|`: it is not
orthogonal to the photon. `RH.HeckeTouch.touch_only_photon`, applied to `toHalfStepFamily`. On the proof path it is the
record's touch theorem read on the genus whose photon centre is `rotationPlanes (2n)`. -/
theorem touch_only_photon_genus (G : GluedGenus) (p q : ℕ) (hward : ∀ i, ∑ j, G.nbr p i j = q + 1)
    (hbal : BalancedAt G p) (hq : 1 < q) (hram : (toHalfStepFamily G p q hward hbal).Ramanujan)
    (v : G.ι → ℝ) (lam : ℝ) (hv : ∀ i, ∑ j, (G.nbr p i j : ℝ) * v j = lam * v i) (hne : v ≠ 0)
    (htouch : |lam| = 2 * Real.sqrt q * Real.cosh (RH.TouchStep.touch ((q : ℝ) + 1))) :
    ∑ i, 1 / (G.aut i : ℝ) * v i ≠ 0 :=
  RH.HeckeTouch.touch_only_photon (toHalfStepFamily G p q hward hbal) hq hram v lam hv hne htouch

/-- **The extremal hole is cold, beside the photon's centre.** When the two Kerr horizons meet (`r₊ = r₋`), the surface
gravity `κ₊` is `0` (`RH.ErgoTemp.surface_gravity_extremal`, applied); and for `n ≥ 1`, `p = s²`, `s ≠ 0`, the genus photon
centred at `rotationPlanes (2n)` has eigenvalue `1 + ⋯ + p^{2n−2} + p^{rotationPlanes (2n)}`. The Lean states the two side
by side; reading the photon as the extremal hole is an interpretation, not a theorem. On the proof path it is the door
that puts the record's cold extremal hole and the genus's photon centre in one statement. -/
theorem extremal_cold_and_photon_centre {M a : ℝ} (h : RH.KerrComplexTime.rp M a = RH.KerrComplexTime.rm M a)
    (n : ℕ) (hn : 1 ≤ n) {s : ℝ} (hs : s ≠ 0) :
    RH.KerrComplexTime.kp M a = 0 ∧
    (s ^ 2) ^ rotationPlanes (2 * n) * (ladder (2 * n - 1) s + ladder 1 s) =
      ∑ j ∈ range (2 * n - 1), (s ^ 2) ^ j + (s ^ 2) ^ rotationPlanes (2 * n) :=
  ⟨RH.ErgoTemp.surface_gravity_extremal h, photon_centre_rotationPlanes_vendored n hn hs⟩

end RH.GluedGenus

#print axioms RH.GluedGenus.extremal_cold_and_photon_centre
#print axioms RH.GluedGenus.touch_only_photon_genus
#print axioms RH.GluedGenus.extremal_meet_and_photon_centre_vendored
#print axioms RH.GluedGenus.rotationPlanes_two_mul_vendored
#print axioms RH.GluedGenus.ladder_top_vendored
#print axioms RH.GluedGenus.photon_top_eq_rotationPlanes_vendored
#print axioms RH.GluedGenus.photon_centre_rotationPlanes_vendored
#print axioms RH.GluedGenus.photonEigen_rotationPlanes_vendored
#print axioms RH.GluedGenus.rotationPlanes_instances_vendored
#print axioms RH.GluedGenus.e8Neighbours_rotationPlanes_vendored
#print axioms RH.GluedGenus.d16Neighbours_rotationPlanes_vendored
#print axioms RH.GluedGenus.photonEigen_twelve_rotationPlanes_vendored
