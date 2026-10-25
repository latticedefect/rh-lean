import OAI.NumberTheory.DirichletL.Hecke.ZeroSupremum

/-!
# A zero bound at least `51/100` (the ½ chain's terminal energy certificate)

OpenAI's terminal energy certificate (`CenteredMomentEnergyCertifiedExistence.terminal_certificate`) asks
`51/100 ≤ β` and `2β − 1 ≤ κ` for `β = HeckeZeroSupremum.beta`. Its proof uses `β` only as an upper bound for the
real parts of the zeros: the prime sums are bounded on the detector rectangle `51/100 ≤ Re s ≤ 1`
(`HeckeDetectorZeros.zeroMaximum`), and `zeroMaximum ≤ β` needs `51/100 ≤ β`. Any `b ≥ β` with `b ≥ 51/100` does
the same job. `betaLine = max β (51/100)` is one, and these are the facts about `β` the energy chain uses, restated
for it. The copy `Bridge/HalfLinesEnergy/` is OpenAI's energy chain with `β → betaLine`; its terminal certificate
needs no lower bound on `β`.
-/

namespace OAI

noncomputable section
namespace SevenEighths.HalfLines
open HeckeFamily

/-- An upper bound for the real parts of the zeros that is at least `51/100`. -/
def betaLine : ℝ := max HeckeZeroSupremum.beta (51/100)

theorem le_betaLine : HeckeZeroSupremum.beta ≤ betaLine := le_max_left _ _

theorem floor_le_betaLine : (51/100:ℝ) ≤ betaLine := le_max_right _ _

theorem half_le_betaLine : (1/2:ℝ) ≤ betaLine :=
  HeckeZeroSupremum.half_le_beta.trans le_betaLine

theorem betaLine_le_one : betaLine ≤ 1 := max_le HeckeZeroSupremum.beta_le_one (by norm_num)

/-- `betaLine` exceeds `β` by at most `1/100` when `β ≥ ½`. -/
theorem betaLine_le_beta_add : betaLine ≤ HeckeZeroSupremum.beta + 1/100 :=
  max_le (by linarith) (by linarith [HeckeZeroSupremum.half_le_beta])

theorem zero_re_le_betaLine (χ : Character) {s : ℂ} (hs : 0 < s.re)
    (hpole : s ≠ 1 ∨ χ.residue ≠ 1) (hz : LFunction χ s = 0) : s.re ≤ betaLine :=
  (HeckeZeroSupremum.zero_re_le_beta χ hs hpole hz).trans le_betaLine

theorem LFunction_ne_zero_of_betaLine_lt (χ : Character) {s : ℂ}
    (hs : betaLine < s.re) (hpole : s ≠ 1 ∨ χ.residue ≠ 1) : LFunction χ s ≠ 0 :=
  HeckeZeroSupremum.LFunction_ne_zero_of_beta_lt χ (le_betaLine.trans_lt hs) hpole

end SevenEighths.HalfLines

end

end OAI
