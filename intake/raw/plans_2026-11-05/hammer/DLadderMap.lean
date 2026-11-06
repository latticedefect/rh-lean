import Mathlib.Analysis.Complex.Basic

-- Intake (not built), 2026-11-05: scratch file work_hammer/DLadderMap.lean of the hammer session (Tom: "hammer in lean",
-- "there is some pretty big stuff there...", "Yes, intake them"), laid under namespace RH.Plans.Hammer.DLadderMap; `#print axioms` lines dropped.

namespace RH.Plans.Hammer.DLadderMap

/-! # The D-ladder relabeling

At rung `D` a zero `ρ` of `ζ` appears in the lattice spectrum at `2ρ` and `2ρ + (D − 2)`, around the center `D/2`.
The two copies are mirror images in the center for every `D`, `β` arbitrary; they are *centered* exactly when `β = ½`, and
at `D = 2` they coincide. The map is fixed bookkeeping: it carries every zero, on the line or off, to every rung. -/

/-- The two copies of `ρ` at rung `D`. -/
def copy1 (ρ : ℂ) : ℂ := 2 * ρ
def copy2 (D : ℝ) (ρ : ℂ) : ℂ := 2 * ρ + (D - 2)

/-- **The rung's mirror `s ↦ D − s` sends the first copy of `ρ` to the second copy of `1 − ρ`** (the functional equation,
at every rung, for every zero). -/
theorem mirror_copy (D : ℝ) (ρ : ℂ) : (D : ℂ) - copy1 ρ = copy2 D (1 - ρ) := by
  unfold copy1 copy2; push_cast; ring

/-- **The copies are centered on `D/2` exactly when `β = ½`.** -/
theorem copies_centered_iff (D : ℝ) (ρ : ℂ) :
    ((copy1 ρ).re + (copy2 D ρ).re) / 2 = D / 2 ↔ ρ.re = 1 / 2 := by
  unfold copy1 copy2; simp; constructor <;> intro h <;> linarith

/-- **At `D = 2` the copies merge**, for every zero, on the line or off. -/
theorem copies_merge_at_two (ρ : ℂ) : copy2 2 ρ = copy1 ρ := by
  unfold copy1 copy2; push_cast; ring

/-- **The descent does not move zeros**: the distance of the first copy from the center, `2β − D/2`, changes with `D`
by exactly `−D/2` for every `β`; the offset of the zero from its own line, `2β − 1`, is the same at every rung. -/
theorem offset_rung_invariant (D : ℝ) (ρ : ℂ) :
    (copy1 ρ).re - D / 2 = (2 * ρ.re - 1) + (1 - D / 2) := by
  unfold copy1; simp

end RH.Plans.Hammer.DLadderMap
