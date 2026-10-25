import ClassicalRH.Confluence.WedgeIdentity

/-!
# `WickMagicGap` — the Wick/magic angular gap is exactly `1/φ`

`thesis_final/04_substrate/chapter.md`, §4.6.8 area (lines 2548-2599, "The Wick
rotation angle — and why it is NOT the magic angle"): two angles arise from the
same E8/Miller-plane geometry —

* the MAGIC angle (`tan² = q = 2`, `ℚ(√2)`) — identified in the source chapter
  with the Kerr horizon velocity `v = 1/√q`, the Ramanujan circle `|u|=1/√q`,
  the critical line `Re(s) = 1/2` (tagged `[identification]` there, a physical
  reading, not a proven equivalence of mathematical objects — NOT formalized
  here, and not claimed to be);
* the WICK angle (`tan = φ`, `ℚ(√5)`) — the golden fold's own inter-shell angle.

The chapter computes their gap numerically (`10⁻¹⁶` on the actual E8 shell norms,
tagged `[computation]`) and states it equals `1/φ`, the orbit-a eigenvalue. This
file proves that gap EXACTLY, as pure algebra: `φ² - q = 1/φ` at `q = 2` is an
immediate consequence of `φ² = φ+1` (`Real.goldenRatio_sq`) and `φ⁻¹ = φ-1`
(`WedgeIdentity.hφinv`, proved earlier this session) — no numerical
approximation needed for the arithmetic itself.
-/

namespace ClassicalRH.WickMagicGap

local notation "φ" => Real.goldenRatio

/-- **The Wick/magic angular gap is exactly `1/φ`.** `tan²(θ_Wick) - tan²(θ_magic)
= φ² - q` at the isogeny degree `q = 2`, and this equals `φ⁻¹` exactly — the
orbit-a eigenvalue, not an approximation. Pure algebra from the golden minimal
polynomial: `φ² - 2 = (φ+1) - 2 = φ-1 = φ⁻¹`. -/
theorem wick_magic_gap_eq_inv_phi : φ ^ 2 - (2 : ℝ) = φ⁻¹ := by
  rw [ClassicalRH.Confluence.WedgeIdentity.hφinv]
  linear_combination Real.goldenRatio_sq

/-- **Restated at the named quantities**: `tan²(θ_Wick) = φ²` and `tan²(θ_magic)
= q`, so their difference is `φ² - q`; specialized to `q = 2` (the isogeny
degree), the gap is `φ⁻¹`. Same content as `wick_magic_gap_eq_inv_phi`, phrased
with explicit `tan_sq_wick`/`tan_sq_magic`/`q` names matching the chapter's own
table (line 2573-2577). -/
theorem wick_magic_gap (tan_sq_wick tan_sq_magic q : ℝ)
    (hwick : tan_sq_wick = φ ^ 2) (hmagic : tan_sq_magic = q) (hq : q = 2) :
    tan_sq_wick - tan_sq_magic = φ⁻¹ := by
  rw [hwick, hmagic, hq]
  exact wick_magic_gap_eq_inv_phi

end ClassicalRH.WickMagicGap
