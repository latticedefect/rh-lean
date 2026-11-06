-- VENDORED from intake/raw/plans_2026-11-05/dimension_collapse/DimensionCollapse.lean@d6deb9be (whole file; commit d6deb9be, the lattice ladder as one chain: rh_iff_e8Lines, rh_iff_d4Lines, d2Lines_iff): the module laid out at Gate A as Plans.Nov05.DimensionCollapse, minus the
-- declarations frozen in ['Def_RH_Tower_DimensionCollapse'], namespaces {'RH.Plans.FillM8': 'RH.FillM8'} applied, node theorems renamed `_vendored`.
-- Generator: scripts/pipeline/vendor.py unit37. Do not edit; regenerate.
import Theorems.Thm_RH_DLadder_e8_lines_of_rh
import Theorems.Thm_RH_DLadder_rh_strip_of_e8_lines
import Theorems.Thm_RH_DLadder_Four_d4_lines_of_rh
import Theorems.Thm_RH_DLadder_Four_rh_strip_of_d4_lines
import Theorems.Thm_RH_DLadder_Low_d2_lines_of_rh
import Theorems.Thm_RH_DLadder_Low_grh_strip_of_d2_lines
import Theorems.Thm_RH_riemann_hypothesis_of_zeta_ne_zero
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Definitions.Def_RH_Tower_DimensionCollapse

/-!
# The dimensional collapse, wired (2026-11-05)

Tom: "you're not wiring in the dimension collapse". The sealed lattice ladder: the regularised Mellin spectra of the
`E₈`, `ℤ⁴`, `ℤ²` absorption states carry ζ's zeros at `2ρ` and `2ρ + (D − 2)`, on the lines `Re s ∈ {1, D − 1}` exactly
under RH (`e8_lines_of_rh` / `rh_strip_of_e8_lines`, `d4_lines_of_rh` / `rh_strip_of_d4_lines`, `d2_lines_of_rh` /
`grh_strip_of_d2_lines`). Here they are one chain: RH ⟺ E₈ lines ⟺ D₄ lines, and the D = 2 merge (both copies on
`Re s = 1`) ⟺ RH ∧ GRH(χ₋₄), so the collapse to D = 2 implies every rung above it. Intake (not built). Pure trio.
-/

namespace RH.DimensionCollapse

open RH.DLadder










/-- From the strip statement to Mathlib's `RiemannHypothesis`. -/
theorem rh_of_strip_vendored (h : ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → ρ.re = 1 / 2) :
    _root_.RiemannHypothesis := by
  refine RH.riemann_hypothesis_of_zeta_ne_zero fun s hs_vendored hζ => ?_
  have hs1 : s.re < 1 := by
    by_contra h'; exact riemannZeta_ne_zero_of_one_le_re (not_lt.mp h') hζ
  have := h s hζ (by linarith) hs1
  linarith

/-- **D = 8**: RH ⟺ the `E₈` lines. -/
theorem rh_iff_e8Lines_vendored : _root_.RiemannHypothesis ↔ E8Lines :=
  ⟨fun hRH _ h0 h1 h2 hz => e8_lines_of_rh hRH h0 h1 h2 hz,
   fun h => rh_of_strip_vendored fun _ hρ h0 h1 => rh_strip_of_e8_lines h hρ h0 h1⟩

/-- **D = 4**: RH ⟺ the `ℤ⁴` lines. -/
theorem rh_iff_d4Lines_vendored : _root_.RiemannHypothesis ↔ D4Lines :=
  ⟨fun hRH _ h0 h1 h2 h3 hz => RH.DLadder.Four.d4_lines_of_rh hRH h0 h1 h2 h3 hz,
   fun h => rh_of_strip_vendored fun _ hρ h0 h1 => RH.DLadder.Four.rh_strip_of_d4_lines h hρ h0 h1⟩

/-- **The rungs D = 8 and D = 4 are the same statement.** -/
theorem e8Lines_iff_d4Lines_vendored : E8Lines ↔ D4Lines := rh_iff_e8Lines_vendored.symm.trans rh_iff_d4Lines_vendored




/-- **The collapse, D = 2**: the merged lines ⟺ RH ∧ GRH(χ₋₄). -/
theorem d2Lines_iff_vendored : D2Lines ↔ _root_.RiemannHypothesis ∧ GRHchi4 := by
  constructor
  · intro h
    obtain ⟨hZ, hL⟩ := RH.DLadder.Low.grh_strip_of_d2_lines h
    exact ⟨rh_of_strip_vendored fun ρ hρ h0 h1 => hZ ρ h0 h1 hρ, hL⟩
  · rintro ⟨hRH, hL⟩ _ h0 h1 hz
    exact RH.DLadder.Low.d2_lines_of_rh hRH hL h0 h1 hz

/-- **The collapse implies every rung above it**: the D = 2 merge gives the D = 4 and D = 8 lines. -/
theorem d2Lines_imp_higher_vendored (h : D2Lines) : D4Lines ∧ E8Lines :=
  ⟨rh_iff_d4Lines_vendored.mp (d2Lines_iff_vendored.mp h).1, rh_iff_e8Lines_vendored.mp (d2Lines_iff_vendored.mp h).1⟩


end RH.DimensionCollapse
