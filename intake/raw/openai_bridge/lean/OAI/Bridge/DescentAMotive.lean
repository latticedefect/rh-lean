import OAI.Bridge.DescentA.Detector.FinalAssemblyUnconditional

/-!
# The descent, step A: OpenAI's chain at θ = 36002/48000 (2026-10-23)

`Bridge/DescentA/` is OpenAI's chain at the boundary `θ_A = 36002/48000 = 18001/24000` (`scripts/gen_half.py`, config
`descA_patches`). The Δ range of OpenAI's row counts, `Δ = β − θ_A ≤ 6001/48000`, is OpenAI's own
`β ≤ 41999/48000`. OpenAI's Euler-region exponents are recomputed at `θ_A`; they stay above 1 since `θ_A > 2/3`. With
them, OpenAI's own strict Euler clause (`actual_source_analytic_descA`: `‖H − 1‖ ≤ ½` on `Re s > θ_A`) compiles, so
step A runs through OpenAI's own contract, with no motive input.

* **`beta_le_descA`**: `β ≤ 36002/48000`, OpenAI's final steps at `θ_A`. The descent's second step uses it for its
  Δ range.
-/

namespace OAI

namespace Bridge.DescentAMotive
open SevenEighths

/-- **The descent, step A: `β ≤ 36002/48000`**, through OpenAI's own contract at `θ_A`. -/
theorem beta_le_descA : HeckeZeroSupremum.beta ≤ 18001 / 24000 :=
  HeckeCommonProbe.beta_le_seven_eighths_descA
    (ProbeFinalAssembly.common_probe_of_chosen_moments_descA
      (ProbeFinalAssemblyCertifiedBands.chosen_moments_of_certified_descA
        ProbeFinalAssemblyUnconditional.detector_certified_bands_descA))

end Bridge.DescentAMotive

end OAI

#print axioms OAI.Bridge.DescentAMotive.beta_le_descA
