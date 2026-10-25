import Mathlib.Analysis.Complex.Norm

/-!
# `CayleyLossless` — real spectrum ⟺ Cayley-unitary ⟺ on the lossless circle

## The claim (BEDROCK §0 / receipts 102, 117; the bridge `Conservation` ↔ the flip)

The bedrock spine has two halves already in Lean:
- **conservation ⟹ unitary**: `Framework.QuantumMechanics.BornRule.born_conservation` (`Uᴴ U = 1 ⟹ ∑‖U·‖²=1`);
- **self-adjoint ⟹ real spectrum**: `Framework.Bedrock.Conservation.selfAdjoint_has_real_spectrum`.

This file proves the **bridge** between them at the eigenvalue level — the Cayley transform. For a
self-adjoint generator `H` with real eigenvalue `h`, the one-step flip `U = (H − iI)(H + iI)⁻¹` has
eigenvalue `(h − i)/(h + i)`, and **that lies exactly on the unit circle** `‖(h−i)/(h+i)‖ = 1`. This is:
- the **discrete-time flip** of the framework (receipt 102: `U = (H−iI)(H+iI)⁻¹` unitary to 4e-16 on the
  Gram-self-adjoint `H = 3I − B₂(167)`);
- the **lossless-cavity / reflection** condition (receipt 117: `|R| = 1` ⟺ unitary ⟺ real resonances ⟺
  on the critical line). A real eigenvalue ⟹ Cayley image on `‖z‖=1` ⟹ a lossless standing wave;
- under the Cayley/Hilbert–Pólya dictionary, "Cayley spectrum on `‖z‖=1`" is the unit-circle image of
  "real spectrum on the line" — the operator form of `Re(s) = 1/2`.

## What is proved (theorem-grade)

`cayley_on_circle` — for real `h`, `‖(h − i)/(h + i)‖ = 1`: the Cayley image of a real number is on the
unit circle. The eigenvalue-level "self-adjoint ⟹ unitary": a real energy maps to a pure phase (a lossless
standing wave). Proof: `‖h − i‖ = ‖h + i‖ = √(h²+1)`, so the quotient has norm 1.

## Tier discipline

- `cayley_on_circle`: **theorem-grade** (complex norm arithmetic over ℂ).
- The reading "Cayley circle = critical line = lossless cavity = reflection |R|=1": **identification**
  (the framework's resonator dictionary; the unit-circle fact is what's proved).
- The full matrix Cayley unitarity `Uᴴ U = 1` for `U = (H−iI)(H+iI)⁻¹` on the concrete `H = 3I − B₂(167)`:
  numerically receipt 102 (4e-16); the eigenvalue-level fact here is the clean theorem-grade core; the
  matrix-level `UᴴU=1` is a later commit (lean.md Lean-exception: heavy matrix-inverse proof).
- "Therefore RH": NOT claimed. This certifies real ⟹ on-circle; the adelic lift stays open.

Source: receipts 102 (Cayley unitary on H=3I−B₂167), 117 (reflection→unitary→real→Re=½); BEDROCK §0.
Bridges `Framework/Bedrock/Conservation.lean` (real spectrum) and `Framework/QuantumMechanics/BornRule.lean`
(unitarity ⟹ conservation): real spectrum ⟺ Cayley-on-circle ⟺ lossless ⟺ on the line.
-/

namespace Framework.Bedrock

open Complex

/-- **Cayley image of a real number is on the unit circle.** For real `h`, the Cayley transform
    `(h − i)/(h + i)` has norm `1`. Eigenvalue-level "self-adjoint generator ⟹ unitary flip":
    a real energy maps to a pure phase (a lossless standing wave), the discrete-time `U = (H−iI)(H+iI)⁻¹`.
    The Cayley spectrum on `‖z‖=1` is the unit-circle image of the real spectrum on the line. -/
theorem cayley_on_circle (h : ℝ) :
    ‖((h : ℂ) - I) / ((h : ℂ) + I)‖ = 1 := by
  have hden : (h : ℂ) + I ≠ 0 := by
    intro heq
    have him : ((h : ℂ) + I).im = 0 := by rw [heq]; simp
    simp at him
  rw [Complex.norm_div]
  have hnum : ‖(h : ℂ) - I‖ = Real.sqrt (h ^ 2 + 1) := by
    rw [Complex.norm_def, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
               Complex.I_re, Complex.I_im]
    ring_nf
  have hden' : ‖(h : ℂ) + I‖ = Real.sqrt (h ^ 2 + 1) := by
    rw [Complex.norm_def, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
               Complex.I_re, Complex.I_im]
    ring_nf
  rw [hnum, hden']
  have hpos : (0 : ℝ) < Real.sqrt (h ^ 2 + 1) := Real.sqrt_pos.mpr (by positivity)
  field_simp

end Framework.Bedrock
