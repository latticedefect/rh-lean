import RiemannHypothesis.WeilForm
import Mathlib.NumberTheory.Harmonic.ZetaAsymp

/-!
# `ArchKernelZetaResidue` — the shared `γ` between the archimedean kernel and ζ's residue

## Context

Tom (2026-07-07): "we have a relationship between the residue and the archimedean."
`sage/172_arch_gate.py`'s formula for the archimedean integral carries the constant
`-γ - ln π` (`γ` = Euler-Mascheroni). `RiemannHypothesis/WeilForm.lean`'s `archKernel`
is defined directly from `Complex.digamma` (`archKernel τ = Re ψ(¼+iτ/2) - ln π`),
and Mathlib's own `tendsto_riemannZeta_sub_one_div` (`Mathlib.NumberTheory.Harmonic.
ZetaAsymp`) gives ζ's Laurent-expansion constant at `s = 1` as the SAME named
constant, `Real.eulerMascheroniConstant`. This file makes that shared identifier
explicit at the one point (`τ = 0`) where `archKernel`'s own definition unfolds
without needing any further digamma evaluation.

## Honest scope

`archKernel_zero_eq_digamma_quarter` below is the definitional unfolding only —
`archKernel 0 = (Complex.digamma (1/4 : ℂ)).re - Real.log Real.pi`, true by `rfl`
after simplifying the `τ=0` substitution. It does NOT evaluate `Complex.digamma (1/4)`
in closed form: Gauss's digamma theorem gives `ψ(¼) = -γ - π/2 - 3 ln 2` classically,
but that exact value is NOT currently in Mathlib and NOT proved anywhere in this
project — searched (`digamma`, `1/4`, `quarter`) and confirmed absent. Stating that
`archKernel 0`'s constant IS `-γ-lnπ` (as `sage/172_arch_gate.py`'s formula and
`ArchKernel.lean`'s internal `hstageA` both use) therefore still rests on that
missing classical evaluation — flagged here explicitly, not smuggled past.
`zeta_residue_constant_is_eulerMascheroni` records the OTHER side of the shared
constant (Mathlib, already proved) so both halves of "the relationship between
the residue and the archimedean" are named in one place, pointing at the same
`Real.eulerMascheroniConstant`, with the missing link (Gauss's evaluation of
`ψ(¼)`) named precisely rather than assumed.
-/

namespace RiemannHypothesis.ArchKernelZetaResidue

open RiemannHypothesis Complex

/-- **`archKernel` at `τ=0` unfolds to the digamma value at `¼`** — the definitional
content of `archKernel τ = Re ψ(¼+iτ/2) - ln π` (`WeilForm.archKernel`) specialized
to `τ = 0`, where `¼ + 0·I/2 = (1/4 : ℂ)` needs no further simplification. -/
theorem archKernel_zero_eq_digamma_quarter :
    archKernel 0 = (Complex.digamma (1 / 4 : ℂ)).re - Real.log Real.pi := by
  unfold archKernel
  norm_num

/-- **ζ's Laurent-expansion constant at `s=1` is `Real.eulerMascheroniConstant`** —
Mathlib's own fact (`tendsto_riemannZeta_sub_one_div`), restated here by name so
it sits next to `archKernel_zero_eq_digamma_quarter` as the other half of the
shared constant. -/
theorem zeta_residue_constant_is_eulerMascheroni :
    Filter.Tendsto (fun s : ℂ => riemannZeta s - 1 / (s - 1)) (nhdsWithin 1 {1}ᶜ)
      (nhds (Real.eulerMascheroniConstant : ℂ)) :=
  tendsto_riemannZeta_sub_one_div

/-- **The missing link, named precisely.** If `Complex.digamma (1/4 : ℂ)`'s real
part equals `-Real.eulerMascheroniConstant - Real.pi/2 - 3*Real.log 2` (Gauss's
classical digamma theorem at `¼` — NOT proved here, NOT currently in Mathlib,
searched and confirmed absent), then `archKernel 0` and ζ's residue constant
share exactly `Real.eulerMascheroniConstant`, matching `sage/172_arch_gate.py`'s
own `-γ-lnπ` constant and `ArchKernel.lean`'s internal `hstageA`. Stated as a
hypothesis-taking corollary so the dependency on that missing classical fact is
explicit, not hidden inside a `sorry`. -/
theorem archKernel_zero_shares_eulerMascheroni_of_digamma_quarter
    (hGauss : (Complex.digamma (1 / 4 : ℂ)).re
      = -Real.eulerMascheroniConstant - Real.pi / 2 - 3 * Real.log 2) :
    archKernel 0 = -Real.eulerMascheroniConstant - Real.pi / 2 - 3 * Real.log 2
      - Real.log Real.pi := by
  rw [archKernel_zero_eq_digamma_quarter, hGauss]

end RiemannHypothesis.ArchKernelZetaResidue
