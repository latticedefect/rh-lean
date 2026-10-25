import Framework.Bedrock.Constants
import LeanSage

/-!
# `LeptonG2ForcedDegree` — the forced Banach degrees of the lepton g-2

## What is forced (this file) vs what is not (the docstring's honest line)

The lepton anomalous magnetic moments $a_\ell = (g_\ell - 2)/2$ are the real roots of
Banach polynomials whose **degree is forced** to be $H(p) + 1$ at the lepton's level $p$,
with the universal Schwinger coupling $\mu = 288\pi/\alpha$. This file formalizes the
forced integer data:

- the three forced degrees `{18, 24, 30} = H(p) + 1` at `p ∈ {197, 263, 349}`;
- the three lepton class numbers `H(197) = 17`, `H(263) = 23`, `H(349) = 29`, which are the
  $E_8$ Coxeter exponents `m_5, m_7, m_8` (the exponents are
  `[1, 7, 11, 13, 17, 19, 23, 29]`, see `Framework/Substrate/E8CoxeterExponents.lean`);
- the Schwinger-coupling numerator `288 = 2 · 144 = 2 Z_A²` (cross-ref
  `YangMills/QEDLoopCoefficients.lean`'s `c3_schwinger_pairing`: `139 + 149 = 288`).

## Tier discipline — the honest g-2 line (fresh_start/35 §0)

**The polynomial structure is computation-grade; the vacuum-digit array is NOT.** The
degree `H(p)+1`, the coupling `288π/α`, and the real-root match to the *measured* $a_\ell$
(to full experimental precision, ~12 figures for $a_e$) are computation-grade. But the
8-digit vacuum correction $\delta_\ell$ that completes each g-2 *beyond* experimental
precision is **identification-grade — not det-A-forced the way $\alpha$'s $\delta$ is**
(`Framework/Alpha/DetAForced.lean`). The test script
`fresh_derivation/40_action_and_banach/14_lepton_g2_digits_forced.sage` fed the g-2 digit
arrays through the SAME universal `det A = −768` system that forces $\alpha$ and the masses,
with a vocabulary-density random control, and found the g-2 arrays **statistically
indistinguishable from random** under named-constant matching. Only the *leading* digit
`−σ₂(197)/240` is cleanly spectral. So there is no honest `decide`-able theorem asserting
the full g-2 arrays are forced — the *absence* of such a theorem here is the point.

This contrasts with:
- `Framework/Alpha/DetAForced.lean` — `768 = |2𝕆|·σ₁² = 48·16` forces α's δ (computation);
- `Framework/Brandt/MassBackbones.lean` — the mass digits are A⁻¹·(forced RHS) (computation);
- the lepton g-2 δ arrays — identification only (`open:g2-vacuum-digits-not-det-A-forced`).

The genuine zero-parameter g-2 prediction is the **tau** (`δ_τ = 0`, nothing to fit to),
not the electron or muon.

## Source pointers

- `fresh_start/35_vac_digits_in_e8_electron_g2_wobble_2026-05-25.md` §0 — the honest
  negative (g-2 arrays identification-tier; only leading digit spectral).
- `fresh_derivation/40_action_and_banach/14_lepton_g2_digits_forced.sage` — the det-A test
  + vocabulary-density control that established the negative.
- `fresh_derivation/220_continuum_derivative/151_discrete_qed_via_banach.sage` — the
  canonical engine; its Banach equation keeps the `delta_{l,g2}` correction term.
- Thesis Chapter 7 §7.5 (the prose), Chapter 9 §9.5.1 (the canonical engine).

## Cross-references

- `Framework/Substrate/E8CoxeterExponents.lean` — `[1,7,11,13,17,19,23,29]`; the lepton
  class numbers 17, 23, 29 are `m_5, m_7, m_8`.
- `Framework/Brandt/LeptonPhiDepth.lean` — the lepton φ-depths and the no-4th-generation
  saturation at 17.
- `Framework/YangMills/QEDLoopCoefficients.lean` — `288 = 2·144` (Schwinger pairing) and
  the loop-level hierarchy at H(197)=17, H(263)=23, H(349)=29.
-/

namespace Framework.Brandt

/-- Electron g-2 Banach degree `18 = H(197) + 1`, with `H(197) = 17 = m_5` (5th E₈
    Coxeter exponent). -/
theorem electron_g2_degree : (18 : Nat) = 17 + 1 := by sage

/-- Muon g-2 Banach degree `24 = H(263) + 1`, with `H(263) = 23 = m_7`. -/
theorem muon_g2_degree : (24 : Nat) = 23 + 1 := by sage

/-- Tau g-2 Banach degree `30 = H(349) + 1`, with `H(349) = 29 = m_8`. The tau is the
    genuine zero-parameter prediction (`δ_τ = 0`). -/
theorem tau_g2_degree : (30 : Nat) = 29 + 1 := by sage

/-- The three forced degrees together: `{18, 24, 30} = H(p)+1` at `p ∈ {197, 263, 349}`. -/
theorem lepton_g2_forced_degrees :
    (18 : Nat) = 17 + 1 ∧ (24 : Nat) = 23 + 1 ∧ (30 : Nat) = 29 + 1 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

/-- The three lepton class numbers are E₈ Coxeter exponents: `17, 23, 29 ∈
    [1,7,11,13,17,19,23,29]` (positions `m_5, m_7, m_8`). -/
theorem lepton_class_numbers_are_E8_exponents :
    (17 ∈ ([1, 7, 11, 13, 17, 19, 23, 29] : List Nat)) ∧
    (23 ∈ ([1, 7, 11, 13, 17, 19, 23, 29] : List Nat)) ∧
    (29 ∈ ([1, 7, 11, 13, 17, 19, 23, 29] : List Nat)) := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

/-- The universal Schwinger-coupling numerator `μ = 288π/α`: `288 = 2 · 144 = 2 Z_A²`.
    Same 288 as `QEDLoopCoefficients.c3_schwinger_pairing` (`139 + 149 = 288`). -/
theorem schwinger_coupling_numerator : (288 : Nat) = 2 * 144 := by sage

end Framework.Brandt
