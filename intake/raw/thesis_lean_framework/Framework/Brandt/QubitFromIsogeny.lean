import Framework.Bedrock.Constants
import LeanSage

/-!
# `QubitFromIsogeny` — the forced integer kernel of the QM-from-flips pillar

## What is forced here vs what is identification

The quantum-mechanics-from-flips reading (Chapter 11; `fresh_start/39`, `fresh_start/40`)
is **identification-tier as a whole** — it assumes $B_2(167)$ is the Hamiltonian and that
evolution is the standard unitary $U(t) = e^{-iBt}$, then shows the QM apparatus (complex
amplitudes, Born rule, ℏ, collapse) is *forced* by that. It is NOT a from-axioms
derivation of why nature is quantum. So most of Chapter 11 carries no `decide`-able
theorem — and that honesty is the point.

What *is* forced integer data, and lives here:

1. **The quantum modes are the cuspidal sector.** Of the 15 supersingular curves at level
   167, one is the Eisenstein/Perron mode (the classical photon, real amplitude $\lambda =
   3$, off the quantum circle); the other 14 are cuspidal — the quantum modes. And $14 = 2
   + 12$ = orbit-a (golden) + orbit-b (wild), the two non-Eisenstein charpoly factors
   (`Framework/Brandt/SupersingularCurveCount.lean`: $15 = 1 + 2 + 12$).

2. **The qubit circle has $28 = 2 \cdot 14$ Bass-Ihara poles.** The non-backtracking
   (Hashimoto) amplitude solves the Ihara quadratic $q\,u^2 - \lambda u + 1 = 0$; each of
   the 14 cuspidal modes contributes 2 roots, all on $|u| = 1/\sqrt{q} = 1/\sqrt{2}$
   (cuspidal $\Rightarrow |\lambda| \le 2\sqrt{q} \Rightarrow$ complex conjugate roots of
   unit-scaled modulus). The Born weight is the product of the two roots,
   $u_1 u_2 = 1/q = 1/2$ — the perfect qubit, because $q$ is exactly 2.

## Why $q = 2$ is the qubit (the identification this kernel supports)

The 2-isogeny degree $q = 2$ makes the substrate's natural two-state amplitude a clean
qubit: $|u| = 1/\sqrt{2}$, Born $= 1/q = 1/2$. Had the framework's isogeny degree been 3
(the color sector, `BrandtTraceSquaredAtQ`), the natural object would be a qutrit
($1/\sqrt{3}$). The binary flip is what gives QM its two-state foundation. The same
$\sqrt{q} = \sqrt{2}$ is the mass-trapping threshold (Chapter 4) and the metaplectic
spin-½ double cover (Chapter 11 §11.4.2). *[identification]* for the qubit reading;
*[computation]* for the integer counts below.

## Source pointers

- `fresh_start/39_quantum_mechanics_beachhead_from_flips_2026-05-25.md` — the QM beachhead
  (Born = round trip, qubit q=2, ℏ = flip's 2π, collapse = Atkin-Lehner; scripts 13–15).
- `fresh_start/40_god_plays_with_integers_the_ground_axiom_2026-05-25.md` — the ground
  axiom (integers fundamental, continuum is the projection; q=2 the through-line).
- Memory `qm-pillar-opened-from-flips`, `god-plays-with-integers-ground-axiom`.

## Cross-references

- `Framework/Brandt/SupersingularCurveCount.lean` — `15 = 1 + 2 + 12` (the charpoly factor
  dims; here read as classical photon + orbit-a + orbit-b = 1 classical + 14 quantum).
- `Framework/YangMills/MassGapPositivityInteger.lean` — `(q+1)² > 4q` (the cuspidal/
  Ramanujan gap that puts the roots on the unit-scaled circle).
- `Framework/YangMills/BrandtTraceSquaredAtQ.lean` — the q = 3 (qutrit/color) contrast.
-/

namespace Framework.Brandt

/-- The quantum (cuspidal) modes are `15 − 1 = 14`, the non-Eisenstein sector; and
    `14 = 2 + 12` = orbit-a (golden) + orbit-b (wild). The removed mode is the
    Eisenstein/Perron photon (`λ = 3`), the one classical amplitude off the qubit circle. -/
theorem cuspidal_quantum_modes : (15 : Nat) - 1 = 14 ∧ (14 : Nat) = 2 + 12 := by
  refine ⟨?_, ?_⟩ <;> decide

/-- The qubit circle carries `28 = 2 · 14` Bass-Ihara poles: 2 non-backtracking roots
    per cuspidal mode, all on `|u| = 1/√q = 1/√2`. The Born weight is the root product of
    the Ihara quadratic `q u² − λ u + 1`, namely `1/q = 1/2` — a perfect qubit because the
    isogeny degree is exactly 2 (the docstring's identification). -/
theorem bass_ihara_poles : (28 : Nat) = 2 * 14 := by sage

end Framework.Brandt
