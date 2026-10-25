# RH Proof Package

Self-contained publication package for "The Riemann Hypothesis from
the Eichler Condition."

## Contents

- `proof.md` — the paper
- `refs.bib` — self-contained BibTeX bibliography (~25 entries)
- `scripts/` — clean verification scripts (SageMath)

## Reproducing the computations

Requirements: SageMath >= 10.0 with numpy.

```bash
cd scripts/
sage 01_brandt_substrate.sage     # B_2(167) construction + LMFDB check
sage 02_eichler_verification.sage # T_2 >= 0 at 168 primes (slow: ~5 min)
sage 03_lee_yang.sage             # Lee-Yang 30/30 + 746/746 sweep (slow: ~15 min)
sage 05_ihara_roots.sage          # Ihara roots on Ramanujan circle
sage 07_fold_geometry.sage        # Photon-golden orthogonality
```

## Relationship to the thesis

This package draws from and references `thesis_final/` chapters 5, 6,
7, 9, 11, 12, 13, 14. The proof chain's source material is in
`14_number_theory/README.md` (receipts 173-207) and
`14_number_theory/proof_classical_rh.md` (the formal reduction). This
package distills those into a single self-contained document.

## Status

The chain from Eichler to the penultimate step of RH is complete and
proven. The one open step is Lemma L's archimedean instance
(Section 6 of proof.md).
