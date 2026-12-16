# shtuka_excitations — 2026-12-16

Tom, 2026-12-16: "it can't be one black hole, it's an excitation of the shtuka field ... use the stronger math now, take
the previous results as guidance, they lead us here, and see what you can do or find alpha".

A pre-registered test: do the lepton mass ratios or α⁻¹ appear in the exact excitation spectrum of the shtuka (the even
unimodular genera of rank 16 and 24 with their Kneser gluing at p = 2, 3), with the excitations' Frobenius data? Earlier
runs of the idea: `2026-12-14_lepton_invariant_gaps` (Brandt gaps at the levels 197, 263, 349; negative, and the source of
the rank-24/rank-16 ratio 135), `2026-12-14_shtuka_mass_law` and `2026-12-14_shtuka_three` (the spectra and the mass law
used here as cross-checks).

## Proposal (written before the run)

`PREREG.md` in this folder, written at 12:08 EST before any comparison was computed: targets, the grammar (6 families,
11 rule-transform pairs, 1209 values, 4836 comparisons), the thresholds (1%, 0.1%; α⁻¹ also 0.01%), the success
criterion, the verdict rule and the two nulls. It also lists the values worked out by hand while reading the tree before
it was written.

## Run
- command: `sage -python compute/sage/shtuka_excitations/shtuka_excitations.py > compute/receipts/2026-12-16_shtuka_excitations/log.txt`
- python: Sage's Python 3.14.3 (SageMath 10.9) with numpy 2.4.4, mpmath 1.4.1, sympy 1.14.0; no Sage library calls
- machine: Darwin arm64
- repo commit: da81856fb08600195555ddda0ca84cf84f1d962e (script and receipt uncommitted at the run)
- inputs: parsed at run time from the Lean sources (`nebeVenkovT2`, `nbr24TwoL`, `nvVecL`, `tauVals`, `niemeier`,
  `coZero`, `a1Class`); the tree's formulas (`photonPoly`, `bracket`, `rank16Matter`, `sym2Mode`, `deltaMode`,
  `ikedaMode`) re-implemented over ℤ; file:line of every source printed in the log
- parameters: exact integers, `Fraction` and sympy for the data and the cross-checks (charpoly by sympy, determinants
  by Bareiss); observed values in mpmath at 40 digits; nulls in numpy float64, seed 20261216, 20000 draws each, in
  chunks of 2000; Sato–Tate draws by inverting `(θ − sin θ cos θ)/π` on a 200001-point grid
- wall time: 0.7 s inside the script, 2.2 s with start-up; run once
- log: `log.txt`

## To rerun

From the repo root, the command above. The run stops with `STOP:` if any cross-check against the tree fails, if the
grammar's size differs from `PREREG.md`, or if the vectorised path used for the nulls disagrees with the exact path on the
observed data (agreement in this run: 3.3·10⁻¹³ relative). Same seed, same output.
