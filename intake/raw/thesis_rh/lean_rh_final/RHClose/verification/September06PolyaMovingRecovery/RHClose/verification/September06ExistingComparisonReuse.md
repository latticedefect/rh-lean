# Existing comparison work to reuse — 2026-09-06

This is a source/receipt audit prompted by the user's concern about repeating
earlier work. No historical experiment was rerun or changed. The saved
calculations below are numerical evidence, not fresh Lean certificates.

Paths below are relative to `/Users/tbids/Projects/New Physics`.

## The continuum-prime and Lévy precursors already exist

`thesis_final/16_riemann_hypothesis/sage/175b_weighted_absorb_room.sage`
already compares `sum Lambda(n)/sqrt(n) A(log n)` with
`integral exp(u/2) A(u) du`. Its July 10 ledger at
`thesis_final/16_riemann_hypothesis/proof.md:17422-17463` diagnoses a missing
low-end-offset adjustment, invalidates the registered room inference, and
registers 175c to isolate the coupling to `psi(t)-t` by partial summation.
No corresponding 175c source/receipt was found in the searched inventory.
The following ledger entry at lines 17465-17494 also retracts a claimed
closure chain: payment alone left an RH-equivalent confinement hypothesis.
These are existing author corrections, not new falsifiers from this pass.

`thesis_final/16_riemann_hypothesis/sage/255_levy_energy_identity.sage`
already supplies the unweighted Lévy translation-energy calculation. The
current accepted `WeightedJumpIdentity` and `PolyaLevyEnergyLimit` provide
the weighted formal ingredients. The exact present continuum/variance
assembly was not found in the searched corpus and remains unformalized.
The full source/formula comparison is in `September06PolyaExteriorReview.md`.

## The graph-square comparison already exists

`thesis_final/experiments/sage/ch14_number_theory/094_form_dictionary.sage`
constructs an explicit transport from logarithmic {2,3}-walk lattice samples
to joint Satake phases, builds a positive graph Gram form, and compares it to
a 25-mode windowed Weil form. Its defining formulas are at lines 1-28 and
118-149. This is precisely the kind of graph-square/Weil comparison we should
reuse rather than propose afresh.

The saved `_out/094_form_dictionary.json` and `.txt` report a matrix
correlation 0.7167927845 and relative Frobenius discrepancy 0.6973, after one
fitted scale. The first soft/generic ratios across levels 167,359,719,1019,1439
are approximately 1.0192,0.1911,1.4074,1.7169,1.1289. These values do not show a
monotone fall or a small residual. The script's final interpretation is printed
unconditionally and describes a hoped-for behavior more strongly than these
actual values establish. The code and raw output remain intact.

The author's later correction at `thesis_final/14_number_theory/README.md:6759-6795`
explicitly rejects this sampler and redirects the work to a per-term
dictionary. Subsequent 077/079 compression and 100/101 q-section/comma work
do not supply a repaired global form identification; their finite, fitted,
or conjectural boundaries are recorded in `September06PolyaExteriorReview.md`.

Useful existing asset: the explicit transport and test harness. Unresolved
input: a proved map/comparison with a controlled residual, especially on small
spectral directions. Correlation or a fitted scale is not that bound.

## The inverse-compression comparison already exists

`thesis_final/experiments/sage/ch14_number_theory/070b_positivity_transport.sage`
constructs a discrete q-digamma shift operator and studies its q-to-1 limit on
a fixed 25-mode window class (lines 1-28,74-143). It explicitly leaves the
continuous family coupling finite graph forms to the zeta form unresolved.
Its `_out/070b_positivity_transport.json` and `.txt` are the existing evidence.

Useful existing asset: the archimedean discrete-to-continuous operator
construction and its normalization. Unresolved input: positivity of a single
family with the required arithmetic coupling and convergence in a norm strong
enough for the actual form domain. Do not redo a q-Gamma experiment as though
that family had not already been identified as the missing step.

## The Ricci/sector experiment already exists

`thesis_final/experiments/sage/ch14_number_theory/240_receipt.md` and its
`240_archimedean_attack_spectral_gap_monotone.sage` companion record finite
Ricci-surgery gap experiments and a positive chosen photon direction in a
Gaussian Weil matrix. The receipt's own final section lists unresolved
projection, basis-limit and identification questions. Preserve those limits.
A scalar positive direction cannot supply positivity on every current window
without the missing theorem connecting those domains.

## Earlier broad attempts and practical reuse

`fresh_derivation/25_kerr_primon/45_weil_positivity.sage` already explores
Gaussian/Li and level 167 Selberg comparisons. Its source uses approximations
and a finite list of known critical-line zeros, so it must not become a source
of an unconditional all-zero positivity assumption.

`thesis_final/notes/fold_photon.md` also preserves scattering, theta duality,
and photon-temperedness arguments, together with an acknowledged global
assembly gap. These are existing research directions; a new title or a new
physical analogy does not close that gap.

The present moving-prime files should be described as adapters to existing
PNT/Abel calculus, with exact current statements and axiom receipts. They do
not replace the older comparison research. The companion
`September06MovingPrimeReuseAudit.md` records exact reused mathematical
suppliers and the scope of its search for matching old adapters.

Before the next proof assignment, identify the relevant earlier comparison,
read its actual saved outcome, and write down the precise additional estimate
being attempted. This source-to-target check is now in RHClose/AGENTS.md.
