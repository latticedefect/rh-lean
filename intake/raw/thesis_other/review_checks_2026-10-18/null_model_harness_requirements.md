# Null-model harness for the digit / RHS / vocabulary pipeline — requirements

Date: 2026-10-18. Status: requirements, no code yet. Tier of this document: [identification] for the design, [computation] for every number quoted from the receipts.

## 1. Purpose

The mass-spectrum engine (`07_mass_spectrum/sage/01_genuine_engine.sage`, `12_full_spectrum_engine.sage`) produces each particle as

    m / m_anchor = backbone + Σ_{k=0..7} c_k / base^(k+1),      c = A⁻¹ · RHS,

with `A` the fixed 8×8 constraint matrix (det −768), `base` = 240 (12 for the Higgs), and RHS eight integers written as framework-constant formulas. `13_rhs_reconstruction.sage` states the direction in which those formulas were obtained: "reconstruct all RHS from digit arrays … compute RHS = A·digits (the FORWARD direction), then identify each RHS value as a framework constant", with the identification done against the dictionary `vocab` in its §7 (about 150 named integers, several marked `?`).

The external evaluations of Chapters 6 and 7 (`chapter6_evaluation.md`, `chapter7_evaluation.md`) found that the digit arrays are the balanced base-240 expansion of (target ÷ anchor − backbone), and that with two operations on ~32 named integers every integer in [−120, 120) is nameable. Chapter 13 §13.2.0 measured a 34% naming rate on Hecke traces at primes up to 1000. None of these is a measurement of the engine's own false-positive rate. This harness measures it.

The question the harness answers: **when the same procedure is run on targets that are not physics, how often does it produce a named backbone and eight named RHS values?** If the answer is "about as often as for the real particles", the identifications carry no evidence and the method must change before any further particle is added.

## 2. Objects under test (read in full before coding; cite by path)

| object | source file | what the harness takes from it |
|---|---|---|
| constraint matrix `A`, det −768 | `07_mass_spectrum/sage/01_genuine_engine.sage` §2 | verbatim |
| backbone formulas and RHS formulas, 10 particles | `12_full_spectrum_engine.sage` §2 | verbatim, as the real-data arm |
| stored digit arrays, 15 particles | `13_rhs_reconstruction.sage` §3 | verbatim |
| identification vocabulary `vocab` | `13_rhs_reconstruction.sage` §7 | verbatim, including the `?` entries, which count as misses |
| walk counts σ_k, NB₆, Q_b′(1), L₈ from B₂(167) | any of the three; independently `checks/ch5_checks.py` | recomputed, not pasted |
| α digit system (eight corner values, calibration of the eighth) | `06_alpha/sage/01_banach_iteration.sage`, `09_rhs_channel_exponent_map.sage` | the real-data arm for α |
| lepton equation n = b + δ + c·[Z_p(φⁿ) − H], c = k·b/144, k = (H(p) − 17)/2 | `07_mass_spectrum/sage/07_lepton_tower.sage`, `92_stiffness_as_generation_times_base_over_cavity.sage`, `93_`, `94_` | the real-data arm for leptons |
| anchors and targets | the PDG values stored in the scripts | kept exactly as stored, including the 2018 values |

Nothing in the thesis is edited. The harness imports or copies these objects with their provenance line.

## 3. The procedure under test, written as the forward map

For a target T with anchor a:

1. r = T / a.
2. Backbone: an integer bb with |r − bb| ≤ 1/2 (base 240: |r − bb| < 120/240 is the first-digit range). For the real particles bb is the stored formula; for null targets it is round(r), then checked for a vocabulary name.
3. Digits: c = balanced base-240 expansion of (r − bb), eight digits, ROUND_HALF_EVEN, exactly as `checks/ch7_checks.py` reproduces the stored arrays.
4. RHS = A · c (eight integers).
5. Identification: each of the nine integers (bb and RHS₀…RHS₇) is looked up (i) exactly in `vocab`; (ii) as x = u ∘ v with u, v in the base set of named integers and ∘ ∈ {+, −, ×, ÷}; (iii) as a three-term combination. Record the lowest level at which it is named.

The output per target is the vector of nine identification levels and the resulting mass deviation (which is zero by construction for any target whose residual is representable; the harness records it to show this).

## 4. Null constructions

**N1, random targets.** 2,000 fake masses drawn log-uniform between 1 MeV and 200 GeV (seed recorded), anchored on m_e; a second batch of 500 anchored on the derived m_p. Run §3. Report the distribution of "integers named at level (i), (ii), (iii)" out of nine, and compare with the fifteen real particles.

**N2, shuffled vocabulary.** Keep the fifteen real particles. Replace `vocab` by 200 random dictionaries of the same size and the same magnitude distribution (same multiset of |values|, random relabelling and random sign pattern). Rerun step 5. Report the real-vocabulary naming count against the distribution over shuffles.

**N3, swapped prime.** Rebuild the walk-count backbone vocabulary (σ_k, NB_k, Q_b′(1), det, class number) from B₂(p) for p ∈ {163, 173, 181, 191, 251} using `checks/ch5_checks.py`, keep everything else, and rerun §3 on the fifteen real particles. Report how many particles still receive a named backbone and how many RHS entries are still named. This tests whether 167 is doing any work in the engine.

**N4, the lepton equation.** For 2,000 fake muons drawn log-uniform between 50 and 200 MeV: choose b as the fraction a/q, q ≤ 50, nearest to log_φ(T/m_e); set c = 3b/144; iterate the fixed point with δ = 0; record the residual in ppm. Report the fraction below 9.1 ppm (the real muon's digit-free residual, `checks/ch12_lepton_dig.py`) and the full distribution. Repeat for fake taus in 1 to 3 GeV with k = 6 and the 132 ppm residual.

**Positive and negative controls (run first, every time).** (P) A planted target exactly equal to bb + Σc_k/240^(k+1) with bb = 1836 and c = the stored proton digits must return the stored digits and RHS and the same nine names. (N) A planted target with bb = 2003 (prime, absent from every vocabulary level) must fail identification at the backbone. If either control fails, the run is invalid.

## 5. Reporting and pass/fail

The statistic is the number of named integers per particle, 0–9, at each level. For each level:

- Report the real particles' mean and the N1 and N2 null means with their 95% ranges.
- **No evidence:** the real mean lies inside the null 95% range. This is the expected outcome and it closes the question: the engine's naming cannot distinguish physics from noise, and the chapter text must say so.
- **Evidence:** the real mean lies above the null 97.5th percentile at level (i) with `vocab` as shipped. Then report the excess and which particles carry it, and treat N3 as the next test.
- N3 is reported as a count out of fifteen for each prime, with 167 in the same table.
- N4 is reported as the null fraction at the real residual, i.e. the p-value of the digit-free muon and tau.

Every number is printed with its seed and is reproducible from the JSON the run writes. No sentence in the output names an integer except through the vocabulary lookup.

## 6. Implementation constraints

- Pure Python 3.12 with `fractions` and `decimal`; no Sage. The Brandt matrices, characteristic polynomials and walk counts come from `checks/ch5_checks.py` (already validated against the chapters at 167, 197, 263, 349 and 91 further primes).
- Deterministic: one seed per null, written into the output.
- Runtime budget: under ten minutes on this machine for N1–N4 together.
- Output: `thesis_final/review_checks_2026-10-18/null_model_harness/results.json` and `results.md`; the script beside them.
- No edits to any thesis file. If a vocabulary entry is ambiguous (`?`, duplicate keys such as 63 and 69 both "nc*m7", 105 and 115 both "S*m7"), it is used as written and the ambiguity is listed in `results.md`.

## 7. What this does not test

The harness tests the digit/RHS/naming step only. It does not test the Banach fixed point for α, whose status is in `chapter6_evaluation.md` (eighth constraint calibrated to CODATA 2018, fourteen integer alternatives); it does not test the lepton stiffness rule beyond N4; it does not touch the QED pipeline, the RH or Yang–Mills material.

## 8. Companion deliverables, independent of the harness

1. A dated note stating m_τ = 1777.165 MeV from the digit-free lepton equation with b_μ = 144/13, b_τ = 305/18, c = k·b/144, k = (H(p) − 17)/2, and the alternative 1776.8515 MeV with the stored digits; both against PDG 2024 1776.93 ± 0.09 and Belle II 2023 1777.09 ± 0.14.
2. A dated note stating m_S = m_H √(7/12) = 95.62 ± 0.08 GeV with PDG 2024 m_H, and the CMS 95.4 GeV excess as the comparison, with the caveat that four √(a/b), a, b ≤ 20, land within 1 GeV.

These two take an hour and should go out before any harness result.
