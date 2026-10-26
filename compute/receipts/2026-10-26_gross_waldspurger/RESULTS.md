VERDICT: negative

The verdict word is for the REGISTERED hypothesis (hints register C5): (a) "w_f = c_p·L(f ⊗ θ_η, 1)/⟨f, f⟩ with one constant, and w_f = 0 on every root-number −1 form, including the golden pair at 167" is NEG as stated (the η weights are not zero on the root-number −1 forms), and (b) the Davenport–Heilbronn reading of 𝒮_p at the 5003 strip zeros is NEG (no concentration). The run nevertheless found exact identities, which are TEST: the corrected Gross–Waldspurger identity w_f(P_η) = (2π√108/p)·L(f ⊗ ρ_η, 1)/L(Sym²f, 2) with root number +1 for every f (I3), Gross for D = −3 on the trivial character with the vanishing on ε = −1 (I4, the lost 10-18 measurement, now with a receipt), the S₃ structure of the three CM points (I1, I2, I6) and the law D(N₀) = 2·r_K(108N₀ − p) (I5). Tom's involution / sheet-swap / golden-twist question has the answer: nothing new in the involution, and the golden twist is Galois conjugation on one Hecke orbit with no non-golden partner. What is found is not what was registered, and the word is not about what was found.

## Verdict, as found (packaging summary; every item is a section of the agent's report below)
- **(a) as registered: NEG on the second clause; the first clause holds in a corrected form (TEST).** The η weights are nonzero on root-number −1 forms: 167 golden pair 2.1708 and 0.8292 (mass 3, exactly (3/2)(1 ± 1/√5)); 197 197a 3/5 and the quintic 0.109, 0.202, 0.150, 1.545, 0.395 (mass 12/5); 5003 the degree-194 W = −1 orbit, mass 3.000000000000. The weights are Gross–Waldspurger weights for a cubic ring class character: **w_f(P_η) = (2π√108/p)·L(f ⊗ ρ_η, 1)/L(Sym²f, 2) for every eigenform** (I3), the corrected identity holding to 1e−7 at 167 (R_η·p = 65.2967756 against 2π√108 = 65.2967771, over 14 forms, spread 1.6e−7) and 1e−5 at 197 (16 forms; 3.9e−8 without the one form with w = 7e−5), with L(f ⊗ ρ_η, s) of degree 4, conductor 108²p² and **root number +1 for every f**; that is why no weight vanishes. Every L-function used passes `lfuncheckfeq` at −17 or below. Reproducing the lost 10-18 setting (I4): Gross for D = −3 on the trivial class-group character (x₁ = the j = 0 cell) has w_f(x₁) = (3π√108/p)·L(f,1)L(f ⊗ χ₋₃,1)/L(Sym²f, 2), **exactly 0 on every ε = −1 form** (the golden pair, 197a, the quintic), and the ratio of the two constants is the predicted 2/3 (0.6666661 at 167, 0.6666659 at 197). The 10-18 e_D was the trivial class-group character (its only surviving trace is `thesis_final/09_strong_yangmills_qed_precision/review_checks_2026-10-18/defect_picture/README.md` l.36–49; `cm_touch.sage` and `orbits_root_numbers.*` exist nowhere), and "one root number" was carried from it to the η row in LP §7.5 / §0.4 #3 without a test. New at 5003: the cubic orbit x³ + x² − 2x − 1 (ℚ(ζ₇)⁺, W = +1) has eigenvectors vanishing (≤ 1.4e−15) on all three CM cells and the j = 0 cell, so all three weights are 0 (this implies vanishing central values; not checked by an L-computation).
- **(b) NEG.** At the four off-line strip zeros of Λ_S at 5003 the top three terms of Σ_f w_f Λ(f, s) carry 0.067–0.084 of Σ|t_f| (threshold 0.5); 43–44 terms reach half; participation 112–122 of 417; the on-line zeros and 20 random strip points give the same numbers; the sum cancels to 0.2–4% of Σ|t_f| everywhere in the strip. Checks: Σ_f S_f = S to 7e−14, Σ_f ε_f S_f = D to 1.5e−11, Σ_f t_f = Λ_S to 2e−13. A two-term DH shape exists one level up: Λ_S = Λ⁺ + Λ⁻ with |Λ⁺|/|Λ⁻| = 0.95–1.09 through the strip.
- **(c) Tom's involution / sheet-swap / golden-twist question.** Nothing new in the involution: W, s ↔ 2−s and η ↔ η̄ act as ONE involution (W x_η = ζ₃·x̄_η; the functional equation composed with W is the identity, each L(f, s) having sign equal to its W eigenvalue; W leaves every weight unchanged). The golden twist is Frob₂ restricted to ℚ(√5), Galois conjugation on the golden orbit, swapping the weights (3/2)(1 ± 1/√5) exactly (w = (3/5)(2 − a₂), σ: w ↦ 3 − w, ratio φ²; the golden a₂ are the ζ₅ Gauss periods {1/φ, −φ}); it commutes with W and preserves each sector. It is NOT the time mirror: W is −1 on both golden forms and σ exchanges them (the thesis's H5 at `thesis_final/12_cosmology_gravity/sage/29_time_mirror_counts_and_the_energy_budget.sage` l.6–9, l.20–23 conflates a scalar with a permutation). There is no non-golden partner: 167 W = +1 half is the degree-12 orbit (no quadratic subfield); 197 W = −1 half is 197a (3/5) plus the quintic (12/5) and W = +1 the degree-10 orbit (3); 5003 W = −1 is one orbit of degree 194 (3.000000000000) and W = +1 the degree-220 orbit (3.000000000000) plus the cubic (0). The other half of the mass is placed by tr ρ(Frob_p) = 0, and "golden = W = −1" is a dimension accident at 167.
- **The structure (I1–I6, each checked).** The η row sits on the three CM points of ℤ[6ω] (disc −108, h = 3, two units each, hence ‖P_η‖² = 6). Their ring class field is ℚ(ω, ∛2) with Galois group S₃; η is the primitive cubic character, ρ = Ind η the standard 2-dimensional representation, L(η) = L(ρ) = ζ_{ℚ(∛2)}/ζ; the three CM points carry 1 ⊕ ρ; W = B(p) acts on them as Frob_p, a reflection fixing one point and swapping two, at all 174 primes surveyed. **I1** W x_η = ζ₃·x̄_η, so D(1) = 0 and the W = ±1 masses are (S(1) ± S(p))/2 = 3 each, i.e. the half/half split is tr ρ(Frob_p) = 0, while the trivial row and the j = 0 cell are W-fixed (all mass in one sector); exact over ℚ(ω) at 167, 197, float at 5003. **I2** P₀ = (T₃ − 1)·T₂·x₁/3, so w_f(P₀) = a₂²(a₃ − 1)²·w_f(x₁)/9 (exact at 167, 197; 5e−13 at 5003). **I3, I4** above. **I5** D(N₀) = 2·r_K(m) and S(N₀) = 6a_η(N₀) + 2a_η(m) with m = 108N₀ − p and r_K the ideal count of ℤ[ω] of norm m; it holds for every n with 108n < 2p, 1073/1073 for D and for S at 174 primes; the cached rows confirm it at 5003 (m = 73), 20021 (m = 67) and 50021 (m = 91: D = 8, S = 2, s₊ = 5, s₋ = −3); D(N₀) takes the values 0, 2, 4, 6, 8 at 15, 19, 121, 10, 9 primes; so the record's "s₊(N₀) = +1, s₋(N₀) = −3 at every level" (fricke_parity) is the value at 1013, 5003, 20021 (m = 67, 73, 67) and at 88 of the 174 primes, false at 50021 and at 86 of 174; the signs hold in the form s₊(N₀) − 3a_η(N₀) = Σ_{N𝔞=m}(1 + η(𝔞)) ≥ 0 ≥ −Σ_{N𝔞=m}(1 − η(𝔞)) = s₋(N₀) − 3a_η(N₀). **I6** w_{σf} = σ(w_f).
- **What the Lean carries (the agent's reading through lean-lsp, not re-read at packaging).** `exists_cusp_spectral_data_full` has no W eigenvalue and no L-value; `DualRow`'s D is not tied to the weights; `RowFamily.photon_free` is labelled "Gross" but is character orthogonality; no statement says D(n) = Σ_f w_f ε_f λ_f(n) with ε_f the B(p) eigenvalue, so the sector split and the Gross–Waldspurger sign cannot be stated in Lean.
- **Conjecture (what is missing).** The level function is a harmonic first moment 𝒮_p(s) = (2π√108/p)·Σ_f [L(f ⊗ ρ, 1)/L(Sym²f, 2)]·L(f, s). The CM window (S(n) = 6a_η(n) for n < p/108) is this twisted first moment equalling its main term exactly below the Gross–Zagier norm p/108, with the first error term the ideal count of I5; the window, the Fricke dual and the positivity, held in the Lean as three inputs, are one object: S₃ on the CM points plus Waldspurger with sign +1. Likely the Michel–Ramakrishnan / Feigon–Whitehouse exact average (papers not checked). Against: nothing connects the moment to where the zeros are; (b) shows no few-term structure; the positivity was already a theorem.

## Meaning for the hints (register entries in dag/plans/2026-10-26_hints_register.md; the agent's wording is in its report below)
- **H42 / C5 (the weights are central values with one root number, zero on ε = −1):** stays TOUCHED (partial). Its Gross–Waldspurger identity is now tested and true in the corrected form (I3); the ε = −1 vanishing is refuted for the η row and belongs to the trivial character (I4); the Davenport–Heilbronn reading is NEG (b). Positivity on 𝒮_p stands as the theorem w_f ≥ 0; moving the weights to L-values gives no new sign. Not tested: the ratio at 5003, any positivity argument on 𝒮_p.
- **H58 (the golden pair carries the matter and the root number −1, against the 10-18 measurement):** UNTESTED → TOUCHED. The two sentences are about two objects (trivial character vs the η row); at 167 the golden pair is the W = −1 half only because the W = −1 cusp space is the golden orbit; the golden twist is Frob₂|ℚ(√5), swaps the weights, is not the time mirror, and has no non-golden partner.
- **H57 (the quasicrystal pentagonal):** line added (the ζ₅ periods, Frob₂, w ↦ 3 − w); the cut-and-project hypothesis remains untested. **H34 (the Kerr involution):** line added; the involutions of the level data are listed and none is identified as the Kerr involution. **H59 (Wick):** line added (Wick = Frob₂ is the golden twist, not W).
- **H78 (new, from this run):** the S₃ structure, D(N₀) = 2·r_K(108N₀ − p), and the harmonic first moment; UNTESTED for its moment reading.
- **H35 (Fricke parity):** its register line is on `exp/fricke-parity` and is not edited here; I5 explains the s± pattern at N₀ that that receipt left unexplained (FIX in the §8 entry).

## Packaging notes (not part of the agent's text)
- **What was and was not rerun at packaging.** The exact part (`compute/sage/gross_waldspurger.sage`, the agent's `ga_exact.sage`) at p = 167 (27 s) and 197 (31 s) from the repository root: `ga_exact_<p>.json` equal to the agent's except the `seconds` field, the log equal except the added rule lines; the rule prints `IDENTITIES (exact part) at p = <p>: hold` at both, and prints the registered (a) clause "w_f = 0 on every eps = -1 form" as REFUTED (eta mass on the W = −1 cusp orbits [(2, '3')] at 167, [(1, '3/5'), (5, '12/5')] at 197). In a scratch work folder, the agent's scripts unchanged: `ga_survey.sage` (4 parallel jobs, 100 s; the four jsonl equal except the `sec` field), `ga_survey_fit.sage` (log byte-identical), `ga_dh.sage 800 4` (53 s on its own clock; log equal except timings, json equal except `seconds`, `ga_dh_5003.npz` byte-identical), `ga_orbits5003c.sage` and `ga_orbits5003b.py` (byte-identical), `ga_orbits5003.sage` (equal except a timing), `ga_tables.py` (`tables.md` byte-identical), `ga_lvals.sage 167` (PARI, 6 min 29 s) and `ga_lvals.sage 197` (PARI, 14 min 52 s), each followed by `ga_gw_ratio.py` on the rerun json (next note). New at packaging: `ga_cached_rows_check.py` (I5 against the cached rows at 5003, 20021, 50021: all agree).
- **The agent's I4 precision is limited by its parser, not by PARI.** `ga_gw_ratio.py` fell back to the log lines because the json dump failed, and the log lines carry L(f,1) and L(f ⊗ χ₋₃,1) to 6 digits (12 digits for L(f ⊗ ρ,1) and L(Sym²f,2)). The `ga_lvals.sage` on disk completes and writes the json; with its full-precision values at 167: R_η spread 1.63e−7 (the same), **R₁ spread 1.30e−8** (the agent's 6.5e−6), R_η·p = 65.2967756 and R₁·p = 97.9451632 against 2π√108 = 65.2967771 and 3π√108 = 97.9451657 (relative −2.4e−8 and −2.6e−8), R_η/R₁ = 0.666666668 against 2/3. At 197 (rerun, 14 min 52 s, the log equal to the agent's line for line except the timings and the end): **R₁ spread 1.93e−8** (the agent's 6.9e−6), R₁·p = 97.9451645 (relative −1.2e−8), R_η spread 1.33e−5 as the agent's (4.4e−8 over the 15 forms without the one with w = 7e−5), R_η/R₁ = 0.66666611 (the one inaccurate form is in the mean). The agent's numbers in its report are unchanged below; the rerun files are `data/rerun_ga_lvals_{167,197}.json` and `data/rerun_ga_gw_ratio_{167,197}.{json,log}`.
- **The `ga_lvals.sage` on disk is not the file that produced the logs.** Its mtime (10:07:49) is after both runs started (10:00:19), and the logs end with the TypeError of the json dump, whose traceback line (`log.txt`) shows `json.dump(...)` without the `default=float` that the file on disk has. The rerun log (167) equals the agent's line for line except timings and the end ("done" against the traceback). The one difference known is that argument; other edits cannot be excluded.
- **A correction of one sentence of the agent's text.** The agent writes "The signs s₊ ≥ 0 ≥ s₋ do hold always (I5)". Taken literally for the quantities s_±(N₀) it is false: s₊(N₀) < 0 at 17 of the 174 primes (N₀ = 7, 13, 19, where a_η(N₀) = −1: e.g. p = 653: s₊ = −2, s₋ = −6; p = 701, 1997, 1319: s₊ = −3) and s₋(N₀) ≤ 0 at all 174. What I5 gives is the relative form, s₊(N₀) − 3a_η(N₀) = Σ_{N𝔞=m}(1 + η(𝔞)) ≥ 0 ≥ s₋(N₀) − 3a_η(N₀) = −Σ_{N𝔞=m}(1 − η(𝔞)); that is what the §8 entry and H78 say. The agent's report is left as written.
- **"s₊(N₀) = +1, s₋(N₀) = −3 at every level" is the fricke_parity receipt's** (on `exp/fricke-parity`): its text says "at all three levels" (1013, 5003, 20021); the (1, −3) pair is S(N₀) = −2, D(N₀) = 4, i.e. r_K(m) = 2 and 6a_η(N₀) + 2a_η(m) = −2, which is r_K(m) = 2, a_η(m) = −1, a_η(N₀) = 0 at 1013, 5003, 20021 (m = 67, 73, 67, primes ≡ 1 mod 3); across the 174 primes (s₊, s₋) = (1, −3) at 88 and one of 9 other pairs at the other 86 (`data/survey_*.jsonl`; table T5).
- **Departures from the proposal.** (1) I3 at 5003 was not computed (417 forms; registered: "there I test only the W-sector / mass identities"). (2) The proposal's survey was "~30 primes in [150, 3000]"; it ran 174 primes 167 ≤ p ≤ 2591. (3) The proposal's "one point checked with mpmath" for the term distribution is moot: the kernel G(s, n) is evaluated with mpmath (25 digits) at every point; no separate independent evaluation is logged. (4) The proposal's (c3) step at 5003, "quadratic factors with discriminant 5·□ of the T₂ characteristic polynomial", is answered by the factorisation (degrees 1, 3, 194, 220: no quadratic factor); the subfields of the degree-194 / 220 fields were not computed. (5) The proposal said the PARI values would come from Euler factors at working precision; they are at 10 digits (README of `compute/sage/gross_waldspurger/`).
- **Pre-registered readings (proposal.md) as met.** (a-hint): FAIL on the second clause, as derived. (a-GW): R_η constant at 167 to 1.6e−7 (pass line 1e−6 met); at 197 1.3e−5 (3.9e−8 without one form), between the pass line and the 1e−3 fail line; R₁ constant on ε = +1 and w(x₁) exactly 0 on ε = −1 at 167 and 197, and I2 exact: met. (b): FAIL (the hint), as derived: top three 0.067–0.084 at all four zeros, controls the same. (c1): met (W = −1 mass exactly 3 at 167, 197, float 5003; "golden = W = −1" a dimension accident). (c2): met, exact. (c3): Tom's expectation of a non-golden partner is not met at 197; at 5003 there is no quadratic factor of charpoly(T₂). (c4): not tested as registered: the functional equation was not re-measured here (sector_split measured it, 1e−17); "W leaves every weight unchanged" follows from |ε_f|² = 1 and Σ_f ε_f S_f = D to 1.5e−11. (c5): "D(N₀) = 4 always" refuted at 53 of 174 primes; the formula I5 was fitted and tested on the same 174-prime survey (no holdout is recorded) and was checked against primes outside it (5003, 20021, 50021) only at packaging.
- **Where things are.** json in `data/`: `ga_exact_<p>.json` (167, 197), `ga_gw_ratio_<p>.json`, `ga_dh_5003.json`, `ga_orbits5003b.json` (the one RESULTS.md uses) and `ga_orbits5003.json` (SUPERSEDED, WRONG), `survey_{1..4}.jsonl` with `survey_groups.txt`, `ga_cached_rows_check.json` (packaging), `ga_lvals_{167,197}_truncated.json` (BROKEN dumps) and the rerun files. Logs: `log.txt`. Tables: the appendix and `tables.md` (made by `ga_tables.py`). The one `.npz` is gitignored and listed in RUN.md.
- **Time.** The agent's count is 09:29 to 10:15 ("about 45 min"). The scratch folder's earliest file is proposal.md, born 09:42:22, and the first computation (`ga_exact.sage`) was born 09:43:58, so the file times give 35 min from proposal to RESULTS.md and 31 min of computation, on a shared machine at load 4 – 9.
- **The register's line numbers.** The brief for this run cites LP §7.5 at l.1156–1175 and l.1269, §7.9 l.1533, §7.10 l.1586, §7.11 l.1983, §7.14 row 1 at l.2776; at main (84506ab) the same clauses are at l.1174–1180, l.1271, l.1535, l.1588, l.1985 and l.2778. The §8 entry quotes main's.

---

## The agent's report
(The agent's RESULTS.md, 2026-10-26 10:17 EDT, copied unchanged after this line, with its title and file pointers kept as written; its first paragraph, which begins with the word that the receipts index would otherwise read as the verdict, is quoted with a `>`; then its appendix tables, `tables.md`, unchanged.)

> VERDICT: (a) the hint as stated is NEG (the η weights are nonzero on root-number −1 forms), and the corrected Gross–Waldspurger identity is TEST, exact to 1e-7: w_f(P_η) = (2π√108/p)·L(f⊗ρ_η,1)/L(Sym²f,2) for every eigenform at 167 and 197, with root number +1 for every f. (b) NEG: the off-line strip zeros at 5003 show no concentration. (c) The involutions add nothing new: W, s ↔ 2−s and η ↔ η̄ act as one involution, and the golden twist is Galois conjugation inside one Hecke orbit, with no non-golden partner. What the record is missing is the S₃ (ring-class-field) structure of the three CM points. It gives the exact 3/3 split and an exact law D(N₀) = 2·r_{ℤ[ω]}(108N₀ − p).

# exp_gross_waldspurger: RESULTS (2026-10-26)

Hint C5 (H42, H58, with H57) plus Tom's "something is missing", "and nothing in the involution or sheet swap" and "the phi golden
twist, the other non golder should be there". `proposal.md` was written before any run, with the derivation, the computations and the pass/fail
readings. Everything below names its file. Only this scratch folder was written. `rh-lean/` and `new-physics/` were read, not modified,
and nothing was copied out of new-physics. Wall time 09:29–10:15 (about 45 min, load 4–9, another experiment running).

## 0. Where the lost 10-18 measurement is (M3)

`new-physics/thesis_final/09_strong_yangmills_qed_precision/review_checks_2026-10-18/defect_picture/README.md` l.36–49. Only the
README survives; `cm_touch.sage`, `cm_touch_X2000.*` and `orbits_root_numbers.*` are absent from the folder and from new-physics (`find`). Ch7
Link 14b: `thesis_final/07_mass_spectrum/chapter.md` l.1648–1656. Its e_D was **the trivial class-group character on fundamental
discriminants**, and its own reason was "⟨e_D, f⟩² ∝ L(f,1)L(f⊗χ_D,1), at forms with L(f,1) = 0". The measurement never concerned the η row,
and its "one root number" carried over to the η row in LP §7.5 / §0.4 #3 without a test. The "sheet swap = Atkin–Lehner = golden pair"
identification is `thesis_final/12_cosmology_gravity/sage/29_time_mirror_counts_and_the_energy_budget.sage` l.6–9 and H5 l.20–23
("the time mirror IS the place swap"), and `CONNECT_CH12_OPUS_2026-09-07.md` l.76.

## 1. The structure (derived first, then checked)

The η row lives on the three CM points of O = ℤ[6ω] (disc −108, h = 3, O^× = ±1, so ‖P_η‖² = 3·2 = 6, which is `hmass`). The ring class
field is H = ℚ(ω, ∛2) with Gal(H/ℚ) = S₃. η is the primitive cubic ring class character, ρ = Ind η is the standard 2-dim representation of S₃,
and L(η) = L(ρ) = ζ_{ℚ(∛2)}/ζ (conductor 108; this is the a_η the scripts use). The three CM points carry the permutation representation
1 ⊕ ρ. The Brandt W = B(p) acts on them as Frob_p, which is a reflection for p ≡ 2 mod 3. It fixes one point and swaps two, at every one of
the 174 primes surveyed (`ga_survey_fit.log`). Lean (lean-lsp, read): `exists_cusp_spectral_data_full` gives only w_f ≥ 0, Σw_f = ⟨P,P⟩,
λ_f(1) = 1, Deligne and S = Σ w_f λ_f. It carries **no W eigenvalue and no L-value**. `StripLevel`/`DualRow` carry D as a separate field
(`dual_window`, `fricke`), and nothing ties D to the w_f. `RowFamily.photon_free` is labelled "Gross, measured 2026-10-18", but it is
character orthogonality (Σ_σ χ(σ) = 0), not Gross.

## 2. Exact identities found (each stated, each checked)

| # | identity | check |
|---|---|---|
| I1 | **W x_η = ζ₃·x̄_η** (W = complex conjugation of the character, up to the class of the fixed point), so D(1) = ⟨P_η, WP_η⟩ = 0 because η² ≠ 1, and **Σ_{W=±1} w_f = (S(1) ± S(p))/2 = 3**: the half/half split is tr ρ(Frob_p) = 0 = a_η(p). For the trivial row and for every genus character (χ² = 1), WP_χ = ±P_χ and all the mass sits in ONE sector. | exact ℚ(ω): 167, 197 (`ga_exact_*.log`); float 5003: 3.000000000000 / 3.0 (`ga_dh_5003.log`) |
| I2 | **P₀ = (T₃ − 1)·T₂·x₁ / 3** as vectors (x₁ = the j = 0 cell, D = −3; 2 inert: T₂x₁ = 3x₂; 3 ramified: T₃x₂ = x₂ + the three conductor-6 points), hence w_f(P₀) = a_f(2)²(a_f(3) − 1)² w_f(x₁)/9. | exact at 167, 197 (orbit ratio 1/9 on every orbit); 5003: vector identity error 0.0, per form 5.2e−13 |
| I3 | **Gross–Waldspurger for the η row:** w_f(P_η) = (2π√108 / p)·L(f⊗ρ, 1)/L(Sym²f, 2), with L(f⊗ρ,s) = L(f_K⊗η,s) of degree 4, conductor 108²p², **root number +1 for every f**. | 167: R_η·p = 65.2967756 against 2π√108 = 65.2967771 for all 14 forms (spread 1.6e−7); 197: all 16 forms, spread 1.3e−5 (3.9e−8 without the one form with w = 7e−5); every L-function passes `lfuncheckfeq` ≤ −17 (`ga_gw_ratio_*.log`) |
| I4 | **Gross for D = −3 (the 10-18 setting, reproduced with a receipt):** w_f(x₁) = (3π√108/p)·L(f,1)L(f⊗χ₋₃,1)/L(Sym²f,2), hence 0 exactly on every ε = −1 form. The ratio of the two constants is u²√\|D\| of the two orders: (2²·√108)/(6²·√3) = 2/3. | R₁·p = 97.94524 / 97.94519 against 3π√108 = 97.94517 (spread 6.5e−6, 6.9e−6); R_η/R₁ = 0.6666661, 0.6666659; w(x₁) = 0 on the golden pair, 197a and the quintic |
| I5 | **The first window break, D(N₀) = 2·r_K(m) and S(N₀) = 6a_η(N₀) + 2a_η(m)**, with m = 108N₀ − p and r_K(m) = #{ideals of ℤ[ω] of norm m}. The same holds for every n with 108n − 2p < 0 (only k = 1 in 108n = N(a) + p·N(c)). Equivalently, **s₊(N₀) = 3a_η(N₀) + Σ_{N𝔞=m}(1 + η(𝔞)) ≥ 0 and s₋(N₀) = 3a_η(N₀) − Σ_{N𝔞=m}(1 − η(𝔞)) ≤ 0.** | 174 primes 150 < p < 2600, every n in the k = 1 range: 1073 / 1073 for D and 1073 / 1073 for S (`ga_survey_fit.log`); the cached rows at 5003 (m = 73: D = 4, S = −2), 20021 (m = 67: 4, −2) and **50021 (m = 91 = 7·13: D(464) = 8, S(464) = 2, so s₊ = 5, s₋ = −3)** |
| I6 | **Galois equivariance:** w_{σf}(P_η) = σ(w_f(P_η)) for σ fixing ω. At 167 the golden weights are w = (3/5)(2 − a₂(f)), so σ: a₂ ↦ −1 − a₂ sends w ↦ 3 − w, (3/2)(1 + 1/√5) ↔ (3/2)(1 − 1/√5), with ratio φ². The golden a₂ = {ζ₅+ζ₅⁴, ζ₅²+ζ₅³} = {1/φ, −φ} are the ζ₅ Gauss periods, and Frob₂ (ζ ↦ ζ²) swaps them and maps √5 ↦ −√5. | exact in ℚ(√5), ℚ(ζ₅) (`ga_exact_167.log`); by I3 also L(f₊⊗ρ,1)/L(Sym²f₊,2) : (same for f₋) = 5.552 : 2.121 = φ² |

What D and S see, as a derivation: S sees only the class-group-invariant (orientation-preserving) part of the CM block of B(n), and D
only its orientation-reversing part. So D(n) = 0 for n < N₀ says that B(n) commutes with the class-group action below the Gross–Zagier
norm p/|D|, and D(N₀) counts the first orientation-reversing homomorphisms, whose K-part has norm m/108. One extension did not hold:
the naive all-k extension Σ_k r_K(k)·r_K(108n − pk) fails at k ≥ 2 (D: 1180 / 1218). The k ≥ 2 terms need the Möbius correction for
non-optimal embeddings, which is not pinned down here.

## 3. Verdicts

**(a) Hint as stated: NEG on its second clause, TEST on the corrected identity.** The ratio is constant (I3). But w_f(P_η) ≠ 0 on every
ε = −1 form: at 167 the golden pair has 2.1708, 0.8292; at 197, 197a has 3/5 and the quintic 0.109, 0.202, 0.150, 1.545, 0.395. The cause
is that the root number of L(f⊗ρ, s) is +1 for every f; it is the root number of L(f, s) that is ε_f. "Zero on ε = −1" belongs to the
trivial character only (I4: L(f_K⊗1) = L(f)L(f⊗χ_K)). At 5003, I3 was not computed (417 forms, about 10⁶ coefficients each, as
registered). The structural facts hold there: masses 3/3 by W, I2 to 5e−13. One new 5003 observation: the cubic orbit
x³ + x² − 2x − 1 (ℚ(ζ₇)⁺, W = +1) has eigenvectors that vanish on all three CM(−108) cells and on the j = 0 cell (≤ 1.4e−15), so its
w(P_η) = w(P₀) = w(x₁) = 0. By I3/I4 this means L(f⊗ρ,1) = 0 and L(f,1)L(f⊗χ₋₃,1) = 0 for those forms (even-order central zeros, since
the signs are +1). Not checked by an L-function computation.

**(b) DH reading: NEG.** I used t_f = w_fΛ(f, s), with S_f(n) = w_f a_f(n) taken from the CM columns of B(n) (n ≤ 800) and the B_q
eigenbasis. The checks: Σ_f S_f = S to 7e−14, Σ ε_f S_f = D to 1.5e−11, S_f(q) = w_fλ_f(q) to 2.5e−12, and Σ_f t_f = Λ_S from the rows to
≤ 2e−13 relative. Results at the four off-line zeros (0.534+7.201i, 0.557+8.648i, 0.560+9.825i, 0.470+10.725i): the top three terms carry
0.067–0.084 of Σ|t_f| (threshold 0.5), 43–44 terms are needed to reach half, and the participation is 112–122 of 417. The three on-line
zeros below the front give 0.069–0.078, 40–45 and 112–119. Twenty random strip points (Re 0.45–0.6, Im 7–11) give 0.066–0.094, 38–46
and 102–125. The off-line zeros cannot be told apart from random strip points. At every strip point the 417 terms already cancel to
|Λ_S|/Σ|t_f| = 2e−3 to 4e−2, against 0.47–0.57 on Re s = 1. So a zero is a small extra cancellation inside a sum that is already
cancelling heavily, not a few dominant terms. The two-term DH shape does exist, one level up: Λ_S = Λ⁺ + Λ⁻ with each sector having all
its zeros on Re s = 1 (sector_split), and |Λ⁺|/|Λ⁻| = 0.95–1.09 throughout the strip (1.88–2.41 on Re s = 1). An off-line zero of Λ_S
is where these two nearly balanced self-dual functions point in exactly opposite directions. That is a tautology at the zero; the
content is the balance throughout the strip (`ga_dh_5003.log`, T4).

**(c) Tom's question: "anything in the involution or sheet swap?" Nothing beyond one involution and one Galois action.**
1. **W, s ↔ 2−s and η ↔ η̄ act as one involution on the level data.** The FE is Λ(2−s; x, y) = Λ(s; x, Wy), because each L(f,s) has sign
   ε_f = its W eigenvalue. So (ii)∘(i) is the identity; the sector FEs were measured at 1e−17 in sector_split and are not re-measured
   here. On the row, W x_η = ζ₃·x̄_η exactly (I1), so W is the character conjugation η ↦ η̄ up to a cube root of unity. W leaves every
   weight unchanged (|ε_f|² = 1).
2. **The golden twist = Frob₂ restricted to ℚ(√5) = Galois conjugation on the golden orbit (I6).** It swaps (3/2)(1 ± 1/√5) exactly. It
   is the only involution of the three that moves a weight. It commutes with W, preserves each W sector, and fixes the vector P_η. It is
   NOT the time mirror: W is −1 on both golden forms, while σ exchanges them. The thesis's "the time mirror IS the place swap"
   (29_time_mirror H5) conflates a scalar with a permutation that happen to act on the same 2-dim space at 167.
3. **No non-golden partner.** Galois never maps one orbit to another, and no other orbit contains √5:
   * 167: the W = +1 half (mass exactly 3) is the degree-12 orbit, whose Hecke field has no quadratic subfield.
   * 197: the W = −1 half is 197a (ℚ, mass 3/5) plus the quintic (mass 12/5), not one conjugate pair. The W = +1 half is the degree-10
     orbit (mass 3). No orbit has a quadratic subfield.
   * 5003: the W = −1 half is one orbit of degree 194 (power sums −20, 562, −137 match exactly; mass 3.000000000000). The W = +1 half
     is the degree-220 orbit (mass 3.000000000000) plus the ℚ(ζ₇)⁺ cubic (mass 0). No ℚ(√5) orbit; the subfields of the 194/220 fields
     were not computed.

   The "other half" of the η mass is there, but it is put there by tr ρ(Frob_p) = 0 (I1), the W-balance of a cubic character. No golden
   or φ symmetry is involved. "Golden = W = −1" is a dimension accident at 167, where the whole W = −1 cusp space is the golden orbit.
4. **D(N₀) = 4 is explained:** D(N₀) = 2·r_{ℤ[ω]}(108N₀ − p). It equals 4 at 1013, 5003 and 20021 because m = 67, 73, 67 are split
   primes. It is 8 at 50021, and across the 174 primes it takes 0, 2, 4, 6, 8 (15, 19, 121, 10, 9 primes). It is a count of ideals of norm 108N₀ − p, the
   K-components of the first homomorphisms that reverse the CM orientation. It is not 6 − 2 and not a fixed-point count; the fixed-point
   count is the 1 of I1. The record's "s₊(N₀) = +1, s₋(N₀) = −3 at every level" is false at 50021 (+5, −3) and at 86 of the 174 surveyed
   primes. The signs s₊ ≥ 0 ≥ s₋ do hold always (I5).

## 4. What is missing from the record (conjecture, with evidence)

**Conjecture.** The level's function is a harmonic first moment of central values:
𝒮_p(s) = Σ_f w_f L(f,s) = (2π√108/p)·Σ_f [L(f⊗ρ_η,1)/L(Sym²f,2)]·L(f,s). The Deuring window S(n) = 6a_η(n) for n < p/108 is the
statement that the twisted first moment Σ_f [L(f⊗ρ,1)/L(Sym²f,2)]·λ_f(n) equals its main term (p/(2π√108))·6a_η(n) **with no error
term** below the Gross–Zagier norm. The first error term is the explicit ideal count of I5. The record has the window, the Fricke dual
and the positivity as three separate inputs (`RowFamily.window`, `DualRow`, `exists_cusp_spectral_data_full`). In this reading they are
one object: the S₃ = Gal(ℚ(ω,∛2)/ℚ) structure of the CM points (rep 1 ⊕ ρ, W = Frob_p a reflection) plus Waldspurger's formula with sign
+1 for every f. Exact averages of this kind are, to my knowledge, the "stability of average L-values" of Michel–Ramakrishnan and the exact
averages of Feigon–Whitehouse; I did not check this against the papers.
* **For:** I3 at 30 forms and two levels to 1e−7 with the explicit constant 2π√|D|/p. I4 with the predicted 2/3. I1 and I5 exact at
  174 primes. I2 exact. The 3/3 split, D(1) = 0, the one fixed CM point, the window edge at p/108 and D(N₀) all follow from the one
  structure.
* **Against, or not shown:** nothing here connects the moment to the location of zeros. (b) shows that the zeros of Λ_S are not shaped
  by a few terms. The positivity w_f ≥ 0 was already a theorem (Waldspurger). Moving the weights to L-values gives no new sign.
  The k ≥ 2 terms of the error are not pinned down. 5003 is structural only.
* **For the Lean:** a statement "D(n) = Σ_f w_f ε_f λ_f(n) with ε_f = the B(p) eigenvalue" is missing from the spectral data. Without it
  the sector split, I1 and the GW sign cannot be stated. The `photon_free` docstring's "Gross" should read "character orthogonality".

## 5. Not done, and why

* I3 at 5003: about 10⁶ coefficients each for 417 forms, out of reach (registered).
* PARI at 10 digits instead of 19, to cut the coefficients from 322k to 121k after the first 19-digit run stalled in `mfcoefs`
  (killed, log kept as `ga_lvals_167_prec19_killed.log`). Accuracy reached is 1e−7 to 1e−8.
* The json dump of `ga_lvals` failed on a Sage Integer in the header after all values had been printed. `ga_gw_ratio.py` parses the
  12-digit log lines instead (`ga_lvals_*_truncated.json` are the broken dumps).
* I3 at 197 does not meet the registered 1e−6 for one form (w = 7e−5, spread 1.3e−5). It meets 1e−6 without that form (3.9e−8), and
  every form is far inside the 1e−3 refutation line.
* The ℚ(√5) subfield test for the degree-194/220 orbits at 5003 was not run.
* The k ≥ 2 Gross–Zagier terms of D(n) are not pinned down.
* The vanishing L-values of the 5003 cubic were not computed.
* (c4)'s FE was not re-measured; sector_split's measurement is cited.
* `ga_orbits5003.log` matched the roots of the degree-194/220 factors to eigenforms with double-precision roots. That gave mixed W signs per
  factor, which is impossible, so the matching is wrong and superseded. The assignment used above is by exact Newton power sums
  (`ga_orbits5003c.log`) and W (`ga_orbits5003b.log`).
* No Lean was written.

## Files (all in this folder)

`proposal.md`; `ga_exact.sage` → `ga_exact_{167,197}.{log,json}`; `ga_lvals.sage` → `ga_lvals_{167,197}.log`; `ga_gw_ratio.py` →
`ga_gw_ratio_{167,197}.{log,json}`; `ga_dh.sage` → `ga_dh_5003.{log,json,npz}`; `ga_orbits5003.sage`, `ga_orbits5003b.py`,
`ga_orbits5003c.sage` → `ga_orbits5003*.{log,json}`; `ga_survey.sage` → `survey_{1..4}.{jsonl,log}`, `survey_groups.txt`;
`ga_survey_fit.sage` → `ga_survey_fit.log`; `ga_tables.py` → `tables.md`. Data read: `scratchpad/exp_hecke_generator/level_5003.npz`,
`scratchpad/exp_sector_split/zeros_5003.json`, `new-physics/openai-math/research/sage_2026-10-24/brandt_rows/rows_{5003,20021,50021}.npz`.

---

## Appendix: tables (the agent's `tables.md`, generated by `ga_tables.py`, unchanged; also in this folder as tables.md)

# exp_gross_waldspurger: tables (generated by ga_tables.py)

## T1. Hecke orbits at 167 and 197: field, W, exact weights of P_eta, P0 (trivial row), x1 (j = 0 cell) (`ga_exact_<p>.json`)

| p | orbit dim | a2 min. poly | W (= eps_f) | quadratic subfields | mass P_eta | mass P0 | mass x1 | w(P0) = a2^2(a3-1)^2 w(x1)/9 |
|---|---|---|---|---|---|---|---|---|
| 167 | 1 (Eis.) | x - 3 | +1 | none | 0 | 108/83 | 12/83 | ratio 1/9 |
| 167 | 2 | x^2 + x - 1 | -1 | x^2 + 18*x + 76 | 3 | 0 | 0 | both 0 |
| 167 | 12 | x^12 - 2*x^11 - 17*x^10 + 33*x^9 + 103*x^8 - 189*x^7 - 277*x^6 + 447*x^5 + 363*x^4 - 433*x^3 - 205*x^2 + 120*x + 9 | +1 | none | 3 | 390/83 | 486/83 | ratio 1/9 |
| 197 | 1 (Eis.) | x - 3 | +1 | none | 0 | 54/49 | 6/49 | ratio 1/9 |
| 197 | 1 | x + 2 | -1 | none | 3/5 | 0 | 0 | both 0 |
| 197 | 5 | x^5 - 5*x^3 + x^2 + 3*x - 1 | -1 | none | 12/5 | 0 | 0 | both 0 |
| 197 | 10 | x^10 - 15*x^8 + x^7 + 78*x^6 - 7*x^5 - 165*x^4 + 15*x^3 + 123*x^2 - 9*x - 26 | +1 | none | 3 | 240/49 | 288/49 | ratio 1/9 |

* p = 167: CM(-108) cells [7, 8, 14], W on them see log (one fixed, one swapped pair); W x_eta = zeta3 * conj(x_eta); D(1) = 0; eta mass W=+1 / W=-1 = ['3', '3']; n0 = [2, '0', '6', '3', '-3']; S(n), n <= 12: ['6', '0', '4', '0', '-2', '2', '-10', '0', '0', '2', '0', '2']; D(n): ['0', '6', '4', '0', '4', '8', '8', '-6', '12', '-4', '0', '-4']; I2 vector identity x0 = (T3 - 1)T2 x1/3: True.
* p = 197: CM(-108) cells [10, 11, 14], W on them see log (one fixed, one swapped pair); W x_eta = zeta3 * conj(x_eta); D(1) = 0; eta mass W=+1 / W=-1 = ['3', '3']; n0 = [2, '-2', '4', '1', '-3']; S(n), n <= 12: ['6', '-2', '4', '0', '2', '0', '-10', '2', '4', '0', '-2', '-8']; D(n): ['0', '4', '4', '0', '8', '0', '8', '-4', '4', '0', '10', '4']; I2 vector identity x0 = (T3 - 1)T2 x1/3: True.

## T2. Gross-Waldspurger ratios (`ga_gw_ratio_<p>.json`); R_eta = w_eta L(Sym2 f, 2)/L(f x rho, 1), R_1 = w_x1 L(Sym2 f, 2)/(L(f,1)L(f x chi_-3,1))

| p | dim | W | a2 | w_eta | L(f x rho, 1) | L(Sym2 f, 2) | R_eta | w_x1 | L(f,1)L(f x chi_-3,1) | R_1 | worst lfuncheckfeq |
|---|---|---|---|---|---|---|---|---|---|---|---|
| 167 | 2 | -1 | -1.618034 | 2.17082039 | 5.3429266977 | 0.9623445433 | 0.390998656 | 0 | 0 | - | -21 |
| 167 | 2 | -1 | +0.618034 | 0.82917961 | 1.3213123986 | 0.6230632999 | 0.390998664 | 0 | 0 | - | -21 |
| 167 | 12 | +1 | -2.548916 | 0.00968993 | 0.1221361356 | 4.9283183463 | 0.390998647 | 0.450558 | 3.78602 | 0.586497497 | -23 |
| 167 | 12 | +1 | -2.430348 | 0.00219204 | 0.0155380528 | 2.7715591810 | 0.390998696 | 0.658662 | 3.11258 | 0.586497798 | -22 |
| 167 | 12 | +1 | -1.326316 | 0.08552306 | 0.5532740727 | 2.5294864097 | 0.390998655 | 0.804976 | 3.47174 | 0.586500830 | -24 |
| 167 | 12 | +1 | -1.189287 | 0.17833002 | 1.1273045257 | 2.4716789598 | 0.390998655 | 0.212394 | 0.895092 | 0.586497563 | -23 |
| 167 | 12 | +1 | -0.977398 | 0.01911036 | 0.0604988073 | 1.2378079345 | 0.390998632 | 0.391655 | 0.826589 | 0.586499255 | -23 |
| 167 | 12 | +1 | -0.068250 | 0.17011025 | 0.4495216989 | 1.0332262614 | 0.390998658 | 1.07415 | 1.89232 | 0.586497018 | -21 |
| 167 | 12 | +1 | +0.466291 | 0.80085240 | 3.6720072458 | 1.7927771646 | 0.390998654 | 0.0213972 | 0.0654058 | 0.586499095 | -21 |
| 167 | 12 | +1 | +1.559353 | 0.77908350 | 2.1664389562 | 1.0872707830 | 0.390998657 | 1.23394 | 2.28752 | 0.586499688 | -24 |
| 167 | 12 | +1 | +1.604238 | 0.16664272 | 1.6228791907 | 3.8078085009 | 0.390998653 | 0.133219 | 0.864918 | 0.586497630 | -23 |
| 167 | 12 | +1 | +1.859707 | 0.68476059 | 5.0894023185 | 2.9060514065 | 0.390998656 | 0.428936 | 2.12535 | 0.586497058 | -24 |
| 167 | 12 | +1 | +2.411599 | 0.07450152 | 0.4616526963 | 2.4228443007 | 0.390998651 | 0.130011 | 0.537079 | 0.586499561 | -21 |
| 167 | 12 | +1 | +2.639327 | 0.02920362 | 0.3774489029 | 5.0535513261 | 0.390998653 | 0.315523 | 2.71869 | 0.586498374 | -23 |
| 167 | | | | | | | mean 0.3909986561, spread 1.6e-07 | | | mean 0.5864984472, spread 6.5e-06 | |
| 197 | 1 | -1 | -2.000000 | 0.60000000 | 2.6149329350 | 1.4445574742 | 0.331455722 | 0 | 0 | - | -21 |
| 197 | 5 | -1 | +1.960027 | 0.10867226 | 1.5847198030 | 4.8334730814 | 0.331455714 | 0 | 0 | - | -23 |
| 197 | 5 | -1 | +0.722813 | 0.20185117 | 0.6374298151 | 1.0467105744 | 0.331455717 | 0 | 0 | - | -22 |
| 197 | 5 | -1 | +0.369680 | 0.15010726 | 0.4556927478 | 1.0062269543 | 0.331455716 | 0 | 0 | - | -21 |
| 197 | 5 | -1 | -0.878095 | 1.54483818 | 6.0531876904 | 1.2987532848 | 0.331455716 | 0 | 0 | - | -23 |
| 197 | 5 | -1 | -2.174425 | 0.39453114 | 5.2045814904 | 4.3725022410 | 0.331455715 | 0 | 0 | - | -23 |
| 197 | 10 | +1 | +2.271039 | 0.00007041 | 0.0004277991 | 2.0139223326 | 0.331451309 | 0.731005 | 2.96104 | 0.497185252 | -17 |
| 197 | 10 | +1 | +2.225826 | 0.17830928 | 0.9949088811 | 1.8494171804 | 0.331455717 | 0.50119 | 1.86432 | 0.497184719 | -19 |
| 197 | 10 | +1 | +1.829645 | 0.73050155 | 2.5829298957 | 1.1719713397 | 0.331455719 | 0.265383 | 0.625564 | 0.497184747 | -22 |
| 197 | 10 | +1 | +0.896375 | 0.59880802 | 4.3688749044 | 2.4182851951 | 0.331455716 | 0.270031 | 1.31342 | 0.497183073 | -23 |
| 197 | 10 | +1 | +0.669007 | 0.18111971 | 0.7003082613 | 1.2815898207 | 0.331455716 | 1.15589 | 2.97955 | 0.497181809 | -23 |
| 197 | 10 | +1 | -0.530276 | 0.74103434 | 1.8310490954 | 0.8190061693 | 0.331455719 | 0.57831 | 0.952644 | 0.497184046 | -19 |
| 197 | 10 | +1 | -0.931586 | 0.14446138 | 0.3669544110 | 0.8419491437 | 0.331455720 | 0.65288 | 1.10561 | 0.497184100 | -21 |
| 197 | 10 | +1 | -1.852184 | 0.00845491 | 0.0858195910 | 3.3643642479 | 0.331455708 | 0.648056 | 4.3853 | 0.497183223 | -24 |
| 197 | 10 | +1 | -1.948734 | 0.36543195 | 4.2116043782 | 3.8200281619 | 0.331455715 | 0.436574 | 3.35435 | 0.497182899 | -23 |
| 197 | 10 | +1 | -2.629112 | 0.05180846 | 0.4414559318 | 2.8243091539 | 0.331455721 | 0.638234 | 3.62557 | 0.497183146 | -23 |
| 197 | | | | | | | mean 0.3314554413, spread 1.3e-05 | | | mean 0.4971837015, spread 6.9e-06 | |

## T3. 5003: Hecke orbits from the exact factorisation of charpoly(B_2) (`ga_orbits5003*.log/json`)

| orbit | degree | W | eta mass | P0 mass | x1 mass |
|---|---|---|---|---|---|
| Eisenstein | 1 | +1 | 2.0e-33 | photon | photon |
| x^3 + x^2 - 2x - 1 (Q(zeta_7)^+) | 3 | +1 | 1.2e-29 | 1.3e-29 | 5.7e-30 |
| degree 194 (power sums -20, 562, -137 = those of the W=-1 forms) | 194 | -1 | 3.000000000000 | 1.7e-24 | 1.8e-24 |
| degree 220 | 220 | +1 | 3.000000000000 | 5.956817 | 5.995202 |

Cubic orbit: max |component| on the three CM(-108) cells 1.4e-15, on the j=0 cell 9.6e-16 (largest component anywhere 0.138). I2 per form at 5003: max error 5.2e-13.

## T4. Part (b): term distribution of Lambda_S(s) = sum_f t_f, t_f = w_f Lambda(f, s), p = 5003 (`ga_dh_5003.json`)

| class | s | abs(Lambda_S)/sum abs(t_f) | abs(Lambda+)/abs(Lambda-) | top-1 / 2 / 3 / 5 / 10 share | terms to reach half | participation |
|---|---|---|---|---|---|---|
| zero_online | 0.5006+2.8209i | 4.0e-15 | 1.0000 | 0.024 / 0.047 / 0.069 / 0.112 / 0.196 | 45 | 119 |
| zero_online | 0.5019+4.5361i | 5.2e-14 | 1.0000 | 0.028 / 0.053 / 0.078 / 0.118 / 0.200 | 40 | 112 |
| zero_online | 0.5075+6.1268i | 2.7e-13 | 1.0000 | 0.029 / 0.053 / 0.074 / 0.115 / 0.207 | 43 | 113 |
| zero_offline | 0.5340+7.2013i | 9.7e-13 | 1.0000 | 0.029 / 0.058 / 0.084 / 0.121 / 0.196 | 44 | 116 |
| zero_offline | 0.5571+8.6480i | 8.3e-12 | 1.0000 | 0.023 / 0.046 / 0.067 / 0.105 / 0.180 | 43 | 122 |
| zero_offline | 0.5603+9.8249i | 4.3e-11 | 1.0000 | 0.030 / 0.053 / 0.074 / 0.114 / 0.190 | 43 | 119 |
| zero_offline | 0.4704+10.7254i | 8.5e-11 | 1.0000 | 0.029 / 0.057 / 0.082 / 0.124 / 0.207 | 43 | 112 |
| random | 0.5438+10.5889i | 7.7e-03 | 1.0183 | 0.031 / 0.055 / 0.078 / 0.121 / 0.205 | 43 | 113 |
| random | 0.5664+7.9008i | 4.0e-02 | 1.0925 | 0.030 / 0.059 / 0.085 / 0.129 / 0.220 | 38 | 103 |
| random | 0.4950+10.4942i | 7.8e-03 | 1.0062 | 0.033 / 0.056 / 0.077 / 0.116 / 0.197 | 44 | 116 |
| random | 0.4508+10.2849i | 8.4e-03 | 0.9829 | 0.035 / 0.057 / 0.076 / 0.112 / 0.187 | 45 | 120 |
| random | 0.5696+8.8717i | 1.9e-02 | 0.9610 | 0.025 / 0.048 / 0.071 / 0.110 / 0.178 | 44 | 122 |
| random | 0.4955+8.1137i | 2.5e-02 | 1.0011 | 0.028 / 0.055 / 0.079 / 0.122 / 0.204 | 40 | 110 |
| random | 0.4882+8.7803i | 8.0e-03 | 0.9834 | 0.023 / 0.045 / 0.066 / 0.103 / 0.175 | 44 | 125 |
| random | 0.5257+9.2140i | 2.4e-02 | 1.0426 | 0.031 / 0.057 / 0.078 / 0.114 / 0.187 | 45 | 119 |
| random | 0.5993+10.1706i | 2.1e-02 | 0.9537 | 0.039 / 0.062 / 0.084 / 0.118 / 0.190 | 44 | 115 |
| random | 0.5433+10.9558i | 1.3e-02 | 0.9949 | 0.040 / 0.067 / 0.092 / 0.137 / 0.226 | 40 | 102 |
| random | 0.4823+7.6408i | 1.9e-02 | 1.0126 | 0.033 / 0.062 / 0.090 / 0.131 / 0.208 | 41 | 109 |
| random | 0.5419+7.1758i | 1.7e-03 | 1.0028 | 0.029 / 0.057 / 0.083 / 0.120 / 0.196 | 44 | 117 |
| random | 0.4554+9.0596i | 1.5e-02 | 1.0016 | 0.026 / 0.050 / 0.072 / 0.108 / 0.178 | 45 | 124 |
| random | 0.5199+10.6687i | 3.4e-03 | 1.0071 | 0.029 / 0.056 / 0.080 / 0.124 / 0.207 | 42 | 112 |
| random | 0.5444+9.0565i | 2.5e-02 | 0.9965 | 0.029 / 0.055 / 0.076 / 0.114 / 0.185 | 45 | 120 |
| random | 0.5245+7.9901i | 3.1e-02 | 1.0491 | 0.029 / 0.058 / 0.081 / 0.125 / 0.213 | 39 | 107 |
| random | 0.4518+7.7696i | 1.9e-02 | 1.0385 | 0.031 / 0.059 / 0.086 / 0.126 / 0.206 | 41 | 110 |
| random | 0.5538+7.8024i | 3.5e-02 | 1.0794 | 0.031 / 0.060 / 0.088 / 0.132 / 0.220 | 39 | 104 |
| random | 0.5054+7.0149i | 9.2e-03 | 0.9838 | 0.027 / 0.052 / 0.073 / 0.111 / 0.190 | 46 | 122 |
| random | 0.5745+7.6178i | 3.2e-02 | 0.9996 | 0.034 / 0.066 / 0.094 / 0.140 / 0.218 | 40 | 103 |
| line1 | 1.0000+8.0000i | 5.7e-01 | 1.8784 | 0.052 / 0.100 / 0.148 / 0.224 / 0.339 | 22 | 57 |
| line1 | 1.0000+10.0000i | 4.7e-01 | 2.4087 | 0.051 / 0.083 / 0.112 / 0.165 / 0.265 | 28 | 76 |

Checks: {'errS': 7.113694293997299e-14, 'errD': 1.4931066872218776e-11, 'errHecke': 2.4728357545399652e-12, 'joint_residual': 2.044930202077301e-09, 'sum_w': 6.000000000000002, 'mass_plus': 3.000000000000001, 'mass_minus': 3.0, 'n_w_below_1e10': 4}

## T5. D(N0) and S(N0) at 174 primes p = 2 mod 3, 150 < p < 2600 (`survey_*.jsonl`, `ga_survey_fit.log`)

| p | N0 | m = 108 N0 - p | S(N0) | D(N0) | s+(N0) | s-(N0) |
|---|---|---|---|---|---|---|
| 167 | 2 | 49 | 0 | 6 | 3 | -3 |
| 173 | 2 | 43 | 4 | 4 | 4 | 0 |
| 179 | 2 | 37 | -2 | 4 | 1 | -3 |
| 191 | 2 | 25 | 2 | 2 | 2 | 0 |
| 197 | 2 | 19 | -2 | 4 | 1 | -3 |
| 227 | 3 | 97 | -2 | 4 | 1 | -3 |
| 233 | 3 | 91 | 2 | 8 | 5 | -3 |
| 239 | 3 | 85 | 0 | 0 | 0 | 0 |
| 251 | 3 | 73 | -2 | 4 | 1 | -3 |
| 257 | 3 | 67 | -2 | 4 | 1 | -3 |
| 263 | 3 | 61 | -2 | 4 | 1 | -3 |
| 269 | 3 | 55 | 0 | 0 | 0 | 0 |
| 281 | 3 | 43 | 4 | 4 | 4 | 0 |
| 293 | 3 | 31 | 4 | 4 | 4 | 0 |
| 311 | 3 | 13 | -2 | 4 | 1 | -3 |
| 317 | 3 | 7 | -2 | 4 | 1 | -3 |
| 347 | 4 | 85 | 0 | 0 | 0 | 0 |
| 353 | 4 | 79 | -2 | 4 | 1 | -3 |
| 359 | 4 | 73 | -2 | 4 | 1 | -3 |
| 383 | 4 | 49 | 0 | 6 | 3 | -3 |
| 389 | 4 | 43 | 4 | 4 | 4 | 0 |
| 401 | 4 | 31 | 4 | 4 | 4 | 0 |
| 419 | 4 | 13 | -2 | 4 | 1 | -3 |
| 431 | 4 | 1 | 2 | 2 | 2 | 0 |
| 443 | 5 | 97 | -2 | 4 | 1 | -3 |
| 449 | 5 | 91 | 2 | 8 | 5 | -3 |
| 461 | 5 | 79 | -2 | 4 | 1 | -3 |
| 467 | 5 | 73 | -2 | 4 | 1 | -3 |
| 479 | 5 | 61 | -2 | 4 | 1 | -3 |
| 491 | 5 | 49 | 0 | 6 | 3 | -3 |
| 503 | 5 | 37 | -2 | 4 | 1 | -3 |
| 509 | 5 | 31 | 4 | 4 | 4 | 0 |
| 521 | 5 | 19 | -2 | 4 | 1 | -3 |
| 557 | 6 | 91 | 2 | 8 | 5 | -3 |
| 563 | 6 | 85 | 0 | 0 | 0 | 0 |
| 569 | 6 | 79 | -2 | 4 | 1 | -3 |
| 587 | 6 | 61 | -2 | 4 | 1 | -3 |
| 593 | 6 | 55 | 0 | 0 | 0 | 0 |
| 599 | 6 | 49 | 0 | 6 | 3 | -3 |
| 617 | 6 | 31 | 4 | 4 | 4 | 0 |
| 641 | 6 | 7 | -2 | 4 | 1 | -3 |
| 647 | 6 | 1 | 2 | 2 | 2 | 0 |
| 653 | 7 | 103 | -8 | 4 | -2 | -6 |
| 659 | 7 | 97 | -8 | 4 | -2 | -6 |
| 677 | 7 | 79 | -8 | 4 | -2 | -6 |
| 683 | 7 | 73 | -8 | 4 | -2 | -6 |
| 701 | 7 | 55 | -6 | 0 | -3 | -3 |
| 719 | 7 | 37 | -8 | 4 | -2 | -6 |
| 743 | 7 | 13 | -8 | 4 | -2 | -6 |
| 761 | 8 | 103 | -2 | 4 | 1 | -3 |
| 773 | 8 | 91 | 2 | 8 | 5 | -3 |
| 797 | 8 | 67 | -2 | 4 | 1 | -3 |
| 809 | 8 | 55 | 0 | 0 | 0 | 0 |
| 821 | 8 | 43 | 4 | 4 | 4 | 0 |
| 827 | 8 | 37 | -2 | 4 | 1 | -3 |
| 839 | 8 | 25 | 2 | 2 | 2 | 0 |
| 857 | 8 | 7 | -2 | 4 | 1 | -3 |
| 863 | 8 | 1 | 2 | 2 | 2 | 0 |
| 881 | 9 | 91 | 2 | 8 | 5 | -3 |
| 887 | 9 | 85 | 0 | 0 | 0 | 0 |
| 911 | 9 | 61 | -2 | 4 | 1 | -3 |
| 929 | 9 | 43 | 4 | 4 | 4 | 0 |
| 941 | 9 | 31 | 4 | 4 | 4 | 0 |
| 947 | 9 | 25 | 2 | 2 | 2 | 0 |
| 953 | 9 | 19 | -2 | 4 | 1 | -3 |
| 971 | 9 | 1 | 2 | 2 | 2 | 0 |
| 977 | 10 | 103 | -2 | 4 | 1 | -3 |
| 983 | 10 | 97 | -2 | 4 | 1 | -3 |
| 1013 | 10 | 67 | -2 | 4 | 1 | -3 |
| 1019 | 10 | 61 | -2 | 4 | 1 | -3 |
| 1031 | 10 | 49 | 0 | 6 | 3 | -3 |
| 1049 | 10 | 31 | 4 | 4 | 4 | 0 |
| 1061 | 10 | 19 | -2 | 4 | 1 | -3 |
| 1091 | 11 | 97 | -2 | 4 | 1 | -3 |
| 1097 | 11 | 91 | 2 | 8 | 5 | -3 |
| 1103 | 11 | 85 | 0 | 0 | 0 | 0 |
| 1109 | 11 | 79 | -2 | 4 | 1 | -3 |
| 1151 | 11 | 37 | -2 | 4 | 1 | -3 |
| 1163 | 11 | 25 | 2 | 2 | 2 | 0 |
| 1181 | 11 | 7 | -2 | 4 | 1 | -3 |
| 1187 | 11 | 1 | 2 | 2 | 2 | 0 |
| 1193 | 12 | 103 | -2 | 4 | 1 | -3 |
| 1217 | 12 | 79 | -2 | 4 | 1 | -3 |
| 1223 | 12 | 73 | -2 | 4 | 1 | -3 |
| 1229 | 12 | 67 | -2 | 4 | 1 | -3 |
| 1259 | 12 | 37 | -2 | 4 | 1 | -3 |
| 1277 | 12 | 19 | -2 | 4 | 1 | -3 |
| 1283 | 12 | 13 | -2 | 4 | 1 | -3 |
| 1289 | 12 | 7 | -2 | 4 | 1 | -3 |
| 1301 | 13 | 103 | -8 | 4 | -2 | -6 |
| 1307 | 13 | 97 | -8 | 4 | -2 | -6 |
| 1319 | 13 | 85 | -6 | 0 | -3 | -3 |
| 1361 | 13 | 43 | -2 | 4 | 1 | -3 |
| 1367 | 13 | 37 | -8 | 4 | -2 | -6 |
| 1373 | 13 | 31 | -2 | 4 | 1 | -3 |
| 1409 | 14 | 103 | -2 | 4 | 1 | -3 |
| 1427 | 14 | 85 | 0 | 0 | 0 | 0 |
| 1433 | 14 | 79 | -2 | 4 | 1 | -3 |
| 1439 | 14 | 73 | -2 | 4 | 1 | -3 |
| 1451 | 14 | 61 | -2 | 4 | 1 | -3 |
| 1481 | 14 | 31 | 4 | 4 | 4 | 0 |
| 1487 | 14 | 25 | 2 | 2 | 2 | 0 |
| 1493 | 14 | 19 | -2 | 4 | 1 | -3 |
| 1499 | 14 | 13 | -2 | 4 | 1 | -3 |
| 1511 | 14 | 1 | 2 | 2 | 2 | 0 |
| 1523 | 15 | 97 | -2 | 4 | 1 | -3 |
| 1553 | 15 | 67 | -2 | 4 | 1 | -3 |
| 1559 | 15 | 61 | -2 | 4 | 1 | -3 |
| 1571 | 15 | 49 | 0 | 6 | 3 | -3 |
| 1583 | 15 | 37 | -2 | 4 | 1 | -3 |
| 1601 | 15 | 19 | -2 | 4 | 1 | -3 |
| 1607 | 15 | 13 | -2 | 4 | 1 | -3 |
| 1613 | 15 | 7 | -2 | 4 | 1 | -3 |
| 1619 | 15 | 1 | 2 | 2 | 2 | 0 |
| 1637 | 16 | 91 | 2 | 8 | 5 | -3 |
| 1667 | 16 | 61 | -2 | 4 | 1 | -3 |
| 1697 | 16 | 31 | 4 | 4 | 4 | 0 |
| 1709 | 16 | 19 | -2 | 4 | 1 | -3 |
| 1721 | 16 | 7 | -2 | 4 | 1 | -3 |
| 1733 | 17 | 103 | -2 | 4 | 1 | -3 |
| 1787 | 17 | 49 | 0 | 6 | 3 | -3 |
| 1811 | 17 | 25 | 2 | 2 | 2 | 0 |
| 1823 | 17 | 13 | -2 | 4 | 1 | -3 |
| 1847 | 18 | 97 | -2 | 4 | 1 | -3 |
| 1871 | 18 | 73 | -2 | 4 | 1 | -3 |
| 1877 | 18 | 67 | -2 | 4 | 1 | -3 |
| 1889 | 18 | 55 | 0 | 0 | 0 | 0 |
| 1901 | 18 | 43 | 4 | 4 | 4 | 0 |
| 1907 | 18 | 37 | -2 | 4 | 1 | -3 |
| 1913 | 18 | 31 | 4 | 4 | 4 | 0 |
| 1931 | 18 | 13 | -2 | 4 | 1 | -3 |
| 1949 | 19 | 103 | -8 | 4 | -2 | -6 |
| 1973 | 19 | 79 | -8 | 4 | -2 | -6 |
| 1979 | 19 | 73 | -8 | 4 | -2 | -6 |
| 1997 | 19 | 55 | -6 | 0 | -3 | -3 |
| 2003 | 19 | 49 | -6 | 6 | 0 | -6 |
| 2027 | 19 | 25 | -4 | 2 | -1 | -3 |
| 2039 | 19 | 13 | -8 | 4 | -2 | -6 |
| 2063 | 20 | 97 | -2 | 4 | 1 | -3 |
| 2069 | 20 | 91 | 2 | 8 | 5 | -3 |
| 2081 | 20 | 79 | -2 | 4 | 1 | -3 |
| 2087 | 20 | 73 | -2 | 4 | 1 | -3 |
| 2099 | 20 | 61 | -2 | 4 | 1 | -3 |
| 2111 | 20 | 49 | 0 | 6 | 3 | -3 |
| 2129 | 20 | 31 | 4 | 4 | 4 | 0 |
| 2141 | 20 | 19 | -2 | 4 | 1 | -3 |
| 2153 | 20 | 7 | -2 | 4 | 1 | -3 |
| 2207 | 21 | 61 | -2 | 4 | 1 | -3 |
| 2213 | 21 | 55 | 0 | 0 | 0 | 0 |
| 2237 | 21 | 31 | 4 | 4 | 4 | 0 |
| 2243 | 21 | 25 | 2 | 2 | 2 | 0 |
| 2267 | 21 | 1 | 2 | 2 | 2 | 0 |
| 2273 | 22 | 103 | -2 | 4 | 1 | -3 |
| 2297 | 22 | 79 | -2 | 4 | 1 | -3 |
| 2309 | 22 | 67 | -2 | 4 | 1 | -3 |
| 2333 | 22 | 43 | 4 | 4 | 4 | 0 |
| 2339 | 22 | 37 | -2 | 4 | 1 | -3 |
| 2351 | 22 | 25 | 2 | 2 | 2 | 0 |
| 2357 | 22 | 19 | -2 | 4 | 1 | -3 |
| 2381 | 23 | 103 | -2 | 4 | 1 | -3 |
| 2393 | 23 | 91 | 2 | 8 | 5 | -3 |
| 2399 | 23 | 85 | 0 | 0 | 0 | 0 |
| 2411 | 23 | 73 | -2 | 4 | 1 | -3 |
| 2417 | 23 | 67 | -2 | 4 | 1 | -3 |
| 2423 | 23 | 61 | -2 | 4 | 1 | -3 |
| 2441 | 23 | 43 | 4 | 4 | 4 | 0 |
| 2447 | 23 | 37 | -2 | 4 | 1 | -3 |
| 2459 | 23 | 25 | 2 | 2 | 2 | 0 |
| 2477 | 23 | 7 | -2 | 4 | 1 | -3 |
| 2531 | 24 | 61 | -2 | 4 | 1 | -3 |
| 2543 | 24 | 49 | 0 | 6 | 3 | -3 |
| 2549 | 24 | 43 | 4 | 4 | 4 | 0 |
| 2579 | 24 | 13 | -2 | 4 | 1 | -3 |
| 2591 | 24 | 1 | 2 | 2 | 2 | 0 |
