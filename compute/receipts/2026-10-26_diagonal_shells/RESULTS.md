VERDICT: negative

The verdict word is for the PRE-REGISTERED question (proposal.md P1; Tom, 2026-10-26: "is 5 at where they swap?" and "run it", with the orchestrator's conjecture, written before the run: c_jj = 0 for every j > 1, so the ι-fixed part of the edge θ_S − 6θ_η is the single leading shell (1,1) and everything else is swapped pairs): **it fails, exactly, at all 19 levels** (167, 1013, 5003, 20021 and one prime in each of the 15 other classes of p ≡ 2 mod 3 mod 108, so all 18 classes). c_jj ≠ 0 for j = 1, 7, 13, 19, 25, 31, 37, 43, 61, 67, 73, 79, 91, 97 (≤ 100) and c_jj = 0 for j = 4, 9, 16, 27, 28, 36, 49, 52, 63, 64, 76, 81, 100; the smallest counterexample is c₇₇ = −2σ₇(c₁₁), and the one counterexample derived before the run, c₂₅,₂₅ = σ₂₅(c₁₁) = 4√(p/108)cos(25πb/27), is never 0. **The closed form for the diagonal, c_jj = λ(j)·σ_j(c₁₁) with λ multiplicative, the frozen zero rule (exact on all 729 cells of the 27 × 27 square at the 16 held-out levels, 194 zeros each), the swap identities S (c_{25j,m} = c_{j,25m}) and G (c_{25j,25m} = σ₂₅(c_jm)) and the swap-ratio law (c_{m,1}/c_{1,m} = −2 or +1 by the cubic character of 2) are TEST**: exact in ℚ(ζ₅₄) from the lattice of `shell_lattice`, nothing fitted except the 14 values of λ and the 2-/3-adic part of the zero rule, which are read off and not derived. The word is not about those, and what was found is not what was registered.

## Verdict, as found (packaging summary; every item is a section of the agent's report below)
- **(1) The conjecture "c_jj = 0 for every j > 1": NEG (exact, 19 levels).** The diagonal j = m is the set of ι-fixed shells (ι: u ↦ 1/u, (j,m) ↔ (m,j)); it has 14 nonzero entries for j ≤ 100, all j prime to 6 with a_η-type nonvanishing (j = 49 is 0 because a_η(49) = a_η(7)² − 1 = 0), so the ι-fixed part of the edge has infinitely many shells, not one. The `front_law` reading that an ι-fixed edge has Im E ≡ 0 is unaffected: every diagonal shell is ι-fixed, so the whole diagonal feeds only Re E.
- **(2) The closed form of the diagonal: TEST (found after the run, exact at 19 levels, `diagclosed.log`).** c_jj = λ(j)·σ_j(c₁₁) = λ(j)·4√(p/108)·cos(πjb/27), b² ≡ −p (mod 27), b ≡ (p−1)/2 (mod 2); σ_j: ζ₅₄ ↦ ζ₅₄^j. λ(1) = 1, λ(ℓ) = −2 at the primes ℓ ≡ 1 mod 3 where 2 is not a cube (7, 13, 19, 37, 61, 67, 73, 79, 97), λ(ℓ) = +4 where it is (31, 43; = 2a_η(ℓ)), λ(25) = 1, λ(91) = 4 = λ(7)λ(13), λ(49) = 0. cos(πjb/27) ≠ 0 for j prime to 6. λ is fitted to these 14 values, not derived.
- **(3) Where the zeros come from (P2): PARTIAL, an exact identity.** With P_ab the pair sums and Q_k the sum over pairs with b − a ≡ k mod 3: Q₁ = Q₂ at every (j,m), so c_jm/√(p/108) = Q₀ − Q₁, and c_jm = 0 ⇔ Q₀ = Q₁ = Q₂ (checked at every zero at 19 levels): the shell is spread evenly over the three classes of Cl(ℤ[6ω]) ≅ ℤ/3, and 1 + ζ₃ + ζ₃² = 0 kills it. No zero comes from one pair's ξ-sum or from the gluing phase alone (all 194 zeros at 5003 have nonzero pair sums). At 172 of the 194 zeros the photon (trivial) row 3Q₀ is nonzero, so those zeros are specific to η; the other 22 are the row j = 27 with 9 ∤ m. The column law beyond 100 (pre-registered, met, 5003, m ≤ 1000): a column vanishes for every j or for none; for m prime to 6 exactly when a_η(m) = 0 (49, 169, 361, 637, 931; predicted 169, 361 zero, 961 nonzero: all met). The 2- and 3-adic part (columns with v₂ ≥ 4 or v₃ ≥ 4 vanish; the row j = 27 is η-zero for all m ≤ 1000) is read off, not derived.
- **(4) The zero rule (P3): TEST.** Frozen 13:30:06 after reading 167, 1013, 5003 only: for j, m ∈ V (the 27 values ≤ 100 of the three disc −108 forms), c_jm = 0 ⇔ (2|j and 2|m) or (9|j and 9|m) or j = 27 or m ∈ {16, 49, 64, 81}. Exact on all 729 cells at all 19 levels, 194 zeros each, so the zero map is level-independent (I5 of `shell_lattice` holds to j, m ≤ 100). It is asymmetric: the m side (the dual CM plane, the Poisson side) carries the Hecke law, the j side is the counting side. This supersedes the "unexplained" zeros of `shell_lattice` as a rule and a mechanism (FIX).
- **(5) 5 (P4): confirmed, with two identities derived before the run.** 5 is never a shell index (inert in ℚ(ω), prime to 108: 5 | Q(v) ⇒ 5 | v for a primitive disc −108 form, so a value divisible by 5 is 25·(a value)); (S) c_{25j,m} = c_{j,25m} and (G) c_{25j,25m} = σ₂₅(c_jm) are exact at 19 levels; c_{1,25} = c_{25,1} = σ₅(c₁₁) = 4√(p/108)cos(5πb/27), never 0 (over √(p/108): −2.3886 at 167, −3.9730 at 1013, −3.5745 at 5003); c₂₅,₂₅ = σ₂₅(c₁₁) ≠ 0.
- **(6) c₁₇ and c₇₁ against the measured edge (P5): TEST (PASS), nothing fitted.** Reading the measured g minus the three closed-form shells at each shell's own saddle u* = √7 or 1/√7: 5003, c₁₇ 24.099246596 against the lattice reading 24.099246597 (2.4e−11) and c₇₁ −44.777689935 against −44.777689934 (2.0e−12); 20021, 1.8e−7 and 3.5e−6 (the float floor of g − closed forms, which is 1e−8 of g there). Each reading minus the lattice coefficient equals the lattice's own contamination by the other shells (1.35332784 against 1.35332784 at 5003). c₁₇/√(p/108) = 3.34195 (5003), 2.38863 (20021); c₇₁ = −2c₁₇.
- **(7) The swap ratio (post hoc): TEST.** ρ(j,m) = c_{m,j}/c_{j,m} is rational and level-independent for 161 of the 213 swapped pairs j < m with both entries nonzero (the agent lists examples with 9 | m, where it is irrational and level-dependent). ρ(1,ℓ) = −2 when 2 is not a cube mod ℓ, +1 when it is (31, 43); ρ(1,4) = −1/2, ρ(1,25) = 1; multiplicative on these m (ρ(1,91) = 4). The ι-odd part of the pair, c_{1m} − c_{m1} = (1 − ρ)c_{1m}, vanishes exactly for m = 25 (by S) and for m = 31, 43; it feeds Im E(1+it) at frequency ½ log m. The cubic residue symbol of 2, which κ was not (`shell_lattice`), is what decides here whether a swapped pair is odd.
- **(8) Answer to "is 5 at where they swap?": yes, in this sense: 5 lives only on the swap's fixed locus.** 5 itself never appears; 25 crosses between the two sides at no cost (S); the pair (1,25)/(25,1) is ι-symmetric and feeds only Re E; the ι-fixed shell (25,25) = σ₂₅(c₁₁) is never 0 and is a counterexample to the empty diagonal. None of it involves √5: the coefficients stay in ℚ(ζ₂₇)⁺ and 25 acts through σ₅ ∈ Gal(ℚ(ζ₅₄)/ℚ).
- **(9) Lean this suggests (a candidate, not a node):** the `decide` certificate that 5 never divides a value of a primitive disc −108 form without dividing the vector, `(∀ x y : ZMod 5, x^2 + 27*y^2 = 0 → x = 0 ∧ y = 0) ∧ (∀ x y : ZMod 5, 4*x^2 + 2*x*y + 7*y^2 = 0 → x = 0 ∧ y = 0) ∧ (∀ x y : ZMod 5, 4*x^2 − 2*x*y + 7*y^2 = 0 → x = 0 ∧ y = 0)` (a `Certificates/` candidate; the agent's text, not compiled here); the swap identity S would need the half-Poisson set-up (`shell_lattice`'s Lean candidate), which does not exist. The diagonal closed form and the zero rule are measured laws, not candidates.

## Meaning for the hints (register entries in dag/plans/2026-10-26_hints_register.md; the agent's wording is in its report below)
- **H79 (the edge shells; UNTESTED beyond the leading shell)** gains a line: the ι-fixed part of the edge is the whole diagonal (14 shells ≤ 100), not (1,1); the clause "fixes (1,1)" stays true and was never exhaustive.
- **H81 (the general w_jm; UNTESTED)** gains a line: its "some entries vanish for reasons not understood (c₄₄, c₉₉, …; no entry with j and m both even; m = 16 and j = 27 never occur)" is answered by the frozen zero rule and the identity c_jm = √(p/108)(Q₀ − Q₁) (the 2-/3-adic part and λ are read off); the general w_jm is still not written down, so the status stays UNTESTED.
- **H82 (the balance Φ + E₊ = 0; UNTESTED)** gains a line: the third shell its companion run left unfitted (E₋ zeros at about 2.0 × 4X at 5003) is, at jm = 16, the single entry (16,1) with (1,16) = (4,4) = 0 — purely ι-odd; stated as a reading, not tested (no E₋ computed here).
- **H83 (new, UNTESTED):** the swap ratio c_{m,j}/c_{j,m} is −2 or +1 by the cubic residue symbol of 2 mod ℓ; 5 lives on the swap's fixed locus (c_{25j,m} = c_{j,25m}); c_jj = λ(j)σ_j(c₁₁) with λ multiplicative. TEST in the receipt; UNTESTED for the derivation of λ and of the 2-/3-adic zero rules.

## Packaging notes (not part of the agent's text)
- **Rerun at packaging.** The driver `compute/sage/diagonal_shells.sage` (the `shell_lattice` machinery at JM = 100 and a 12-item rule for what this run found) at p = 167, 1013, 5003 as asked and at the other 16 levels: `sl_<p>.json` is **byte-identical** to the agent's at all 19, the logs equal except for the time stamps and the added rule lines, and the rule prints `hold` at all 19 (`data/rerun_driver_<p>/`). Every other script of the agent was run in a work folder from those `sl_<p>.json` (`ds_p5.py` as a copy with two paths changed): every json, log and `tables.md` is **byte-identical** (`data/rerun_packaging.txt`, with the sha256). Nothing was left unrerun except `run_levels.sh` itself (the driver does its step).
- **Timing.** The agent's text says "wall time about 70 min, most of it reading and writing"; on the file times the run is 12 min from `proposal.md` (13:24:55) to `RESULTS.md` (13:37:18); the 19 builds ran 13:25:25 to 13:26:28 (user time 96 s in total, `time -p`). "About 2 min of CPU" agrees (builds 96 s, analysis scripts about 40 s at packaging).
- **The freeze.** `rule_frozen.md` (13:30:06) is later than the builds of the 16 other levels (13:25:31 – 13:26:28) and earlier than the first analysis of any of them (`ds_phaseB.sage`, first log 13:30:41); `ds_phaseA.sage` handles 167, 1013, 5003 only; `ds_mech.sage` 5003 only. That the other 16 tables were not looked at before the freeze is the agent's statement, consistent with the file times, not otherwise checkable.
- **The two script repairs** (the agent's report; the earlier logs were overwritten and are not kept): `ds_phaseA.sage` (first run 13:27:05, crashed in the JSON dump; serialiser added 13:27:44; rerun 13:27:49) and `ds_phaseB.sage` (first run 13:30:41, mechanism test required Q₀ ≠ 0, too strong; split 13:31:11; rerun 13:31:24). The packaged scripts are the repaired ones. See `compute/sage/diagonal_shells/README.md`.
- **"The conjecture" is the orchestrator's,** copied into `proposal.md` ("The conjecture (from the brief, written before the run)") before any computation (proposal 13:24:55, first build 13:25:25). The agent's own prior, in the same file, is that the conjecture would fail (shell_lattice's T4 at 5003 already listed c₇₇, c₁₃,₁₃, c₁₉,₁₉, c₂₅,₂₅ nonzero); P1 was pre-registered as written regardless.
- **What the driver adds to the agent's claims, and what it does not.** The 12 items check the diagonal set, λ (against the fitted table, plus its multiplicativity and the cubic character of 2 at the primes), the zero rule on the whole square, 5, S, G, the values at 25 and ρ(1,m) at one p. They do not re-derive λ, the 2-/3-adic rules or the column law beyond 100 (`ds_mcols.sage`, 5003 only), nor the pair-sum identity Q₁ = Q₂ (`ds_phaseB.sage`, byte-identical rerun).
- **The Hecke reading of the column law** (the ring class field is ℚ(ω, 2^{1/3}); three ideals of norm ℓ² in three classes; a_η(ℓ²) = a_η(ℓ)² − 1 = 0) is the agent's sketch ("a sketch rather than a proof"); the data are `mcols_5003.log`.
- **The report's "Not done"** (the 2-/3-adic zero rules not derived: they need the local Weil-representation computation at 2 and 3; λ matched to 14 values; the column law checked beyond 100 only at 5003; P5 one swapped pair at two levels; the D row not computed; no Lean) is copied into `RUN.md`.
- **Hook output in the agent's last paragraph.** The agent's session printed LOCK failures for 15 `Theorems/Thm_RH_Bessel_*` files not in `statements.lock`; they belong to other work in the main checkout and were not touched by this run or by the packaging.
- **Where things are.** json in `data/`: `sl_<p>.json` (19 levels, 115 KB each), `phaseA.json`, `phaseB.json`, `mech_5003.json`, `mcols_5003.json`, `p5.json`, `swapratio.json`, `diagclosed.json`; logs next to them and in `log.txt`; packaging: `rerun_driver_<p>/` (19), `rerun_packaging.txt`. Tables: the appendix and `tables.md`. Text: `proposal.md`, `rule_frozen.md`.

---

## The agent's report
(The agent's RESULTS.md, 2026-10-26 13:37 EDT, copied unchanged after this line, with its title and file pointers kept as written; its first paragraph, which begins with the word that the receipts index would otherwise read as the verdict, is quoted with a `>`; then its appendix tables, `tables.md`, unchanged.)

> VERDICT: FAIL as conjectured. The diagonal is not empty: c_jj ≠ 0 exactly for j coprime to 6 with a_η-type nonvanishing (j = 1, 7, 13, 19, 25, 31, 37, 43, 61, 67, 73, 79, 91, 97 ≤ 100), at all 19 levels covering the 18 classes mod 108. The exact zeros follow one frozen rule at every level. Each of them is a cancellation by the cubic weights ζ₃^{b−a} (class-blind shells). 5 is never an index, and 25 crosses the swap freely: c_{25j,m} = c_{j,25m}.

# exp_diagonal_shells — 2026-10-26

Folder: `/private/tmp/claude-501/-Users-tomblackburn-Developer-rh-lean/2508b358-1889-4c9f-96ac-75d5c781ca21/scratchpad/exp_diagonal_shells/`

- `proposal.md` was written before anything ran. `rule_frozen.md` was written after only 167, 1013 and 5003 had been looked at, and before
  any other level was analysed.
- Nothing under rh-lean/ or new-physics/ was modified, and nothing was copied into the repo.
- `sl_build.sage` was copied byte-for-byte from exp_shell_lattice, with no changes, and run here at JM = 100. Every new script reuses its
  enumerator `enum2` verbatim. The new tables agree exactly with shell_lattice's sl_<p>.json on their overlap (167 with j, m ≤ 100;
  1013, 5003 and 20021 with j, m ≤ their old JM).
- Compute: about 2 min of CPU at most 2 Sage workers (load 6.5–7 on 15 cores). Wall time was about 70 min, most of it reading and writing.
- Tom: "is 5 at where they swap?", then "run it".

## P1 — the diagonal: FAIL (exact, every level)

What was computed:
- c_jj exactly in ℚ(ζ₅₄), for all 27 diagonal values j ≤ 100 of primitive disc −108 forms.
- Levels: 167, 1013 and 5003; 15 more primes, the smallest p > 1013 in each remaining class mod 108 (1019, 1049, 1061, 1091, 1097,
  1103, 1109, 1151, 1163, 1181, 1187, 1193, 1283, 1361, 1889); and 20021. All 18 classes p ≡ 2 mod 3 (mod 108) are covered.
- At every level the four exact checks of sl_build print True: θ split = Sage θ, K part = 6θ_η, j integral, and the coset field is
  ℚ(ζ₅₄).

Result (tables.md T2):
- **c_jj ≠ 0 at all 19 levels** for j = 1, 7, 13, 19, 25, 31, 37, 43, 61, 67, 73, 79, 91, 97.
- **c_jj = 0 at all 19 levels** for j = 4, 9, 16, 27, 28, 36, 49, 52, 63, 64, 76, 81, 100.

Closed form, found after the run and exact at all 19 levels (`diagclosed.log`):

    c_jj = λ(j) · σ_j(c₁₁) = λ(j) · 4√(p/108) · cos(π j b/27),     b² ≡ −p (27), b ≡ (p−1)/2 (2),

- λ is multiplicative on the j seen.
- λ(ℓ) = −2 for primes ℓ ≡ 1 mod 3 where 2 is not a cube: 7, 13, 19, 37, 61, 67, 73, 79, 97.
- λ(ℓ) = +4 where 2 is a cube: 31, 43. So λ(ℓ) = 2a_η(ℓ) at these primes.
- λ(25) = 1, λ(91) = 4 = (−2)(−2), and λ(49) = 0 (a_η(49) = 0).
- cos(πjb/27) is never 0 for j prime to 6. So the ι-fixed part of the edge has infinitely many shells, not one.
- The smallest counterexample is c₇₇ = −2σ₇(c₁₁).
- The one predicted before the run is **c₂₅,₂₅ = σ₂₅(c₁₁) = 4√(p/108)cos(25πb/27)**, which can never be 0.

## P2 — which factor kills the zeros: PARTIAL (the location is an exact identity; the local reason is a tested law, not derived)

**Identity (exact, all 19 levels, `phaseB.log`).**
- Write P_ab(j,m) = Σ_{β:j} Σ_{ξ:m} e(ξ·c_ab(β)) for the pair sums, and Q_k = Σ_{b−a ≡ k (3)} P_ab.
- Then Q₁ = Q₂ at every (j,m), so

      c_jm/√(p/108) = Q₀ + ζ₃Q₁ + ζ₃²Q₂ = Q₀(j,m) − Q₁(j,m).

- **c_jm = 0 ⇔ Q₀ = Q₁ = Q₂.** The shell is equidistributed over the class difference b − a in Cl(ℤ[6ω]) ≅ ℤ/3. Equivalently, it is the
  1 + ζ₃ + ζ₃² = 0 of the η-row Fourier transform on the class group.
- No zero comes from a single pair's ξ-sum, nor from the gluing phase alone. All 194 zeros at 5003 have nonzero pair sums
  (`mech_5003.log`, class C).
- At 172 of the 194 zeros the photon (trivial) row is nonzero (= 3Q₀). So these zeros are η-specific: the cubic character does not see
  the shell.
- At the other 22, row j = 27 with 9 ∤ m, Q₀ = Q₁ = Q₂ = 0, so the photon row vanishes too.

So the answer to (a) is the third option: **the ζ₃^{b−a} weighting kills them**, not a character sum on ℤ/2 × ℤ/54 and not a gluing
orthogonality.

**The column law (pre-registered beyond 100, met; `mcols_5003.log`, m ≤ 1000 at 5003).**
- A column m vanishes for every j or for none.
- For m prime to 6 it vanishes **exactly when a_η(m) = 0**, i.e. when some prime ℓ ≡ 1 mod 3 at which 2 is not a cube has
  v_ℓ(m) ≡ 2 mod 3: 49, 169, 361, 637, 931.
- Pre-registered predictions, all met: 169 zero, 361 zero, 961 = 31² nonzero (2 ≡ 4³ mod 31).
- Reason, a sketch rather than a proof: the CM plane of L_ab is an ℤ[6ω]-ideal in class [a] − [b]. At such an ℓ, the three ideals of
  norm ℓ² lie in the three different ring classes (the ring class field is ℚ(ω, 2^{1/3})), so the m-side is class-blind. This is the
  Hecke relation a_η(ℓ²) = a_η(ℓ)² − 1 = 0.
- 2- and 3-adic part (read off, not derived):
  - columns with v₂(m) ≥ 4 or v₃(m) ≥ 4 vanish;
  - (v₂, v₃) ∈ {(0,0), (0,2), (0,3), (2,0), (2,2), (2,3)} survive.
- Row j = 27 is zero in the η row for every m ≤ 1000. Its photon row is nonzero exactly at 9 | m.
- "Both even" and "both divisible by 9": the even vectors of a disc −108 form are 2×(the disc −27 order, class number 1). The
  9-divisible ones are 3×(the disc −12 order, class number 1). When both sides are pushed into class-number-one sublattices the shell
  loses the class. This is a heuristic consistent with the table, not a proof: it does not say why one side is not enough.

## P3 — the zero table: PASS (rule frozen on 3 levels, exact on the other 16)

`rule_frozen.md`, written before the 16 other levels were read: on the square j, m ∈ {values ≤ 100}

    c_jm = 0  ⇔  (2|j and 2|m)  or  (9|j and 9|m)  or  j = 27  or  m ∈ {16, 49, 64, 81}.

- Exact on all 729 cells at all 19 levels, with 194 zeros each.
- The zero map is level-independent, as I5 requires. I5 itself was extended here to j, m ≤ 100: at every level the table is
  ε^{[j,m odd]}·σ_a(table(5003)), with one σ_a up to ±a (T1).
- Zeros with jm ≤ 100: (1,16), (1,49), (1,64), (1,81), (4,4), (4,16), (9,9), (16,4), (27,1). Full map in tables.md T3.
- The rule is asymmetric. The j side has no 49-, 16- or 64-zero rows, and the m side has no 27-zero column. The m side is the Poisson
  (character) side and carries the Hecke law; the j side is the counting side.

## P4 — 5: confirmed, with an identity

- **5 is never a shell index**: no j or m ≡ 0 mod 5 except multiples of 25, at all 19 levels. The reason: 5 is inert in ℚ(ω) and prime
  to 108, so 5 | Q(v) ⇒ 5 | v for every primitive disc −108 form.
- **Swap identity (S), derived before the run** (β = 5β′, c(5β′) = 5c(β′), ξ·5c = (5ξ)·c):

      c_{25j, m} = c_{j, 25m}    for all j, m.

  Exact at all 19 levels: c_{25,1} = c_{1,25}, c_{25,4} = c_{1,100}, c_{100,1} = c_{4,25}, c_{100,4} = c_{4,100}.
- **Galois identity (G)**: c_{25j,25m} = σ₂₅(c_jm). Exact at all 19 levels.
- **(1,25)/(25,1) are present, and equal**: c_{1,25} = c_{25,1} = 4√(p/108)cos(5πb/27) = σ₅(c₁₁), never 0.
  - Values over √(p/108): −2.3886 (167), −3.9730 (1013), −3.5745 (5003); all 19 levels in T5.
- (25,25) is a diagonal shell equal to σ₂₅(c₁₁) ≠ 0. (100,100) = σ₂₅(c₄₄) = 0.

## P5 — c₁₇, c₇₁ against the measured edge: PASS

Lattice prediction (exact, as floats):
- 5003: c₁₇/√(p/108) = 3.3419512457, c₇₁/√ = −6.6839024913.
- 20021: c₁₇/√ = 2.3886343668, c₇₁/√ = −4.7772687336.
- So c₇₁ = −2c₁₇ at both levels, the same ratio as T6's ρ(1,7) = −2.

Reading: the measured g (fl_common.g_edge on the cached rows), minus the three closed-form shells, times u*e^{X(ju*+m/u*)}, at
u* = √7 or 1/√7.

| p | shell | measured reading | lattice reading (same operator) | rel. diff | reading − c lattice | other-shell contamination predicted by the lattice |
|---|---|---|---|---|---|---|
| 5003 | c₁₇ | 24.099246596 | 24.099246597 | 2.4e−11 | 1.3533278425 | 1.3533278432 |
| 5003 | c₇₁ | −44.777689935 | −44.777689934 | 2.0e−12 | 0.7141475734 | 0.7141475736 |
| 20021 | c₁₇ | 32.706544168 | 32.706550105 | 1.8e−7 | 0.1842868569 | 0.1842943314 |
| 20021 | c₇₁ | −65.165032663 | −65.164805167 | 3.5e−6 | −0.1205180411 | −0.1202896150 |

The measured reading equals the lattice reading at the float floor of R = g − closed forms. That floor is about 1e−15·|g|/|R|, and R is
1e−3·g at 5003 and 1e−8·g at 20021. The gap between the reading and c₁₇ is exactly the lattice's own other-shell contamination, which
is (1,9) and up. Nothing was fitted.

## Further finding (post-hoc): the swap ratio is rational and depends on the cubic character

ρ(j,m) = c_{m,j}/c_{j,m} is rational and the same at all 19 levels for 161 of the 213 swapped pairs j < m (T6).

- For m prime to 6 it is multiplicative:
  - ρ(1,ℓ) = −2 when 2 is not a cube mod ℓ;
  - ρ(1,ℓ) = +1 when 2 is a cube (31, 43);
  - ρ(1,4) = −1/2 and ρ(1,25) = 1.
- With 9 | m the ratio is irrational and depends on the level.
- So the ι-odd part of the pair (1,m)/(m,1), c_{1m} − c_{m1} = (1 − ρ)c_{1m}, vanishes exactly for m = 25 (by S) and for m = 31, 43
  (where 2 is a cube).
- That ι-odd part feeds Im E(1+it) at frequency (1/2)log m. In this window the cubic residue symbol of 2 is what decides whether a
  swapped pair is odd. This is the place where the cubic residue symbol of H80's question shows up, where κ itself did not.

## Answer to "is 5 at where they swap?"

**Yes, in the precise sense that 5 lives only on the swap's fixed locus.**
- 5 itself is never a shell index. It is inert in ℚ(ω), so a norm divisible by 5 is 25·(a norm).
- 5² is the one factor that crosses the swap at no cost. The identity c_{25j,m} = c_{j,25m} (derived, exact at 19 levels) says that
  moving 25 from the J side to the dual-CM side, or back, changes nothing.
- So the pair (1,25)/(25,1) is ι-symmetric: c_{1,25} = c_{25,1} = 4√(p/108)cos(5πb/27) ≠ 0. It feeds only the ι-even channel (Re E),
  never the odd channel Im E.
- The ι-fixed shell (25,25) = σ₂₅(c₁₁) is never 0.
- That shell is also what refutes the conjecture "c_jj = 0 for j > 1": the diagonal is populated by every j prime to 6 with a_η-type
  nonvanishing, c_jj = λ(j)σ_j(c₁₁).
- 5 carries no golden ℚ(√5) here. The coefficients stay in ℚ(ζ₂₇)⁺, and 25 acts through the Galois element σ₅ ∈ Gal(ℚ(ζ₅₄)/ℚ).

## Lean statement this suggests (not a node; Tom decides)

The only clean, kernel-checkable piece is the "5 never a shell index" lemma, as a `decide` certificate:

    theorem five_inert_disc108 :
      (∀ x y : ZMod 5, x^2 + 27*y^2 = 0 → x = 0 ∧ y = 0) ∧
      (∀ x y : ZMod 5, 4*x^2 + 2*x*y + 7*y^2 = 0 → x = 0 ∧ y = 0) ∧
      (∀ x y : ZMod 5, 4*x^2 - 2*x*y + 7*y^2 = 0 → x = 0 ∧ y = 0)

It is the input to the swap identity S. S itself, c_{25j,m} = c_{j,25m}, is a statement about a lattice sum with a homomorphic glue
map, and would need the half-Poisson set-up (shell_lattice's Lean candidate), which does not exist yet. The diagonal closed form and the
zero rule are measured laws, not candidates.

## Not done, and why

- The 2-adic and 3-adic parts of the zero rule (v₂ ≥ 4, v₃ ≥ 4 columns; the j = 27 row; "both even", "both 9 |") were read off, not
  derived. The class-number-one heuristic does not explain why both sides are needed. Deriving them needs the local Weil-representation
  computation at 2 and 3, which did not fit in an hour.
- λ(j) in c_jj = λ(j)σ_j(c₁₁) is fitted to 14 values: rational, level-independent, and matching 2a_η(ℓ) at split primes. It is not
  derived.
- The column law was tested beyond 100 only at 5003 (j ≤ 27, m ≤ 1000). By I5 it holds at every level.
- P5 checks one swapped pair (c₁₇, c₇₁) at 2 levels.
- The photon row appears only as a by-product, 3Q₀. The D row was not computed.
- No Lean was written.

## Files (all in the folder above)

- Text: `proposal.md`, `rule_frozen.md`, `RESULTS.md`, `tables.md`.
- Scripts:
  - `sl_build.sage` (unchanged copy) and `run_levels.sh`;
  - `ds_phaseA.sage` (first three levels; first run crashed in the JSON dump, fixed with a serialiser, nothing else changed);
  - `ds_mech.sage`;
  - `ds_phaseB.sage` (its first run's mechanism test also required Q₀ ≠ 0, which was too strong: 22 zeros have Q₀ = 0. The test was
    split into "Q₀ = Q₁ = Q₂" plus a list of zeros with Q₀ = 0, and rerun);
  - `ds_lib.sage`, `ds_mcols.sage`, `ds_p5.py` (run with `sage -python`, which has numpy), `ds_swapratio.sage`, `ds_diagclosed.sage`,
    `ds_tables.sage`.
- Data:
  - `sl_<p>.json` for 19 levels (exact c_jm, j, m ≤ 100, and pair forms);
  - `phaseA.json`, `phaseB.json`, `mech_5003.json`, `mcols_5003.json`, `p5.json`, `swapratio.json`, `diagclosed.json`.
- Logs: `sl_build_<p>.log`, `phaseA.log`, `phaseB.log`, `mech_5003.log`, `mcols_5003.log`, `p5.log`, `swapratio.log`,
  `diagclosed.log`.

The session's post-Bash hook printed LOCK failures for 15 `Theorems/Thm_RH_Bessel_*` files that are not in statements.lock. They are in
the repository's working tree, from other work; this run did not create or touch them.

---

## Appendix: tables.md (the agent's, unchanged)

### T1. Levels (all 18 classes p = 2 mod 3, mod 108), exact checks of sl_build.sage at JM = 100, and the frozen rule

| p | p mod 108 | b (b^2 = -p mod 27, b = (p-1)/2 mod 2) | theta split = Sage theta (n <= 60) | K part = 6 theta_eta | j integral | zero rule exact (729 cells) | zeros | I5 (a, eps) vs 5003 |
|---|---|---|---|---|---|---|---|---|
| 167 | 59 | 7 | True | True | True | True | 194 | [[25, 1], [29, 1]] |
| 1013 | 41 | 16 | True | True | True | True | 194 | [[7, -1], [47, -1]] |
| 5003 | 35 | 17 | True | True | True | True | 194 | [[1, 1], [53, 1]] |
| 20021 | 41 | 16 | True | True | True | True | 194 | [[7, -1], [47, -1]] |
| 1019 | 47 | 13 | True | True | True | True | 194 | [[23, 1], [31, 1]] |
| 1049 | 77 | 2 | True | True | True | True | 194 | [[11, -1], [43, -1]] |
| 1061 | 89 | 10 | True | True | True | True | 194 | [[1, -1], [53, -1]] |
| 1091 | 11 | 23 | True | True | True | True | 194 | [[5, 1], [49, 1]] |
| 1097 | 17 | 8 | True | True | True | True | 194 | [[17, -1], [37, -1]] |
| 1103 | 23 | 25 | True | True | True | True | 194 | [[11, 1], [43, 1]] |
| 1109 | 29 | 22 | True | True | True | True | 194 | [[13, -1], [41, -1]] |
| 1151 | 71 | 19 | True | True | True | True | 194 | [[17, 1], [37, 1]] |
| 1163 | 83 | 5 | True | True | True | True | 194 | [[13, 1], [41, 1]] |
| 1181 | 101 | 14 | True | True | True | True | 194 | [[23, -1], [31, -1]] |
| 1187 | 107 | 1 | True | True | True | True | 194 | [[19, 1], [35, 1]] |
| 1193 | 5 | 20 | True | True | True | True | 194 | [[25, -1], [29, -1]] |
| 1283 | 95 | 11 | True | True | True | True | 194 | [[7, 1], [47, 1]] |
| 1361 | 65 | 4 | True | True | True | True | 194 | [[5, -1], [49, -1]] |
| 1889 | 53 | 26 | True | True | True | True | 194 | [[19, -1], [35, -1]] |

### T2. P1: the diagonal c_jj / sqrt(p/108), exact, every diagonal value j <= 100 (0 = exactly zero)

| j | 167 exact | 1013 exact | 5003 exact | float at 167 | 1013 | 5003 | 20021 | nonzero at all 19 levels |
|---|---|---|---|---|---|---|---|---|
| 1 | -2*zeta54^11 + 2*zeta54^7 + 2*zeta54^2 | 2*zeta54^16 - 2*zeta54^11 | 2*zeta54^17 - 2*zeta54^10 | 2.744967 | -1.147213 | -1.584319 | -1.147213 | True |
| 4 | 0 | 0 | 0 | 0.000000 | 0.000000 | 0.000000 | 0.000000 | zero at all 19 |
| 7 | 4*zeta54^13 - 4*zeta54^5 - 4*zeta54^4 | 4*zeta54^14 - 4*zeta54^5 - 4*zeta54^4 | 4*zeta54^16 - 4*zeta54^11 | -6.683902 | -7.149061 | -2.294426 | -7.149061 | True |
| 9 | 0 | 0 | 0 | 0.000000 | 0.000000 | 0.000000 | 0.000000 | zero at all 19 |
| 13 | -4*zeta54^17 + 4*zeta54^10 | 4*zeta54^10 - 4*zeta54^8 - 4*zeta54 | 4*zeta54^13 - 4*zeta54^5 - 4*zeta54^4 | 3.168638 | -4.777269 | -6.683902 | -4.777269 | True |
| 16 | 0 | 0 | 0 | 0.000000 | 0.000000 | 0.000000 | 0.000000 | zero at all 19 |
| 19 | -4*zeta54^16 + 4*zeta54^7 + 4*zeta54^2 | -4*zeta54^11 + 4*zeta54^7 + 4*zeta54^2 | 4*zeta54^17 - 4*zeta54^8 - 4*zeta54 | 7.784359 | 5.489933 | -7.945907 | 5.489933 | True |
| 25 | -2*zeta54^14 + 2*zeta54^13 | 2*zeta54^13 - 2*zeta54^5 - 2*zeta54^4 | -2*zeta54^11 + 2*zeta54^7 + 2*zeta54^2 | 0.232579 | -3.341951 | 2.744967 | -3.341951 | True |
| 27 | 0 | 0 | 0 | 0.000000 | 0.000000 | 0.000000 | 0.000000 | zero at all 19 |
| 28 | 0 | 0 | 0 | 0.000000 | 0.000000 | 0.000000 | 0.000000 | zero at all 19 |
| 31 | -8*zeta54^17 + 8*zeta54^8 + 8*zeta54 | -8*zeta54^17 + 8*zeta54^10 | -8*zeta54^14 + 8*zeta54^13 | 15.891814 | 6.337276 | 0.930317 | 6.337276 | True |
| 36 | 0 | 0 | 0 | 0.000000 | 0.000000 | 0.000000 | 0.000000 | zero at all 19 |
| 37 | 4*zeta54^16 - 4*zeta54^11 | 4*zeta54^16 - 4*zeta54^7 - 4*zeta54^2 | -4*zeta54^10 + 4*zeta54^8 + 4*zeta54 | -2.294426 | -7.784359 | 4.777269 | -7.784359 | True |
| 43 | 8*zeta54^14 - 8*zeta54^5 - 8*zeta54^4 | 8*zeta54^14 - 8*zeta54^13 | 8*zeta54^16 - 8*zeta54^7 - 8*zeta54^2 | -14.298122 | -0.930317 | -15.568718 | -0.930317 | True |
| 49 | 0 | 0 | 0 | 0.000000 | 0.000000 | 0.000000 | 0.000000 | zero at all 19 |
| 52 | 0 | 0 | 0 | 0.000000 | 0.000000 | 0.000000 | 0.000000 | zero at all 19 |
| 61 | 4*zeta54^13 - 4*zeta54^5 - 4*zeta54^4 | 4*zeta54^14 - 4*zeta54^5 - 4*zeta54^4 | 4*zeta54^16 - 4*zeta54^11 | -6.683902 | -7.149061 | -2.294426 | -7.149061 | True |
| 63 | 0 | 0 | 0 | 0.000000 | 0.000000 | 0.000000 | 0.000000 | zero at all 19 |
| 64 | 0 | 0 | 0 | 0.000000 | 0.000000 | 0.000000 | 0.000000 | zero at all 19 |
| 67 | -4*zeta54^17 + 4*zeta54^10 | 4*zeta54^10 - 4*zeta54^8 - 4*zeta54 | 4*zeta54^13 - 4*zeta54^5 - 4*zeta54^4 | 3.168638 | -4.777269 | -6.683902 | -4.777269 | True |
| 73 | -4*zeta54^16 + 4*zeta54^7 + 4*zeta54^2 | -4*zeta54^11 + 4*zeta54^7 + 4*zeta54^2 | 4*zeta54^17 - 4*zeta54^8 - 4*zeta54 | 7.784359 | 5.489933 | -7.945907 | 5.489933 | True |
| 76 | 0 | 0 | 0 | 0.000000 | 0.000000 | 0.000000 | 0.000000 | zero at all 19 |
| 79 | 4*zeta54^14 - 4*zeta54^13 | -4*zeta54^13 + 4*zeta54^5 + 4*zeta54^4 | 4*zeta54^11 - 4*zeta54^7 - 4*zeta54^2 | -0.465159 | 6.683902 | -5.489933 | 6.683902 | True |
| 81 | 0 | 0 | 0 | 0.000000 | 0.000000 | 0.000000 | 0.000000 | zero at all 19 |
| 91 | -8*zeta54^16 + 8*zeta54^11 | -8*zeta54^16 + 8*zeta54^7 + 8*zeta54^2 | 8*zeta54^10 - 8*zeta54^8 - 8*zeta54 | 4.588852 | 15.568718 | -9.554537 | 15.568718 | True |
| 97 | -4*zeta54^14 + 4*zeta54^5 + 4*zeta54^4 | -4*zeta54^14 + 4*zeta54^13 | -4*zeta54^16 + 4*zeta54^7 + 4*zeta54^2 | 7.149061 | 0.465159 | 7.784359 | 0.465159 | True |
| 100 | 0 | 0 | 0 | 0.000000 | 0.000000 | 0.000000 | 0.000000 | zero at all 19 |

### T3. P3: zero map on j, m <= 100 (rows j = J-plane norm in units p/108, columns m = dual CM norm). '.' = exactly 0, '#' = nonzero. Identical at all 19 levels.

```
        1   4   7   9  13  16  19  25  27  28  31  36  37  43  49  52  61  63  64  67  73  76  79  81  91  97 100
   1    #   #   #   #   #   .   #   #   #   #   #   #   #   #   .   #   #   #   .   #   #   #   #   .   #   #   #
   4    #   .   #   #   #   .   #   #   #   .   #   .   #   #   .   .   #   #   .   #   #   .   #   .   #   #   .
   7    #   #   #   #   #   .   #   #   #   #   #   #   #   #   .   #   #   #   .   #   #   #   #   .   #   #   #
   9    #   #   #   .   #   .   #   #   .   #   #   .   #   #   .   #   #   .   .   #   #   #   #   .   #   #   #
  13    #   #   #   #   #   .   #   #   #   #   #   #   #   #   .   #   #   #   .   #   #   #   #   .   #   #   #
  16    #   .   #   #   #   .   #   #   #   .   #   .   #   #   .   .   #   #   .   #   #   .   #   .   #   #   .
  19    #   #   #   #   #   .   #   #   #   #   #   #   #   #   .   #   #   #   .   #   #   #   #   .   #   #   #
  25    #   #   #   #   #   .   #   #   #   #   #   #   #   #   .   #   #   #   .   #   #   #   #   .   #   #   #
  27    .   .   .   .   .   .   .   .   .   .   .   .   .   .   .   .   .   .   .   .   .   .   .   .   .   .   .
  28    #   .   #   #   #   .   #   #   #   .   #   .   #   #   .   .   #   #   .   #   #   .   #   .   #   #   .
  31    #   #   #   #   #   .   #   #   #   #   #   #   #   #   .   #   #   #   .   #   #   #   #   .   #   #   #
  36    #   .   #   .   #   .   #   #   .   .   #   .   #   #   .   .   #   .   .   #   #   .   #   .   #   #   .
  37    #   #   #   #   #   .   #   #   #   #   #   #   #   #   .   #   #   #   .   #   #   #   #   .   #   #   #
  43    #   #   #   #   #   .   #   #   #   #   #   #   #   #   .   #   #   #   .   #   #   #   #   .   #   #   #
  49    #   #   #   #   #   .   #   #   #   #   #   #   #   #   .   #   #   #   .   #   #   #   #   .   #   #   #
  52    #   .   #   #   #   .   #   #   #   .   #   .   #   #   .   .   #   #   .   #   #   .   #   .   #   #   .
  61    #   #   #   #   #   .   #   #   #   #   #   #   #   #   .   #   #   #   .   #   #   #   #   .   #   #   #
  63    #   #   #   .   #   .   #   #   .   #   #   .   #   #   .   #   #   .   .   #   #   #   #   .   #   #   #
  64    #   .   #   #   #   .   #   #   #   .   #   .   #   #   .   .   #   #   .   #   #   .   #   .   #   #   .
  67    #   #   #   #   #   .   #   #   #   #   #   #   #   #   .   #   #   #   .   #   #   #   #   .   #   #   #
  73    #   #   #   #   #   .   #   #   #   #   #   #   #   #   .   #   #   #   .   #   #   #   #   .   #   #   #
  76    #   .   #   #   #   .   #   #   #   .   #   .   #   #   .   .   #   #   .   #   #   .   #   .   #   #   .
  79    #   #   #   #   #   .   #   #   #   #   #   #   #   #   .   #   #   #   .   #   #   #   #   .   #   #   #
  81    #   #   #   .   #   .   #   #   .   #   #   .   #   #   .   #   #   .   .   #   #   #   #   .   #   #   #
  91    #   #   #   #   #   .   #   #   #   #   #   #   #   #   .   #   #   #   .   #   #   #   #   .   #   #   #
  97    #   #   #   #   #   .   #   #   #   #   #   #   #   #   .   #   #   #   .   #   #   #   #   .   #   #   #
 100    #   .   #   #   #   .   #   #   #   .   #   .   #   #   .   .   #   #   .   #   #   .   #   .   #   #   .
```
Rule (frozen after 167, 1013, 5003; exact at the 16 other levels): c_jm = 0 <=> (2|j and 2|m) or (9|j and 9|m) or j = 27 or m in {16, 49, 64, 81}.
Zeros with jm <= 100: (1,16), (1,49), (1,64), (1,81), (4,4), (4,16), (9,9), (16,4), (27,1).

### T4. Columns m <= 1000 at 5003 (j in {1, 7, 13, 19, 25}): the column vanishes for every such j, or for none

- zero columns: [16, 49, 64, 81, 112, 144, 169, 196, 208, 243, 256, 304, 324, 361, 400, 432, 441, 448, 496, 567, 576, 592, 637, 676, 688, 729, 784, 832, 931, 972, 976]
- coprime to 6: zero columns [49, 169, 361, 637, 931] = Hecke prediction [49, 169, 361, 637, 931] (some split l with 2 not a cube mod l has v_l(m) = 2 mod 3, i.e. a_eta(m) = 0); pre-registered: 169, 361 zero, 961 nonzero: met.
- 2- and 3-adic part: a column with v2(m) >= 4 or v3(m) >= 4 is zero; (v2, v3) in {(0,0), (0,2), (0,3), (2,0), (2,2), (2,3)} with a_eta-nonzero coprime part is nonzero.
- row j = 27: eta row zero for every m <= 1000; photon row (all nine weights 1) nonzero exactly at 9 | m.

### T5. P4: 5 and 25 (exact, all 19 levels)

| p | b | c_{1,25} = c_{25,1} (exact) | /sqrt(p/108) | = 4cos(5 pi b/27) | c_{25,25}/sqrt = 4cos(25 pi b/27) | S: c_{25j,m} = c_{j,25m} | G: c_{25j,25m} = sigma_25(c_jm) | 5 | index |
|---|---|---|---|---|---|---|---|---|
| 167 | 7 | 2*zeta54^10 - 2*zeta54^8 - 2*zeta54 | -2.3886343668 | True | 0.2325793156 | True | True | never |
| 1013 | 16 | 2*zeta54^17 - 2*zeta54^8 - 2*zeta54 | -3.9729534310 | True | -3.3419512457 | True | True | never |
| 5003 | 17 | 2*zeta54^14 - 2*zeta54^5 - 2*zeta54^4 | -3.5745305613 | True | 2.7449665515 | True | True | never |
| 20021 | 16 | 2*zeta54^17 - 2*zeta54^8 - 2*zeta54 | -3.9729534310 | True | -3.3419512457 | True | True | never |
| 1019 | 13 | -2*zeta54^16 + 2*zeta54^11 | 1.1472129308 | True | 3.9729534310 | True | True | never |
| 1049 | 2 | -2*zeta54^17 + 2*zeta54^10 | 1.5843190642 | True | 3.5745305613 | True | True | never |
| 1061 | 10 | -2*zeta54^14 + 2*zeta54^5 + 2*zeta54^4 | 3.5745305613 | True | -2.7449665515 | True | True | never |
| 1091 | 23 | -2*zeta54^11 + 2*zeta54^7 + 2*zeta54^2 | 2.7449665515 | True | -2.3886343668 | True | True | never |
| 1097 | 8 | 2*zeta54^14 - 2*zeta54^13 | -0.2325793156 | True | -1.1472129308 | True | True | never |
| 1103 | 25 | 2*zeta54^17 - 2*zeta54^10 | -1.5843190642 | True | -3.5745305613 | True | True | never |
| 1109 | 22 | -2*zeta54^16 + 2*zeta54^7 + 2*zeta54^2 | 3.8921794823 | True | 1.5843190642 | True | True | never |
| 1151 | 19 | -2*zeta54^14 + 2*zeta54^13 | 0.2325793156 | True | 1.1472129308 | True | True | never |
| 1163 | 5 | 2*zeta54^16 - 2*zeta54^7 - 2*zeta54^2 | -3.8921794823 | True | -1.5843190642 | True | True | never |
| 1181 | 14 | 2*zeta54^16 - 2*zeta54^11 | -1.1472129308 | True | -3.9729534310 | True | True | never |
| 1187 | 1 | -2*zeta54^13 + 2*zeta54^5 + 2*zeta54^4 | 3.3419512457 | True | -3.8921794823 | True | True | never |
| 1193 | 20 | -2*zeta54^10 + 2*zeta54^8 + 2*zeta54 | 2.3886343668 | True | -0.2325793156 | True | True | never |
| 1283 | 11 | -2*zeta54^17 + 2*zeta54^8 + 2*zeta54 | 3.9729534310 | True | 3.3419512457 | True | True | never |
| 1361 | 4 | 2*zeta54^11 - 2*zeta54^7 - 2*zeta54^2 | -2.7449665515 | True | 2.3886343668 | True | True | never |
| 1889 | 26 | 2*zeta54^13 - 2*zeta54^5 - 2*zeta54^4 | -3.3419512457 | True | 3.8921794823 | True | True | never |

### T6. Swap ratio rho(1, m) = c_{m,1}/c_{1,m}, rational and the same at all 19 levels (post-hoc)

| m | 4 | 7 | 13 | 19 | 25 | 28 | 31 | 37 | 43 | 52 | 61 | 67 | 73 | 76 | 79 | 91 | 97 | 100 |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| rho | -1/2 | -2 | -2 | -2 | 1 | 1 | 1 | -2 | 1 | 1 | -2 | -2 | -2 | 1 | -2 | 4 | -2 | -1/2 |
For a prime l = 1 mod 3: rho = -2 when 2 is not a cube mod l (7, 13, 19, 37, 61, 67, 73, 79, 97), rho = 1 when it is (31, 43); rho(4) = -1/2, rho(25) = 1; multiplicative on these m. With 9 | m the ratio is irrational and level-dependent. 161 of 213 nonzero swapped pairs j < m have a rational level-independent ratio; values seen: -1/8, -1/2, -2, -8, 1, 1/4, 4.

### T7. P5: c17, c71 from the lattice against the measured edge at the shell's saddle u* (no fit)

| p | shell | u* | c lattice | c/sqrt(p/108) | reading of measured g | same reading of lattice g | rel. diff | reading - c lattice | other-shell contamination (lattice) |
|---|---|---|---|---|---|---|---|---|---|
| 5003 | c17 | 2.645751 | 22.7459187540 | 3.3419512457 | 24.0992465965 | 24.0992465971 | 2.4e-11 | 1.3533278425 | 1.3533278432 |
| 5003 | c71 | 0.377964 | -45.4918375080 | -6.6839024913 | -44.7776899345 | -44.7776899344 | 2.0e-12 | 0.7141475734 | 0.7141475736 |
| 20021 | c17 | 2.645751 | 32.5222573107 | 2.3886343668 | 32.7065441676 | 32.7065501054 | 1.8e-07 | 0.1842868569 | 0.1842943314 |
| 20021 | c71 | 0.377964 | -65.0445146214 | -4.7772687336 | -65.1650326626 | -65.1648051674 | 3.5e-06 | -0.1205180411 | -0.1202896150 |
