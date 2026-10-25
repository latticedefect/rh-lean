# Thesis-fix flags raised while preparing the Turok write-up (for Tom; nothing applied)

*Additive list. Each item: where, what the text says, what the receipt or the arithmetic says, suggested fix.
Started 2026-09-03. Cross-check `scratch/_global/retractions.md` before acting.*

1. **Ch4 §4.5.6 pt 4, last clause (`04_substrate/chapter.md:3278`)** — κ read as the Galois swap. κ = sign(S)
   is a function of S; the Galois swap `√5 → −√5` relabels the golden pair; not the same map. (August flag.)
2. **`04_substrate/sage/49_atkin_lehner_class_number_and_golden.sage`** — docstring header reads "46_". (August.)
3. **Ch12 §12.4.1 `:1379–1395`, eq. `trace-split-under-W`** — says `Tr(T₂|W=+1) = +6, Tr(T₂|W=−1) = −2` and
   derives `1/σ₁ = 1/(2|Tr₋|)`. Notebook 05 (same W construction as the thesis receipts): `(+5, −1)`;
   `Tr₋ = 1/φ − φ = −1` exactly. The `+6` is `tr(W·T₂)`. The 1/4 derivation does not survive.
4. **Ch12 §12.1.3b `:511–515`, eq. `tower-trace-chord-30`** — "`Σ_p Tr(T₂|W=+1) = 6 + 5 + 6 + 13 = 30`": the
   four numbers are `tr(W_p T₂)`; the true `Tr₊` are `5, 3, 4, 8` (sum 20). Relabel as `Σ tr(W_p T₂) = 30`.
5. **`experiments/sage/ch12_cosmology/entropy_from_time_mirror.sage:241–267`** — prints `tr(W T₂)` under the
   label `Tr(T₂|W=+1)`; root cause of 3–4. Same check for `trace_split_cross_level.sage`.
6. **Ch5 §5.2.3 `:530–548`** — "the supersingular j-spectrum at level 167 contains the canonical CM attractor
   points": true for the ten class-number-one discriminants with `(D/167) = −1`; false for `D = −43, −67, −163`
   (`j mod 167 = 107, 121, 60`, all ordinary; 167 splits). Add the Kronecker column; restrict the sentence.
   (`Turok Correspondance/notebooks/03_cm_cosmologies_at_167.sage`.)
7. **Ch12 §12.5.1 `:1694` vs `:1782`** — cites `r = 25/729 = 0.034` and lists BFT's "no primordial tensor
   perturbations" among the overlapping predictions. Choose one.
8. **Ch11 §11.6.8e `:1603–1610`** — "`[W, H²] = 0` (W the Atkin–Lehner real structure) decouples the ghost":
   §11.2.6 proves the decoupling with `J = sign(S)`; W commutes with `H²` by Hecke commutativity, which is a
   different statement. Replace W by J there (and in §11.6.8c pt 6 "the real structure `J = W`" — say which).
9. **Ch12 §12.1.5 `:672–676`, Ch11 §11.2.5 `:287–288`** — "Krein index `n₊ − n₋ = 1` IS the number of time
   dimensions": §11.6.8b `:1445–1455` withdraws this (index `[1, 3, 1, 1, 1, 1]` across `q`, "not a clock").
   Propagate the withdrawal or mark the `q = 2` special case in both places.
10. **Ch12 §12.1.4 `:631–633`** — "Boyle–Mygdalas 2026 … (Chapter 13)": Ch13 has one sentence
    (`13_…/chapter.md:4608–4610`), no section. Point to Ch4 §4.5.4 instead.
11. **Ch4 §4.5.6 `:3050–3057`** — `λ₀ = 1.17628 ≈ φ^{1/3} = 1.17399` (0.20%) is a near miss; notebook 04 derives
    `λ₀` exactly as the Perron root of Lehmer's polynomial from the `E₁₀ = T_{2,3,7}` Cartan matrix. Suggest
    stating the exact origin and dropping the `φ^{1/3}` reading, or marking it as such.
12. **`04_substrate/chapter.md:430–459`** — the cosmohedron paper (Ardila-Mantilla, Arkani-Hamed, Figueiredo,
    Vazão, arXiv:2603.03425) is cited by name with no `@article` entry in `bibliography/refs.bib` (a READ note
    exists at `Refs/_inbox/2603.03425_READ.md`). Add the bib entry.
13. **`05_brandt_hamiltonian/chapter.md:2596`** — "developed as background in Chapter 2 §2.5": the primon-gas
    background is Ch2 **§2.10** (`02_…/chapter.md:846`, subsection at `:930`). Fix the pointer.
14. **`04_substrate/chapter.md:1110`** — the surgery table writes "core {1,…,14}" (reads as 14 vertices); the core
    is the 12-vertex set `{1,…,10, 13, 14}` (§4.6.6 `:3936`). Typo-level.
15. **`05_brandt_hamiltonian/chapter.md:2211`, `07_mass_spectrum/chapter.md:868`** — both cite "§5.4.7
    (vacuum-resonance recursion)"; no such header exists in Ch5 (headers stop at §5.4.6); the content sits inline at
    `07_…:867–886`. Dangling cross-reference.
16. **`det B₂(263)`** is never stated in any chapter (167, 197, 349 are). Compute and add, or drop the row.
17. **`scratch/_global/retractions.md`** has no entry for the `φⁿ · m_e` quark toy reading; the prohibition lives only
    in `notes/turok_send/README.md:121`. Add a registry entry (R-new) so the rule is formal.
18. **`bibliography/refs.bib`** — no entries for Baez 2002 (octonions; cited by name in `fresh_derivation/20_lattice_geometry/20_branching_rules.md:44`), Adams (E₈ lectures), Bourbaki. Add if the write-up's §6b is to cite them by key.
19. **Ch4 §4.5.4 `:3050–3057`** — the earlier T16 audit (`thesis/chapters/ch1_vacuum_part1.md:1297–1298`; receipt `fresh_derivation/50_hy_bridge/64_T16_boyle_bianchi.sage`) established by PSLQ that λ₀, φ, 1 have no ℤ-linear relation below 10⁶ and called them "algebraically independent"; the current chapter dropped that sentence and asserts "the Salem number IS the per-colour golden fold". Restore the audit's sentence (see flag 11).
20. **`bibliography/refs.bib`** — no entries for Laporta 2017, Laporta–Remiddi 1996, Petermann 1957, Sommerfield, Kinoshita, Aoyama–Hayakawa–Kinoshita–Nio (2012/2015/2019), Volkov 2019/2024, Breit 1928, Friedan 1985, Stelle 1977, Fradkin–Tseytlin, Riegert, Nicolis–Rattazzi–Trincherini (Galileon), Kazakov–Migdal, Holdom 2408.04089, nor for Turok's own 2302.00344, 2607.00096, 2608.12210 — all cited in prose only. Add before any of §9.5 or the Turok engagement is cited by key.
21. **`fresh_derivation/120_external_validation/{01_laporta_remiddi_1996, 03_laporta_2017_c4, 04_volkov_2024_c5, 05_aoyama_2012}`** — every README/notes/.sage file is 0 bytes (created 2026-04-10, never filled); the only worked folder is `13_boyle_turok_vaibhav_2025`. The C₃/C₄/C₅ comparisons in Ch9 §9.5 rest on `fresh_start/58, 61, 63–65, 69` and `fresh_derivation/220_continuum_derivative/151–152`, not on these validation folders. Fill or delete.
22. **Ch9 §9.5.7 `:1220–1221`** — "excludes Aoyama 2012 (C₅ = 9.16) at 42.8σ" compares against AHKN's superseded 2012 value; Volkov 2024 (arXiv:2404.00649, PRD 110 (2024) 036001) gives the complete `A₁^{(10)} = 5.891(61)` and states a 5σ discrepancy with AHKN's *current* value. Restate as: ours (`5.74`) is 2.5σ from Volkov and on Volkov's side of the Volkov–AHKN discrepancy; quote AHKN's current number, not 2012's.
9b. **Ch11 §11.2.4 `:206–219`** — same withdrawn reading as flag 9 ("the Krein index … is the one time dimension it
    represents"; "out-dimensions the ghost by exactly the one Ward-protected time direction"); mark as the `q = 2`
    special case per §11.6.8b.
9c. **`11_qm_brandt_arithmetic/gr_derivation.md:35–37`** (2026-06-29 status sheet) — "Krein signature (8,7), index +1 =
    one time direction = (1,3)"; predates the §11.6.8b withdrawal (index `[1, 3, 1, 1, 1, 1]` across `q`). Mark as the
    `q = 2` special case; also note the sheet's `r = 0.90` vs the chapter's `0.96/0.99` (different cell selections).
23. **Ch15 §15.10.10c `:2242–2247`** — "Steps 1–6 and 9 are theorem-grade … No identification-grade links remain in
    the mathematical core" (the Yang–Mills closure chain incl. "Boyle–Mygdalas Lorentzian extension → (3+1)D
    Minkowski [theorem]"). `15_self_energy_synthesis/paper/status.md` (the authority per Tom, 2026-08-30) has the
    constructive continuum limit OPEN. The Turok note follows `status.md`; the chapter's sentence should be
    reconciled with it. Also the "48+ observables" sentence at `:2201` is a README never-item for external use.
24. **Ch8 §8.1.5 `:257–266`** — "Under the C₃ stabilizer of [111], the 12-dimensional nearest-neighbour space
    decomposes as `Z_A = 12 = 8 + 3 + 1`": as a representation of `C₃` the permutation module on the twelve FCC
    neighbours has character `(12, 0, 0)`, i.e. `4·(trivial) + 4·(2-dim)` over ℝ (notebook 28); `8 + 3 + 1` is not
    its `C₃`-decomposition. The Lean file certifies only `8 + 3 + 1 = 12`. Restate as a grouping (`[111]`-components
    `3 + 6 + 3`; one 120° triple; the singlet as the projected degree of freedom) and mark **[I]**, or derive the
    split from a different group action and say which.
25. **Ch6 §6.4.4 `:743–756`** — "the first 5 digits of this CODATA-derived δ match the framework's forced digits":
    CODATA 2018's uncertainty `2.1e−8` in `α⁻¹` is 70 units of the *fourth* base-240 digit (`240⁻⁴ = 3.0e−10`), so
    CODATA tests three digits; the fourth and fifth agree only because the central value is used beyond its
    uncertainty (notebook 26). Restate as "three tested, five predicted".
26. **Ch7 §7.3.1 `:831–839`** — the table `n = 0, 144/13, 305/18` reads as if `m = m_e φⁿ` with those exponents
    gives the masses; it gives the muon to 0.13% and the tau to 0.012% (notebook 27). The ppm-level values in §7.8
    come from the level-polynomial machinery with digit inputs; say so at the table.
27. **Ch8 §8.3.4 `:932` vs Ch10 §10.4 `:1020–1021`** — Ch8: "the derivatives `∂_μ` and gauge connection `A_μ` remain
    the open construction"; Ch10: "The gauge potential `A_μ` is the `[111]`-colour-cycling connection … *[identification]*".
    One says open, the other identification-grade. Say which. (Ch10 §10.9's own list has `open:taylor-coefficients-
    full-lagrangian` and `open:gamma-eff-122`; the note follows Ch8 + §10.9.)
28. **Ch7 §7.7 `:3751`** — the earlier hand-matched `φⁿ` quark values are described as "now outputs of the backbone +
    digit system" without the words withdrawn/superseded, and `retractions.md` has no quark entry (flag 17 again);
    the README rule "never `φⁿ × m_e`" should be a registry entry and a sentence at `:3751`.
29. **`07_mass_spectrum/SPECTRUM_DERIVATION.md`** — four quark routes coexist (backbone + digits §"Light quarks";
    Freudenthal tower §"Heavy quarks"; φ-power orbits §"Quarks as Kerr orbital modes" and §"The particle families";
    fraction ladder §"The quark fraction ladder"), two of which present `m = m_e φⁿ`-type formulas that
    `notes/turok_send/README.md:121` and the memory rule forbid ("never φⁿ × m_e"); the sheet's own caveats mark the
    quark digit arrays as unchecked and the Σ⁺ digits as PDG-constrained. Reconcile the sheet with Ch7 §7.7.1b (the
    canonical route) or mark the other three sections as superseded readings.

30. **Ch4 §4.6.7 "The core's resolvent saddle sits at Z_A" — the UV/IR ratio compares two different equations.** The
    paragraph solves `Tr[(zI − B_core)⁻¹] = 1` on the 12-core (`z* = 12.31`) and sets it against the full graph's
    Banach fixed point `137` (the map `β ↦ 137 + Tr[B(βI − B)⁻¹]`, whose 137 is the backbone `N_B6 − b`), then reads
    `137/12.31 ≈ 11 ≈ β₀` as "the Ricci flow IS the QCD running". Notebook 32 solves the *same* equation on both
    graphs: 12.31 (core) and 15.48 (full), ratio 1.26; the solution tracks the vertex count (`n + tr A/n + …`), so
    "the saddle sits at Z_A" is largely "the core has 12 vertices". Suggested fix: keep the compression `15 → 12`
    and the core spectrum; drop the `≈ β₀` ratio and the running-coupling sentence, or restate it on one equation.
    (Provisional; notebook 32 is the arbiter.)

31. **Ch4 §4.6.7 — the open problem "analytical derivation of ε" is closed by the flow's own asymptotics, and the
    `30/47` helical-turn paragraph falls with it (positive flag).** Under the normalised fixed-κ flow the core↔shed
    fraction decays as `exp(−(κ_b + |κ_min|) t)`; on a cubic graph `|κ| ≤ 2/3` (§4.6.6's own theorem) and `−2/3`
    is attained at every shedding level tested, so `ε_∞ = 2/3 + κ_b` — `2/3` exactly at 167 (bridges `{+1/3, 0,
    0}`, the flat pair dominate). The fitted `0.653` is `2/3` through the `[2, 20]` window; `15/23` (0.08%) is a
    coincidence of the window, and `ε = 30/47` (the "Boltzmann constant from one helical turn", `L₈ · ε = h(E₈)`)
    is falsified asymptotically (`47 × 2/3 = 31.33`). The confinement number is `(2/3)/λ₁`, bounded by
    `6 + 4√2 = 11.66` via Ramanujan and approached along the tower via Alon–Boppana (notebook 34). Suggested fix:
    replace the two candidate-fraction paragraphs with the derivation; keep "geometry outruns heat" — it is now a
    theorem with a limit, which is stronger than the near-miss.

32. **Core Perron eigenvalue: Ch4 §4.6.7 says 2.833, Ch14 §14.11.3 and receipt 239 say 2.900.** Notebook 37 gets
    2.9005 on the 236i core. The 2.833 in §4.6.7 ("Perron eigenvalue drops from 3 to 2.833", the 5.6% shift) is
    stale or from a different core convention; the redshift figure there should be recomputed from 2.9005
    (3.3%). (Provisional.)

33. **Ch12 §12.1.3's "ratio ≈ −φ" for the quartic's Krein split is a 3% near-miss, not an identity.** The eight
    positive-Krein modes contribute `+2.5691 × 10⁻⁷` to `F''''(β*)` and the seven negative ones `−1.6368 × 10⁻⁷`
    (notebook 39, matching the section's own printed numbers). The ratio is `−1.570` (or `−0.637` inverted) against
    `−φ = −1.618` (or `−1/φ = −0.618`): 3.0% either way. The load-bearing statement — `F'''' > 0` because eight
    outweigh seven, i.e. `rank E₈ > b` — is exact and unaffected. Suggested fix: drop "(the golden ratio, yet
    again)" or mark it a near-miss. (Provisional.)

34. **Ch13 §13.1.10's "five concentric shells with multiplicities {24, 24, 144, 24, 24}" does not reproduce.**
    Building the `E₈` Coxeter element as the product of the eight simple reflections in Bourbaki `ℝ⁸` coordinates
    (orthogonal to machine zero, `C³⁰ = I` exactly), taking the rank-4 orthogonal projector onto the eigenplanes
    for the exponents `{1, 11, 19, 29}` (idempotent to `1.4 × 10⁻¹⁵`), and projecting all 240 roots gives **two**
    shells of **120** each, at squared radii in ratio `φ² = 2.618034` — the textbook Elser–Sloane result, and the
    same two-shell structure Ch4 §4.5.2 states. The section's central-shell reading, "144 roots is `Z_A² = N_{B6}`
    — the same 144 that is the α cavity backbone", rests on the five-shell count and does not survive it
    (notebook 40). Either receipt 129 computes a different projection from the one the prose describes, or the
    count is wrong. The letter carries only the two-shell form. **This is the first Ch13 claim that failed a clean
    recomputation, and it argues for re-running §13.1 receipt by receipt before anything from that section is
    used elsewhere.** (Provisional; notebook 40 is the arbiter.)

35. **Ch13 §13.1.21 has the right NUMBER and the wrong NAME — and the correct name is a better result.** The
    section writes the Hashimoto phase as `110.7048° = 180° − 69.295°`, calling `69.295°` "the
    tetrahedral-supplement of the magic angle `54.736°`". The tetrahedral angle is `arccos(−1/3) = 109.47122°`
    (exactly twice the magic angle) and its supplement is `70.52878°`, which is **not** `69.295°` — off by
    `1.2336°`. But `69.295°` is exact: it is `arccos(1/√8) = arccos(1/(2√2))`, **the magic angle at `q = 7`**.
    The general identity, verified to `10⁻⁴⁵` at `q = 2, 3, 5, 7, 11, 13`: for a sector of trace `t`, the
    supplement of its Hashimoto phase at frequency `q`, `arccos(−t/(2√q))`, equals the magic angle
    `arccos(1/√(q′+1))` at `q′ = (4q − t²)/t²`; at the orbit-a trace `t = −1` this is `q′ = 4q − 1 = |t² − 4q|
    = |Δ|`. **So at the EM frequency `q = 2` the supplement of the golden sector's spectral angle IS the magic
    angle at `q = b = 7`, the gravity frequency — and the bridging integer is the Hashimoto discriminant
    itself.** Suggested fix: replace the tetrahedral clause with this identity, which is exact and says
    considerably more. (Verified 2026-09-04; now in the note's §2c.)

36. **ADDITION, not a correction: the Yang–Mills mass gap belongs in Ch11 §11.6.4's magic-angle list.** That
    section reads three quantities off `θ_magic = arctan√q` — the photon eigenvalue `sec²θ = q + 1`, the Born
    probability `cot²θ = 1/q`, the time fraction `cos²θ = 1/(q+1)`. The gap is the fourth and is not stated:
    the Ramanujan ceiling is `2 tan θ = 2√q`, so
    `Δ(q) = sec²θ − 2 tan θ = 1 + tan²θ − 2 tan θ = (tan θ − 1)² = (√q − 1)²`,
    exact at `q = 1, 2, 3, 5, 7, 11, 13` (verified). **The mass gap is the squared tangent-distance of the magic
    angle from `45°`, and it closes exactly at `45°` = the `q = 1` angle** — which is the same `q → 1` at which
    Ch8 §8.1.4b independently finds the confinement threshold `V_c = (q−1)/√q` vanishing ("no threshold — any
    colour charge binds"). Two separate statements about `q = 1` that should be one. Suggested: add the line to
    §11.6.4 and cross-reference §8.1.4b. (Verified 2026-09-04; now in the note's §2c.)

37. **ADDITION: the reality condition on the meeting angle is the Ramanujan bound, and it belongs beside the
    four-force Hecke table (Ch5 §5.3.6b / Ch9 §9.1.2c–d) or in Ch11 §11.6.4 with flag 36.** Equating the Hashimoto
    spectral angle with the magic angle gives `q' + 1 = 4q/t²`, one map per sector trace:
    golden `t = −1` → `q ↦ 4q − 1` (`2,3,7 ↦ 7, 11, 27 = |det B|`); wild `t = +2` → `q ↦ q − 1`
    (`2,3,7 ↦ 1, 2, 6`); photon `t = q+1` → `q' = −(q−1)²/(q+1)²`, negative always.
    **The angle is real iff `|t| ≤ 2√q`, i.e. iff the sector obeys the Ramanujan bound.** So real angle = on the
    circle = cuspidal = Deligne-constrained; imaginary = off the circle = Eisenstein = identity-protected. The
    photon is imaginary at every `q > 1` and real only at `q = 1` — the same `q = 1` as flag 36's vanishing gap and
    §8.1.4b's vanishing confinement threshold. Three separate `q = 1` statements in three chapters that are one
    statement. Verified 2026-09-04, notebook 47. (Tom's synthesis; I verified and found the closed form.)

---
*Added 2026-09-04, all Sage-verified in `11_qm_brandt_arithmetic/sage/54–69` unless marked otherwise.*

38. **APPLIED 2026-09-04 — Ch12 §12.1.3b `:511–517` and §12.4.1 `:1379–1395`: the Atkin-Lehner trace split.**
    The pair was `(+6, −2)`; the true split is `(+5, −1)` with `Tr(T₂|W=−1) = 1/φ − φ = −1` exactly, and
    `6 = tr(W·T₂) = Tr₊ − Tr₋ = Z_B`. Both routes (projector identity and Gram-corrected restriction) agree
    at all four levels: `(5,−1), (3,−2), (4,−2), (8,−5)`; `Σ tr(W_p T₂) = 30 = h(E₈)`, `Σ Tr₊ = 20 = σ₁S`.
    `(+6,−2)` is **arithmetically impossible**: each Galois orbit carries one Atkin-Lehner sign, so
    `tr(W T₂) = 3 ± 1 ± 2 ∈ {0,2,4,6}` and the only reachable splits are `(2,2), (3,1), (4,0), (5,−1)`.
    The `1/σ₁ = 1/(2|Tr₋|)` route is withdrawn (reads `1/2` on the honest numbers); the eight tabulated
    readings, §12.4.1c and §4.6.6 are untouched. Receipt `57_tower_trace_split_verification.sage`.
    Root cause and blast radius (six scripts sharing a missing Gram normalisation, three Lean docstrings,
    two working-log lines) are in the agent report of 2026-09-04 — **not yet applied**.

39. **APPLIED 2026-09-04 — Ch5 §5.3.3: "dihedral" is wrong, and the golden sector is an abelian surface.**
    The level-167 golden newform has **no CM** (`has_cm()` false; one vanishing `a_p` for `p < 300` against
    the density ½ a CM form shows). `ℚ(√5)` is the *coefficient* field — real multiplication, not CM.
    Added in the same section: `A_f` is a simple abelian surface with RM by the maximal order `ℤ[φ]`
    (Shimura 1971 Thm 7.14; `[O_K : ℤ[a₂]] = 1`), on the unique Hilbert modular component
    `H²/SL(O_K ⊕ 𝔡⁻¹)` since `Cl⁺(ℚ(√5))` is trivial; the `J₀`-induced polarization is **not** principal
    (`A ∩ B = (ℤ/2)⁴`, order 16, modular degree 4). Receipts `65`, `66`.

40. **Ch5 §5.3.3, remaining: the "symmetric square of a weight-2 elliptic form" clause is untested.**
    It sits adjacent to the "dihedral" error corrected in 39 and was not checked. A symmetric square of a
    weight-2 form is not weight 2, so the clause needs either a restatement or a receipt. **[open]**

41. **Ch5 §5.5.10 `:3045`: the Wick angle is mislabelled as the magic angle.** The text reads "each force
    operates at … its own angle in the Wick rotation (`θ_q = arctan√q`)". `arctan√q` is the **magic** angle;
    the Wick angle is `arctan φ = 58.2825°`, a single q-independent number, and it equals the magic angle at
    **no** q (differences `3.55°, −1.72°, −7.62°, −11.01°` at `q = 2,3,5,7`). The section cited, Ch4 §4.5.2c,
    is itself titled "The Wick rotation angle — and why it is NOT the magic angle". Receipt `58`.

42. **Ch11 §11.4.3 `:465–466` contradicts §11.6.4 `:1051–1053` in the same chapter.** §11.4.3 says the Galois
    map "carries the EM curvature deficit to the YM one"; §11.6.4 says it does not, and Sage `49` prints
    "the LITERAL claim is FALSE". Verified: `σ(1/φ) = −φ`, **not** `−1/φ²`. Receipt `58`.

43. **Ch13 §13.1.21 `:1216` (flag 35, now independently confirmed).** `69.29518894536457°` is
    `arccos(1/√8)` — the **magic angle at q = 7** — to `5×10⁻¹⁵`, not "the tetrahedral-supplement of the magic
    angle". The tetrahedral supplement is `arccos(1/3) = 70.5288°`, off by `1.23359°`; the tetrahedral angle
    `arccos(−1/3) = 109.4712°` is exactly twice the q=2 magic angle. Receipts `54`, `55`.

44. **ADDITION — the Deligne curvature cap is level-independent, and it is what excludes BKL.**
    Reading curvature as `3 − λ`, the Ramanujan bound caps it at `3 + 2√2 = 5.8284` at **every** level:
    measured `4.618, 5.618, 5.511, 5.549, 5.629, 5.571, 5.601` at `p = 23…349` (dimension 3 → 29), margins
    `0.20–1.21`. BKL requires unbounded curvature oscillation, so it has no representation on the object —
    Turok's conclusion by arithmetic rather than by a boundary condition, and a mechanism neither Turok nor
    Hartnoll–Yang has. Receipt `62`. **Honest counterweight in the same receipt: the flow's 12-vertex core is
    NOT a cuboctahedron** (16 edges, degrees {2,3}, against 24 edges and 4-regular) — the identification is on
    the vertex count `12 = Z_A` only, and any "the IR fixed point is the cuboctahedron" wording should say so.

45. **ADDITION — the Ihara zeta is a LOCAL statement, and the gap is the archimedean place.**
    `ζ_I(u)⁻¹ = (1−u)(1−qu)·∏_f (1 − a_f(q)u + qu²)`: each cuspidal factor is the Euler factor of `L(f,s)` at
    the single prime `p = q`, not the global `L`. But Jacquet-Langlands holds at **every** frequency tested
    (`q ≤ 43`: Eisenstein `q+1` present, cuspidal charpoly = product of newform minpolys), so the module does
    carry every finite place. The one factor with no counterpart on the graph is `(2π)^{−s}Γ(s)` — the
    archimedean place — which is exactly what Hartnoll–Yang name as open (their eq. 117). Also verified:
    `v = √q·u` maps our local factor to theirs, so `|u| = 1/√q ⟺ Re(s) = ½` — **the Ramanujan circle is their
    critical line** — and `s_analytic = s_arithmetic − ½`. Receipts `67`, `68`, `69`.

46. **Letter items corrected 2026-09-04 (already applied to `4_writeup_for_turok.md`):** the §12 author lines
    (Boyle–**Teuscher**–Turok, 2208.10396; **Tzanavaris**–Boyle–Turok, 2412.09558); §1 item 6's Ihara-zeta
    claim (now local, per 45); and §2's "analytic rank one" → **odd** order (`L(f,1) = 0` now receipted via
    `A_f.lseries().vanishes_at_1()`, but nothing run pins the order at 1). `A.rank() = 4` is the **lattice**
    rank `2·dim`, not Mordell-Weil — it must not be quoted as a rank.

47. **Condition 1 (§5.5) has a second reading, and I nearly logged it as a seventh condition (2026-09-04).**
    The two orbifold corners of Hartnoll-Yang's `PSL(2,ℤ)` billiard (`τ = i`, order 2, `j = 1728`; `τ = ρ`,
    order 3, `j = 0`) are Turok's two special cosmologies (`m = −1`, `m = e^{±iπ/3}`), and they are exactly
    the points carrying the **Selberg elliptic term**. That term vanishes iff `ν₂ = ν₃ = 0` iff
    `p ≡ 11 (mod 12)` — which **is Condition 1**, not a new condition: `j = 1728` supersingular ⟺
    `(−1/p) = −1` ⟺ `ν₂ = 0`, and `j = 0` supersingular ⟺ `(−3/p) = −1` ⟺ `ν₃ = 0`. Same Legendre symbol,
    same nonsplit CM field, verified both directions at 12 levels (23–349). Among the genus-14 primes,
    `173 ≡ 5` and `181 ≡ 1` keep the term; `167` kills it — the Condition 6 table already shows the `mod 12`
    column. **Applied** to Ch4 "Following the corners into the spectrum" and the letter §4c (question 30);
    the "seventh condition" wording was written and then removed from both. **Limit stated in both:**
    elliptic points are fixed by modular-group elements, not the geodesic flow — conical singularities, not
    periodic orbits — so no BKL/no-BKL reconciliation is claimed. Receipts `81`, `82` (in
    `11_qm_brandt_arithmetic/sage/`, copied to `notebooks/`).

48. **The seam (2026-09-04, applied).** Re-read from the PDFs after compaction: Hartnoll-Yang 2502.02661 in full,
    DCHY 2507.08788 in full, Turok 2018/2021/2025/2026a notes, FKN 0805.3018 (Table 1, §2, §5.8–5.9; filed as
    `Refs/papers/fkn2009.{pdf,txt}`). Written into Ch4 as "The seam: one trace formula, four terms, three
    programmes" under the corners subsection, and into the letter §4c, §5, §5b, questions 30–32. Receipts 83, 84,
    85 (copied to `notebooks/`). The items and their tiers: (i) Turok's real family = the real locus = the walls
    of Hartnoll's billiard [T]; `j = 0` = `ρ` = the isotropic point `β₁=β₂=β₃` in HY eq. 3 [T]; HY's
    wavefunctions vanish on all of Turok's real cosmologies [T on the moduli space]; the time-modulus/shape-
    modulus identification is the one physics step [I] = "the fold is the Wick rotation". (ii) Parity = root
    number, checked on LMFDB 1.1/1.3 at 40 digits (residuals `10⁻¹⁸`, `5×10⁻²³`; next-best `6×10¹⁰`, `3.5×10¹²`
    worse) [T; C]; BKL sector = root-number −1 = our `U = −1` = golden pair [I on two theorems]. (iii) HY's
    Dirichlet wall removes the Eisenstein series = our photon = where ζ lives [T]. (iv) Four terms: `tr B_n =
    Σ_s H₁₆₇(4n−s²)` exact at all non-square `n ≤ 15` (elliptic = Brandt trace = Moore's h(D)) [T]; `N_{B₆} =
    144` from `tr Bᵏ` (hyperbolic) [C]. (v) Two cusps ↔ two sheets; Fricke fixed locus = 11 rational cells =
    `tr U = h(−167) = h(−668) = β₀` [T]. (vi) Corner conservation `ν₂/2 + [1728 ss] = 1`, 12/12 [T]; definite
    algebra compact at ∞; Maass forms do NOT transfer (limit stated). (vii) HY §7.3 "Einstein as RG flow from
    the CQM" = Ricci flow [I]; Kesten–McKay KS distance `0.042→0.012` at N = 1009…8011 and HY eq. 91 realised on
    the graph to `2×10⁻⁴` [T; C]. (viii) FKN: `W⁺(A₄⁺⁺) = PSL₂(icosians)`, `F = ℚ(√5)`, `√5→−√5` an outer
    automorphism in the group; their `E₈ = 𝕀 ∪ τ𝕀` gives 120 roots of norm 1 + 120 of norm τ² = our two shells
    [T; C]. **Correction applied in Ch4 §4.5.5:** "no one has constructed the quaternionic billiard" was wrong at
    the level of the group (FKN 2009); the quantum billiard on it is what is undone. **Not claimed:** the two
    τ's are one number (question 31).

49. **Two corners, one universe; the shed three (2026-09-04, applied; receipt 86 + 236i rerun).** HY eq. 3 solved
    for `β₁=β₂=β₃` gives `τ = ρ` only: every FLRW universe has shape modulus `j = 0`; the flat universe's time
    torus is `j = 1728`. So the two corners are the space and time moduli of Turok's flat universe [T]; the two
    symmetry-wall reflections act as `β₁↔β₂`, `β₂↔β₃` — the stabiliser of `ρ` is `S₃`, Weyl group of `A₂`, and
    colour `C₃` is its cyclic part [T; I for colour]. The Ricci-flow shed set `{0, 11, 12}` (236i rerun) is
    identified by (T₂ loops, Eichler weight) against the 2-isogeny graph on `j` over `𝔽₁₆₇²` with explicit `Φ₂`:
    v0 = `j=1728` (D=−4, Turok x=0), v11 = `j=0` (D=−3, x=3), v12 = `j=−3375≡132` (D=−7, x=63/16); v14 =
    `j=8000≡151` (D=−8) stays in the core [C]. Written into Ch4 seam item (x) and the letter §4c; Q31 rewritten
    (the two τ's are two numbers; the open identification is "cells are moduli"). **Two corrections applied:**
    "167-adic place" → 2-adic place (the graph is the level-167 quotient of the tree of `PGL₂(ℚ₂)`), and "the
    Brandt trace is the elliptic term" sharpened to "on the definite side the trace formula has ONLY the
    elliptic term for non-square n" (no hyperbolic elements: compact at ∞).

50. **The third shed cell carries the golden Frobenius (2026-09-04, applied; receipt 87).** `X² − tX + q` at
    `t = −1, q = 2` is `X² + X + 2`, disc `−7`, roots of norm 2 in `ℤ[(1+√−7)/2]` — the only norm-2 elements up
    to sign — i.e. the two degree-2 endomorphisms = the two `T₂` self-loops of vertex 12 (`B₂[12,12] = 2`), the
    `D = −7` cell, Turok's `x = 63/16` universe. `b = 7 = |Δ_Hash|` is that cell's discriminant [T; I for the
    reading]. Written into Ch4 seam item (x) and the letter §4c. **Not reproduced and unused:** FKN footnote 16
    ("the fixed set of * on the icosian units is {1}") — with the even-permutation embedding of the icosians
    their `*` fixes 6 units; recorded in receipt 87 (b), cited nowhere.

51. **Two Wick faces, disjoint support; odd sector vanishes at the corners on both sides (2026-09-04, applied;
    receipt 89).** Golden eigenvectors exact: support `{4,6,7,8}`, values `(1,−1,∓1/φ,±1/φ)` / `(1,−1,φ,−φ)`;
    zero on cells 0, 11, 12, 14 (all four CM cells); `U` fixes all rational cells; stationary measure `1/w`
    (NOT `w` — my first line said `w`, the receipt printed False and it was corrected). `η→iη` (time cell) and
    `√5→−√5` (golden pair) have disjoint supports: two involutions. Hartnoll's odd forms vanish at the elliptic
    points ⟷ our odd sector vanishes at the CM cells. Ch4 seam item (xi); letter §4c.

52. **Quaternionic rung scoped (2026-09-04, applied; receipt 90; FKN §5.8 read in full).** `A₄⁺⁺` = affine
    pentagon + 1 node = six walls in `H⁵`; icosian unit orders `{1:2, 2:30, 3:40, 5:48}` ⇒ corners of order 5;
    `Q_A4 = {z* = z̄}` has 20 units = A₄ roots; (5.62) Gram = A₄ Cartan; `θ` norm 1. Splitting table of the
    framework primes in `ℚ(√5), ℚ(ζ₃), ℚ(i), ℚ(ζ₅)`: 167 (and 23, 107, 263) inert in all four. Deuring-type
    criterion for the rung's elliptic term = HYPOTHESIS, marked. Ch4 seam item (xii); letter §5b.

53. **The flow sheds only CM cells, at every level (2026-09-04, applied; receipt 88).** 236j's flow at the seven
    framework levels; shed vertices identified by (T₂,T₃,T₅,T₇ loops, weight) against SupersingularModule(p)
    (same spectrum + same fingerprint multiset at all levels). Shed: 23 → {−3}; 67, 107 → nothing; 167 →
    {−3,−4,−7} (independent flow run, matches the hardcoded 236i list); 197 → {−3,−8}; 263 → {−3,−4}; 349 →
    {−7,−28}. Ten shed vertices, all class-number-one CM [C]. `j=0` shed 4/4 where present and anything sheds;
    `j=1728` shed at 167, 263. REFUTED: "sheds in discriminant order" (349 keeps −8, sheds −28). Ch4 seam item
    (xiii); letter §4c. Note: 236i does NOT run the flow (hardcoded dead edges from 236h/j); the flow is 236j's.

54. **The scan (2026-09-04, applied; receipts 93, 94, 94b, 95).** 76 prime levels 5 ≤ p < 400. Flow: 99 shed =
    93 forced CM(h=1) + 6 in three conjugate pairs (127, 181, 193), 0 unpaired ⇒ shed set sheet-swap-invariant
    76/76; 31 levels shed nothing; −3/−4/−7 shed 25/25/24 times. Condition 1 ⟺ dim S₄ elliptic-free ⟺ both
    corners cells: 19 levels, exact. ℚ(√5) at weight 2: 15 levels, four a₂ shapes (φ^±1, φ^±2, √5, Deligne-
    forced); weight 4 only at 59; weight 6 none. Odd-sector fraction at 167: 2/14, 15/41, 29/69 — weight-2
    anomaly; Ogg primes' empty odd sector is weight-2 only. **Two bugs of mine fixed in the run:** AL on weight-k
    modular symbols has eigenvalues ±p^{k/2−1} (first run read (0,0)); cells matching D = −43, −67, −163 share
    the all-zero fingerprint with generic cells, so only unique-fingerprint matches count as forced. Ch4 seam item
    (xiv) with the compact table; letter §4c pointer.

55. **The two boundary conditions coincide on the shed cells (2026-09-04, applied; receipt 96).** Odd sector = 0 at
    cells 0, 11, 12, 14 exactly; photon = 1; all 12 wild modes nonzero (min rel. amp 0.003) — Hartnoll's odd-only
    Dirichlet. `κ(e)w(e)` on the four dead edges → 0 (0.67 → <1e-15 by step 1050) — Turok's `Kμ_t → 0` discrete.
    Letter §8 asked for exactly this ("coincide on some model"); now §4c, §8, §9 updated; Ch4 seam item (xv);
    cover v0.3 item 3. The reading "fifteen = Turok's universes (Deuring lifting), photon = democratic
    superposition, arrow = four-universe golden superposition" is [I] and marked so. Added to §8 as [I]: Ihara
    period `2πi/log q` read with `T_dS = H/2π` gives `H ↔ log q` — unchecked.

56. **Ch12 §12.1.5–12.1.6 "Hartnoll-Yang primon gas Z(q) = ∏ 1/(1−qλ)" is the RESOLVENT, not HY's gas (2026-09-04,
    precision note applied).** `hartnoll_yang_krein.sage` computes `Σ 1/(1−qλ)` = `tr(I−qB)^{-1}` (the α resolvent);
    the text writes a product; neither is HY's per-state Euler product `∏_p (1 − c_p p^{-s} + p^{-2s})^{-1}`. The
    8-condense/7-never physics is true of the resolvent and stands; the label is corrected in place. Same slip as
    flag 45, now in Ch5 §5.5.5 Theorem 1.6.K (writes `∏_f L(f,s)` and "local factor at q = 2" in one sentence):
    precision note added after the theorem — local at each q, ∏_q assembles the global (receipt 68); HY define a gas
    per state and never write ∏_f; their Maass states do not transfer (principal series at ∞); their averaged gas
    IS realised on the graph tower (receipt 84). Not deleted, not softened: annotated.

57. **Ch12 §12.3 / §12.4.1: the four T₂ self-loops are at j = 1728 (1), −3375 (2), 8000 (1); j = 0 has none
    (2026-09-04, correction applied; receipt 86).** The chapter labelled `σ₁ = 4` as "self-loops at the
    enhanced-automorphism cells j = 0 and 1728". Number right, cells wrong. Corrected in §12.3 (parenthetical) and
    the §12.4.1 table row.

58. **Ch12 §12.1.5 "BKL chaos = S₁₂ of orbit-b" vs seam item (ii) "HY's BKL Hilbert space = root-number-odd =
    golden pair" (2026-09-04, both recorded).** Different objects (Galois group of eigenvalues vs sign of the
    functional equation); the parity match is theorem-backed (receipt 85), the S₁₂ reading is [I]. Precision note
    added in §12.1.5; nothing removed. Also cross-refs added: §12.1.3 Route 3 → Eichler trace = attractor sum
    (receipt 83); §12.5.1 BFT → seam items (x), (xiii), (xv).

59. **Letter cold read, whole file (2026-09-04, applied).** Fifteen threading fixes: header v0.47; reading path gains
    item 19 (the seam) and "thirty-two questions"; §0 and §1 point to §4c (the E₁₀ paragraph no longer says only
    the Euler factor is shared); §2 "three generic weights" → thirteen generic cells; §2 "stated and not used" →
    used in §4c; §4 "cells our chapters call chiral" → crystallographic seeds, with the note that the chirality
    carrier vanishes there (receipt 89); §4b "primon-gas partition function" → the resolvent, distinct from HY
    (flag 56); §4c forward pointer after question 29; §5 cross-refs to 81/82 and the weight-2 golden census from
    93; **§6 "the two cells with extra self-loops" → extra automorphisms; T₂ loops at 1728, −3375, 8000 (same slip
    as flag 57)**; §7c "three bridge edges" + the triangle edge; §9 complex-solutions clause; §11 the September
    notebook set 58–96; cover attachment line. Copied 58, 63, 65–69, 91, 92, 95 into `notebooks/`.

60. **Receipt 97: the spectrum of H in the series language, and the golden surface's rank (2026-09-04, applied).**
    λ = q^s + q^{1−s}: photon at s ∈ {0,1} (complementary endpoints = Turok's massless field at the dS boundary),
    all 14 cuspidal principal (Deligne = 2-adic Selberg ¼; Selberg's conjecture OPEN for Γ₀(167) at weight 0), gap
    (√q−1)² at s = ½; the 14 end-of-time energies t_k = θ_k/log 2, golden 1.948, 3.145 (the latter 0.1% from π —
    coincidence, recorded). L(f₆,1) = 0, L′(f₆,1) = 0.8196, 1.1167 (120 bits, both places) ⇒ rank 1 per place ⇒
    Kolyvagin–Logachev: rank A_f(ℚ) = 2, MW/tors ≅ ℤ[φ]·P — the golden ladder φⁿ as the Mordell–Weil group of the
    chirality sector [T on computed L′; I for masses]. Written: Ch5 §5.3.3, Ch7 §7.3.1, Ch11 §11.1 (at H = 3I − B),
    letter §2 and §4c. Not done: the Heegner point P itself; its height vs any mass.

61. **Receipt 98: the α digit constraint rows are the characters of SL₂(ℤ)^ab = ℤ/12 sorted by the two corners
    (2026-09-04, applied).** `SL₂(ℤ) = ℤ/4 *_{ℤ/2} ℤ/6` (amalgam of Stab(i) = ⟨S⟩ and Stab(ρ) = ⟨ST⟩ over ±1);
    GAP invariants [3,4]; T ↦ 1, S ↦ 9, ST ↦ 10, (ST)² ↦ 8, −1 ↦ 6 (the η² character). Rows g(1), g(−1), Re g(i),
    Im g(i) = characters m ∈ {0,3,6,9} = exactly those trivial on the ρ-rotation ℤ/3; mod-3 rows (with g(1)) =
    m ∈ {0,4,8} = exactly those trivial on S; g′(±1) = confluent data at m ∈ {0,6} = the centre. All six row
    identities exact in ℚ(ζ₁₂); "trivial on" 12/12. Digit parity c_k → (−1)^k c_k is m → m+6 = −1 = S²; Wick
    c_k → i^k c_k is m → m+3 = S. Sectors: time corner {32,122,−145,−147} (gauge scalar + photon), space corner
    {28,−125} (colour), centre {243,−625}. Explains mod-3-not-mod-6 in §6.4.7 (−1 ∈ Stab(i) already). Does NOT
    derive the rhs integers. **Corrected before writing:** the pre-compaction phrasing "evaluations at the 8 units
    ℤ[i]^× ∪ ℤ[ω]^×" is FALSE (no rows at −ω, −ω²; two rows are derivatives) — not written anywhere. Written: Ch6
    §6.4.6 (block + table), Ch4 seam item (xvi) + claims clause in (ix), Ch13 §13.4b.4 seam note (three −1's in three
    named groups: centre of SL₂(ℤ) = T, Gal(ℚ(√5)) = C, sign of the 2-adic tree parameter = P), letter §4c block +
    §8b parenthesis + September set 58–98, cover v0.3 clause + attachment range. Tiers: T (group theory), C (rows),
    I (corner reading). Record-only alternative determinants: corner chars + χ₂ → 216; thesis → −768.

62. **Verification ledger gap (2026-09-04, found; CLOSED the same night — section E, notebooks 58–100).** `7_verification_ledger.md` has 71 rows and none for notebooks
    58–98, while the cover letter says it "maps every claim to its notebook". To be filled before send.

63. **Receipt 99: the ℤ/12 Fourier block of A is ρ(S) of the Weil representation on (ℤ/12, xy/12); the refinement
    x²/24 = disc⟨12⟩ = disc(A₃) ⊕ disc(A₂(−1)) along the two corners (2026-09-04, applied).** Six row identities
    exact; ρ(S)² = 12·(m→−m); Gauss sum |G|² = 12, arg 2π/8 (sig 1); A₃ = D₃ = FCC on ⟨3⟩ (q = 0, 3/8, 1/2, 3/8),
    A₂(−1) on ⟨4⟩ (q = 0, 2/3, 2/3), orthogonal; index-6 Jacobi. The other refinement x(x+12)/24 = disc(⟨−4⟩ ⊕ A₂(−1)),
    sig 5 — recorded so nobody claims the rows pick FCC by themselves. Written: Ch6 §6.4.7 (the "companion Weil
    representation" follow-up now has its object), letter §4c one sentence. Tier: C for the forms, I for "substrate's
    own discriminant form".

64. **Receipt 100: the sixteen per-particle rhs sorted by corner — no corner regularity; five digit vectors are not
    E₈ vectors (2026-09-04, applied in Ch6 §6.4.7 note).** gcd 1 on every corner across particles. Odd coordinate sum
    (⇒ not in E₈) for Ξ⁰ (261), Σ⁺ (77), b (−147), Z (143), H (1). §6.4.3 claims E₈ membership for α only, so no
    thesis text is wrong; the scope is now stated. The corner reading's "colour rows move between leptons and
    hadrons" is NOT testable on this set (no lepton has a digit system; the leptons use the ladder).

65. **Receipt 101: the digit system as a 4×3 table on ℤ/4 × ℤ/3; η in the ℤ/12 Weil representation; four negatives
    (2026-09-04, applied).** Holes at slots 0, 9, 10, 11; row sums R = (−34, −96, 111, 51) → time-corner rhs by ℤ/4-DFT
    (exact); column sums C = (129, 28, −125) = the mod-3 rows. Named: R₀ = −σ₃, C₁ = σ₁b, C₂ = −S³; unnamed: −96, 111,
    51, 129 (data). Six character rows determine g mod (x⁴−1)(x²+x+1); blind spot = x·Φ₁Φ₂Φ₃Φ₄, x²·Φ₁Φ₂Φ₃Φ₄; derivative
    rows close it. Weil rep splits 6+3+2+1; the 1 = ⟨(12/n)⟩ with S ↦ e(−1/8), T ↦ e(1/24) = η's multiplier; Euler
    θ_{6,1} − θ_{6,5} = η to x⁷⁰⁰. ⟨c, v_η⟩ = c₁ − c₅ − c₇ = 63 (α), −63 (π), unpatterned elsewhere. NEGATIVES: Θ_c/η not
    a recognisable form; off-axis DFT generic; Brandt theta B_n[0,0], B_n[11,11], B_n[0,11] (n ≤ 60) never hit a rhs
    or margin integer; η-functional is not a constraint. **Caught before writing:** my hand claim "v_η is in the blind
    spot of the character rows" was FALSE (slot 11 is empty) — the receipt says False; not written anywhere. Written:
    Ch6 §6.4.6 (table + η block), letter §4c + §8b. Tiers: C throughout; no new identification.

66. **Ch6 §6.6.5 "The α derivation read on the seam" added (2026-09-04, applied; no new computation).** Backbone =
    hyperbolic term (N_B6, receipt 83) minus the D = −7 cell's discriminant (receipt 87 = Turok x = 63/16, receipt
    86); 137 = σ₁σ₃ + 1 as the elliptic face; resolvent sectors = photon (parabolic, Dirichlet-removed) +0.0224,
    golden (odd sheet, L(1) = 0) −0.0071, wild +0.0166 (§6.3.2 table, unchanged); 70.6% of the self-energy on the
    three shed cells (notebook 43, Ch4 §4.6.7); contraction = photon pole = the only non-principal mode (receipt 97).
    Letter §8b one paragraph. Tiers: C for numbers, I for readings; the one identification named (Ch4 item (ix)).

67. **Receipt 103: the Néron–Tate height on the golden ladder (2026-09-05, applied).** φ-self-adjoint forms on ℤ[φ]
    have Gram [[a,b],[b,a+b]]; ĥ(φⁿP) = aF_{2n−1} + bF_{2n} = h₁φ^{2n} + h₂φ^{−2n} exactly (n ≤ 20), = Tr(w x x̄) with
    w totally positive; h_i ∝ L′(f^{σ_i},1) by GZZ (constants not computed). Mass² = the σ₁-component (admits real
    depths); the σ₂-component is a decaying mirror ladder. NEGATIVE: full height of one point as m² is excluded by
    the muon (observed 1.039·φ¹¹ > φ¹¹, while the full-height formula is < φⁿ for all r > 0). tr(B^{2n}|odd) = L_{2n}
    = trace-form heights (3, 7, 18, 47, 123, 322). Sage exposes no polarization/height on A_f (probe recorded).
    Written: Ch7 §7.3.1 (block), Ch11 §11.6.8f (one sentence), letter §2 (one sentence). Tiers: T (algebra +
    cited Rosati), C (exclusion, traces), I (m² ↔ h₁φ^{2n}).

68. **Receipt 102 kept as a check only (2026-09-05).** Hartnoll–Yang eq. 3 → their own sentence "maps the Minkowski
    superspace metric in (2) to the Milne model metric" reproduced symbolically (G(β,β) = −e^{2T}; pullback
    e^{2T}(−dT² + (dx²+dy²)/y²); the two wall reflections are isometries permuting the β's). Satisfies the send-day
    "eye-check eq. 3" item. NOT written into the thesis or the letter (Tom: "stop shooting from the hip"); the
    DeWitt supermetric is theirs (and Austermann's, Ch7/Ch8), not a structure of ours.

69. **Receipt 104: Gross–Zagier per real place on the golden surface (2026-09-05, applied).** PARI (lfunmf, lfuntwist,
    mfpetersson, 38 digits, FE to 2^−125); normalisation calibrated on 37a1 (D = −7, −11: ratio 1.000000000000 with
    the index-38 Petersson). At 167: D = −20, −23, −35 give IDENTICAL per-place heights (0.176895449810, 0.141127694506)
    to 1e−36; D = −15 gives (0.067568, 0.369477) = (1/φ², φ²) × those → the Heegner points are one point up to sign, the
    −15 point is φ × it (rungs of the ladder). h₂/h₁ = 0.797802852800 at the common rung; invariant log ρ/log φ ≡
    −0.469427 mod 4; crossing rung −0.1174. UNRESOLVED: absolute normalisation for h(D) > 1 (37a1 at D = −40, −47 does
    not match κ = 1 or κ = h); the class-number factor is excluded at 167 by the ℤ[φ]-line argument. Written: Ch7 §7.3.1
    (block + table), Ch5 §5.3.3 (one sentence), letter §2, cover bullet. Tiers: C (numbers), T (rungs, on cited GZZ +
    receipts 65/97/103), I (mirror reading).

70. **Receipt 105: the class-number caveat of flag 69 is closed (2026-09-05).** Sage's `heegner_point(D).point_exact()`
    returns x over its field of definition F (degree h, the real model of the ring class field), not the trace; with
    y_K = Tr_{F/Q}(x) the Gross–Zagier formula with κ = 1 and the index-normalised PARI Petersson product reproduces
    Sage's canonical height at D = −7, −11, −40, −47 (h = 1, 1, 2, 5) to 1e−9. Hence the 167 heights are absolute:
    ĥ(y_K) = 0.318023 at D = −20, −23, −35 and 0.437045 at D = −15. Ch7 §7.3.1 caveat sentence replaced by the
    resolved statement (additive rewrite of my own sentence from the same night). Ledger row 105.

71. **Direction of the flow vs Hartnoll–Yang's RG, corrected additively (2026-09-05; DHN 2003 read whole, filed as
    Refs/papers/dhn2003).** HY §7.3 is a suggestion, not a result; their "points" are spatial points (cells-as-points
    is [I]); their decoupled CQM (sharp walls, singularity) is "directly the UV fixed point" and on our object the sharp
    walls are the dead corner edges = the flow's endpoint, which Ch4/Ch11 call the IR fixed point — so the letter's
    "the same direction as his" (§4c) was wrong; kept, with the correction after it and question 33. DHN §5.2: before
    the BKL limit Einstein's equations live in the wall coefficients c_A(Q,P) and spatial gradients — not in the table.
    Receipt 106 (negative): the four dead edges decay at one rate (0.0333–0.0355/step) while the wall forms at the
    four cells differ — the flow is not a wall-sharpening. Written: Ch4 (xv) direction note; letter §4c two places +
    Q33; cover count. Receipt 102 remains a check only.

72. **Audit of my own night's claims (2026-09-05, Tom: "check if you made a mistake"; applied).** (i) Receipt 103's
    "full height excluded by the muon's sign" considered only rung 11; the scan (103 (e)) shows the real obstruction:
    integer rungs cannot fit muon AND tau for any r (spacing 5.867) — exclusion stands, reason corrected in Ch7 and
    letter §2. (ii) The direction claim (flag 71) was stated on one criterion (coupling) as if settled; on the
    arithmetic criterion the letter's original "same direction" stands — the two criteria disagree; Ch4 note, letter
    §4c and Q33 now say so. Flag 71's "was wrong" is withdrawn to "right on one criterion, wrong on the other".
    (iii) Receipt 106 tested ONE naive map (wall forms at the cells' CM points), not "the only shape"; wording
    softened in Ch4 and Q33; the equal decay rates are the data.

73. **"Do it properly" (2026-09-05 ~03:20): the flow ≠ Hartnoll's RG, stated as an obstruction, not a criterion.**
    HY's RG couples spatial points on a fixed arithmetic (UV = all points decoupled); our flow deforms the
    arithmetic and decouples 3 cells of 15, never the core (receipts 88/94) → their UV has no counterpart on the flow
    in either direction; UV/IR on our flow's time is undefined (no scale attached). Receipted: partial CQM on exactly
    the three Turok cells (96). Counterpart of their dynamics = spectrum of H at place 2 (97); their level-167 states =
    weight-0 Maass forms of Γ₀(167) (NOT computed; different spectral problem from the weight-2 module). Items
    (ii)/(ix)/(xv) "their RG is our flow" held as a reading with the obstruction stated; Q33 rewritten to the partial-CQM
    question + the Maass-spectrum ask. Flags 71–72's two-criteria framing superseded by this.

74. **Receipt 107: the Maass spectrum on the cover vs our place-2 parameters (2026-09-05, applied).** LMFDB Maass forms:
    levels 1–105 only (35,416 forms), no 167; cascade rungs 23 (628 forms) and 67 (296) transcribed (first 50 each).
    Nearest-neighbour distances of our t_k to the Maass r's are 0.2–7× the random expectation → unrelated, as the
    dictionary says (t_k = Satake parameters at 2 of weight-2 forms; ε_k = archimedean parameters of weight-0 forms).
    Selberg ¼ holds with room (r₁ = 1.393, 0.678). NEW: at N > 1 parity × Fricke are independent (12/15/13/10 at 23;
    7/14/15/8 at 67) → "BKL = root-number-odd" is level-1 only; the module sees only Fricke. Written: Ch4 (ii) note,
    Ch11 §11.1 precision, letter §4c + Q33. Tiers: C; the dictionary is standard.

75. **Letter rule enforced (2026-09-05 ~04:30): no narration of corrections to Turok.** My §4c passages "A correction to
    that last clause, made after reading DHN…", "Properly, they disagree…", and "Two precisions…" were rewritten as
    present-tense statements with tiers (the flow and his RG are different objects; partial CQM; the dynamics
    counterpart is the spectrum of H at 2; his §7.3 as a suggestion with spatial points). Header → v0.48. The
    correction history lives here (flags 71–73), not in the note.

76. **Receipt 108: the four force frequencies are the ramified primes of the seam's four rings (2026-09-05, applied).**
    Rings ℤ[i] (−4), ℤ[ω] (−3), ℤ[(1+√−7)/2] (−7), ℤ[φ] (5) → ramified primes 2, 3, 7, 5 = EM, strong, gravity, weak.
    Brandt self-loops at the CM cells = principal ideals of norm q: exactly one at the ramified prime, two at split, none
    at inert — exact at cells 0, 11, 12, 14 for q = 2, 3, 5, 7, 11, 13. a₅(f₆) = −1 rational (places agree at the weak
    prime). Non-uniqueness noted: D = −8 (kept) also ramified at 2. Written: Ch4 (xvii) + table, Ch6 §6.2.2b sentence,
    Ch9 §9.2.4 sentence, letter §4c block. Tiers: C (arithmetic), I (assignment).

77. **Send-day dry run, first pass (2026-09-05 09:23–09:52).** `notebooks/run_september_set.sh`: 58–107 all exit 0 in the
    notebooks folder; 33/36 receipts byte-identical to the sage tree, 3 identical modulo timing strings (84, 88, 94).
    Remaining for send day: re-run 01–47 (their `.out.txt` are the references in `notebooks/_out/`), 108–109, and
    attachments 1–3 per `turok_send/README.md`.

78. **Receipt 109: all 36 Heegner discriminants below 200 at level 167 (2026-09-05, applied).** 6 torsion (−55, −59, −95,
    −143, −155, −159); 3 unfinished at place 2 (−164, −184, −187 — PARI run ended early; rerun with a longer timeout on
    send day); 27 non-torsion: 24 are ±φ^k × y_{−20} (k = 0: 6 D's; +1: 8; −1: 5; +2: 4; −2: 1), and c = √5 for D = −120,
    −148, c = 2 for D = −163 — all fits 1e−36. Heegner points generate exactly ℤ[φ]·y_{−20}. Observation (not claim):
    the non-unit multipliers are the weak (√5) and EM (2) primes. PARI parse fix: numbers print as "1.6 E-38" with a
    space; negatives occur. Written: Ch7 §7.3.1 block + table, Ch5 §5.3.3 clause, letter §2 sentence. Tier: C.

79. **Receipt 110: Gross–Kohnen–Zagier realised (2026-09-05, applied).** The Kohnen plus-space eigenform g₆ of weight 3/2
    at level 668 attached to f₆ — from PARI's Hecke matrices on the 14-dim plus space (T(9) charpoly = (x²+x−1)·wild);
    all T(p²) relations pass for p ≤ 13, n ≤ 1000 — has, with c(20) = 1, coefficients at the 36 Heegner |D| equal to
    receipt 109's multipliers WITH SIGNS (−φ, φ, −1/φ, φ², 1/φ², √5, −√5, 2, −2, zeros at the six torsion D; 164 → 1,
    184 → φ², 187 → −2). Kohnen–Zagier vs 109's L-values: one constant per place, rel dev 5e−18 over 30/27 D's. g₆
    vanishes at n = 3, 4, 7, 8, 11, 12 (inert = the cells) by Kohnen's sign condition. PITFALL: PARI's
    `mfkohneneigenbasis` column at level 668 is NOT an eigenform (mfhecke test fails; Shimura lift ≠ f₆) though exact
    at level 44 (11a control, 110e); do not use it — build from Hecke matrices (110f). Written: Ch7 §7.3.1 block, Ch5
    §5.3.3 sentence, Ch4 (xvii) addendum, letter §2, cover bullet. Tiers: T (Kohnen, GKZ, KZ), C (all numbers).

80. **Census of g₆'s Heegner coefficients to |D| ≤ 5000 (2026-09-05, applied): the "non-unit multipliers are the weak
    and EM primes" observation is retired.** 767 Heegner D: 45 torsion; 305 unit cases on rungs −3..5; norms of the rest
    ±4, ±5, ±9, ±11, ±16, ±19, ±20, ±25, ±29, ±44, 64 — prime support {2, 3, 5, 11, 19, 29}; growth |D|^{1/4} by KZ.
    Ch7 §7.3.1 text replaced accordingly (the "below 200" statement stays true). Receipt 110 (d) + 110g.

81. **Rule violation, corrected (2026-09-05, Tom: "inline sage command and no receipt… sloppy").** Four inline `sage -c`
    runs in the Kohnen work (the ratio test, the implied-eigenvalue probe, the span test, the first 5000 census) and
    the Sage half-integral probe had no receipt. Now: census in 110 (e); the three diagnostics in 110h with `_out`;
    the probe recorded in 110h's header; 110d/110e outputs saved. Rule (memory): every computation is a numbered
    `.sage`/`.gp` in the tree with `_out/`, diagnostics included; `sage -c` is not to be used.

82. **Large-D Kohnen–Zagier check: two false starts, then done properly (2026-09-05 12:40–13:10).** (i) A serial PARI job
    over |D| < 500 (109b) was killed at 11 of 49 D: superseded by receipt 110, and 8–14 h of serial time for a check
    already made to 1e−18 on 30 D. (ii) Six hand-launched gp workers died on a multi-line `foreach` without braces (the
    same gp mistake as the morning) and produced nothing; scripts deleted. Now: `111a_kz_large_D_parallel.sage` —
    Sage `@parallel(ncpus=6)`, one task per D (44 D in 200 < |D| < 500, 20 digits), results streamed to a RowLog
    (append+flush per row, resumable); `111_kz_large_D.sage` consumes the rows against receipt 110's Kohnen form.
    Rules recorded in memory: inline is fine only if saved; rows incremental and resumable; Sage `@parallel`, not
    hand-forked processes; gp loops in braces.

83. **Receipt 111: Kohnen–Zagier at large D, done the proper way and stopped on purpose (2026-09-05 13:10–14:00).**
    `111a_kz_large_D_parallel.sage` (Sage @parallel, RowLog per row, resumable) + `111_kz_large_D.sage` (assembly
    against receipt 110's form and constants at full precision): 29 of 44 Heegner D in (200, 500) computed — 24
    non-torsion agree with KZ to 2.4e−17 at both places (incl. c = y+3 at −312, √5·unit at −292/−420, 2·unit at
    −323/−371/−403), 5 torsion = the zeros of g₆. The OS killed the job twice for low memory (6 workers; then 2 workers
    with a 600 MB PARI cap) on the largest conductors; stopped there — decisive already, and the machine has crashed
    on memory before. Rule extended: PARI `lfun` at conductor > 3e7 counts as a memory-heavy job (≤ 1 at a time).

84. **Synthesis written (2026-09-05 ~14:20, Tom: "let's update the thesis and the write-up").** Letter §2d "The golden
    surface's rational points, and your universes on one form" + reading-path item 20; cover second lead paragraph; Ch4
    seam item (xviii); Ch7 §7.3.1 closing paragraph; CLAUDE.md and agents.md current-state lines. All present tense with
    tiers; the one reading (masses = heights at one place) marked as such; the open items named.

85. **Uncompressed (2026-09-05, Tom: "don't compress the deep insights and mechanistic connections").** Ch7 §7.3.1b
    "The arithmetic home, mechanism by mechanism" — twelve links, each with its reason, number and tier; letter §2d
    rewritten in the same twelve links in Turok's terms. The compressed paragraphs stay above them as summaries.

86. **Receipt 112: AHH finite-spin numbers on the seam (2026-09-05, Tom: "what about the Nima work and the connections now").**
    S = 3 = |rot(ρ)|, 2S = 6 = |Stab(ρ)|, 4S = 12 = |SL₂(ℤ)^ab| — the amplitude's base and Gaussian scale are the corner's
    group orders, and 12 is the α-row character count; the −x²/(4S) coefficient exact. Two-term amplitude ↔ two-place
    height recorded as a parallel, no equation claimed. Written: Ch4 (xix), letter §1 one paragraph. Nothing else on the
    AHH side changed today.

87. **Receipt 113: the amplitude/place dictionary, tested (2026-09-05, Tom: "dig in and test").** Rows: helicity flip =
    Galois; real part = trace; |A|² at one helicity = one-place square (mass², G/α); sum over helicities = full height
    (not the mass); BCJ double copy n·n = one-place square; Galois double copy n·σ(n) = norm. All rows consistent with
    the exact statements. FOUND: naming collision — Ch6 §6.6.1 (square) and Ch11 §11.6.8f (norm) both say "double copy"
    for different objects; precision notes added in both (additive). Negative: no map q·a ↔ 2n log φ; the Gaussian-vs-
    25/27 candidate (x = 0.961) recorded as not claimed. Written: Ch4 (xix) table, Ch11 §11.6.8f note, Ch6 §6.6.1
    clause, letter §7b paragraph.

88. **The leptogenesis two-reading captured (2026-09-05, Tom: "make sure you capture the 2 reading leptogenesis").**
    (i) masses = height at one place (chiral, one helicity); (ii) η_B's 47 = L₈ = Tr(φ⁸) = both-place trace-form height
    of rung 4 = tr(B⁸|odd) — the two-sheet object Turok's CPT-odd leptogenesis produces. Written: Ch12 §12.1.2 block,
    letter §8 opening paragraph, cover η_B sentence. Tiers: C for the arithmetic, I for the readings; NOT a derivation.

89. **Receipt 114: Kerr/CFT of the cell, from its own metric (2026-09-05, Tom: "let's dig into Kerr").** LMP 2008 filed
    (Refs/papers/lmp2008). Extremal equal-spin Myers–Perry, flat: D = 4 → c = 12J (GHSS ✓), D = 5 → 6J (LMP 3.13 ✓),
    D = 6, 7 → 2J, D = 8 (the cell) → r₀/a = 1/√5 (reproduced), T_i = 3√5/(2π), c_i = (4/5)J_i; D = 9 → J. c_i = 12 ⟺
    J_i = 15 = H(167) per plane (observation). Written: Ch4 §4.1.4 bullet, Ch12 §12.1.3 precision (the c = 12 statement
    is the 4D formula), letter §1 paragraph. Tier: C on LMP's Cardy relation (explicit ≤ 7, assumed at 8); I for J = 15.

90. **CORRECTION found by 114: Ch4 §4.1.2's extremality table is wrong in its odd-d rows.** (r₊/a)² = 1/(d−3) holds for
    even d only; odd d gives a² = (d−3)/2·r₀², so d = 5 → r₊/a = 1 (the table says 1/√2 and reads it as Koide's √2),
    d = 7 → 1/√2, d = 9 → 1/√3. Even rungs 8, 16, 24, 32 unaffected; "d = 8 uniquely golden" stands. Lean
    `Framework/Substrate/KerrExtremalityGolden.lean` has `def extremalityDiscriminant d := d − 3` and
    `theorem d5_gives_sqrt2 : extremalityDiscriminant 5 = 2` — both encode the all-d formula and need the parity split
    (queued, not built: one change then build, no build lane tonight). Precision note added under the table.

91. **Precision on the Kerr/CFT reading (receipt 115).** The cell's $c_i = \tfrac45 J_i$ is the $d = 8$ case of $c_i = 12 J_i (r_0/a)^2/n_s$, exact in Lu–Mei–Pope's formulae for $d = 4..16$ (both parities), with $S_{BH} = 2\pi J_i (r_0/a)$ and $2\pi T_i = n_s (a/r_0)$. Ch12 §12.1.3's 'corresponds to $J_i = 15 = H(167)$' should read '$J_i = n_c S = 15$' — the product, not the class number, is what the formula contains; the coincidence with $H(167)$ is §4.1.7's route (iv). Nothing in Ch4 fixes $J_i$; registered as a §4.9 open problem. Written: Ch4 §4.1.4d (new subsection), §4.1.7 sentence, Ch12 §12.1.3 extension, letter §1 paragraph, notebooks 115.

92. **Kerr/CFT unit-spin charge is a framework fraction (receipt 116).** $c_i/J_i = 12/(n_c S) = \sigma_1/S = 4/5$ equals $\sin^2\theta_{\text{weak}}$ (Ch5 §5.3.6b Hashimoto table) and $N(w)$ (Ch11 §11.6.8f) — exact, cross-references added in both places. The $\mathcal M(5,6)$ / three-state Potts / $\mathbb Z_3$ parafermion / Fibonacci reading is written in Ch4 §4.1.4d with the caveat that Cardy's regime is $J \gg \hbar$; tiers T (classification), I (selection), C (numbers). Negative: Cardy entropy at one quantum $= 4.054$ bits $\ne \sigma_1 = 4$.

93. **Two Kerr/CFT readings added to Ch4 §4.1.4d (receipt 117).** (i) $T_R \to 0$ at extremality (LMP 2.27), $T_L$ finite: the cell's entropy is one chiral sector — the Kerr/CFT face of the one-place reading and of the two-sheet picture (one sheet cold); T for the limit, I for the reading. (ii) Zamolodchikov: Potts $+\ \phi_{1,2}$ is integrable with the $E_6$ Toda spectrum, $h(E_6) = 12 = Z_A$, $E_6$ = colour commutant in $E_8$ (Ch10 §10.2), $27 = |\det B_2(167)|$ (Ch7 §7.2.6); negative: $E_6$ ratios in $\mathbb Q(\sqrt2,\sqrt3)$, no mass-ratio match claimed. Letter §1 paragraph added.

94. **Kerr/CFT $12/15$ = Ricci surgery yield (Tom, 2026-09-05).** Written into Ch4 §4.1.4d and a sentence under the §4.6.6 surgery table; letter §1 paragraph. Tier: C for $12/15$ (236i, output now saved at `experiments/sage/ch04_substrate/_out/236i_surgery_decomposition.txt`), I for the UV-count/IR-charge reading.

95. **CHECK — §4.6.6 text vs 236i output.** §4.6.6 says the core carries 'all of the golden eigenvector weight (orbit-a: core fractions 1 and 1 exactly)'. The 236i run of 2026-09-05 prints the orbit-a $\ell^2$ fraction on the core as $0.8798$ (shed $0.0756$, $0.0188$) and orbit-b as $0.6224$. Either the sentence refers to a different quantity (post-flow weighted eigenvectors) or it is stale. Not corrected — reconcile against the script that produced the sentence before touching it.

96. **Surgery-yield = Kerr/CFT tested (receipt 118).** Exact at 167; also at 227 ($H = 20$, core 16); core $= 12$ at 151 and 167; lepton levels give $15/17, 21/23, 27/29$ with 2 shed. Conclusion written in Ch4 §4.1.4d: the identity is the vacuum cell's, not a cross-level law; $J_i = 15$ is the cell's spin, not $H(p)$. The 'shed 3 = three rotation planes' sentence is 167-specific (lepton levels shed 2) — stated as such. Data pattern recorded: lepton-level cores $15, 21, 27$.

97. **Synthesis block written** ('Putting it together', Ch4 §4.1.4d; letter §1 closing paragraph): the seven-step loop with the four identification joints named (J_i = 15; Cardy at one quantum; Potts selection; E₆ reading). No new claims.

98. **Three-programme meaning + forced consequences written (receipt 119).** Ch4 §4.1.4d two blocks ('What the loop means for the three programmes', 'If the loop holds, what must follow'), §4.9 open item (unit-spin spectrum, microstate count), Ch13 §13.4b.4 pointer, letter §1 five paragraphs incl. a direct question to Turok/Boyle on the 36. The Kerr-as-particle paper is `Refs/papers/aho2020` (AHO, JHEP 2020, arXiv:1906.10100) — citation sourced, not memory (resolved same night).

99. **CORRECTION (Tom, 2026-09-05): the Nima paragraph claimed an eight-dimensional statement in a four-dimensional formalism.** AHH/AHO are `d = 4`, little group `SU(2)`, Kerr proper; 'are the `d = 8` equal-spin Myers–Perry multipoles minimal in the AHH sense' is not a statement in their language and is withdrawn. Rewritten from the papers read whole (Ch4 §4.1.4d, letter §1): his row is `d = 4` of our table; four sourced carry-overs (minimal coupling = Kerr, real part = two-helicity sum = our trace, spin ≥ 5/2 composite theorem vs the 15-constituent cell and the tower, double copy = squared x = one-place square); the `SO(7)` three-spin remark kept as representation theory outside his formalism.

100. **CORRECTION found reading AHH whole: Ch4 §4.1.9 says the no-go is evaded 'unless composite or exactly minimally coupled'.** AHH §5.2.1–§5.3 prove the no-go FOR minimal coupling (eq. 5.20; local only for S ≤ 1 photons / S ≤ 2 gravitons); AHO's 'as elementary particles' is heuristic. Precision note added under §4.1.9's no-go paragraph (not deleted): the sentence holds with the spin stated — J = ħ shadow elementary + minimal; J_i = 15 cell composite. Flag 89 reclassified as a precision (Ch12's c = 12 is the elementary reading). Reconciliation is identification-grade.

101. **AHH (iii) confirmed with scale check (receipt 120)**: glueballs 1491–2556 MeV vs 739 MeV per constituent, ratios 2.0–3.5; higher-spin tower NOT established (tower of levels only). Written: Ch4 §4.1.4d confirmation block, §4.1.7 open-problem pointer, Ch9 §9.2.1 sentence, letter §1 paragraph.

102. **Two-view reconciliation written (Tom): quaternion (4D, AHH, Brandt) vs octonion (8D, SO(7)/G₂ on S⁷, E₈/F₄), the fold blind to octonion multiplication (§4.5 golden-operator passage, 49/100 vs 51/100).** Ch4 §4.1.4d block + letter §1 paragraph. Identification-grade; the blindness is the existing computation.

103. **Attractor property of the Ricci flow TESTED (receipt 121): 28/28 starting points at 167 reach shed {0,11,12}, core 12, including self-loops scaled 0–5× and moved.** Consequence for §4.6.6's reading 'self-loop trace = charges': the fixed point does NOT depend on the self-loops; the 'charges' in FKS's sense are the isogeny adjacency. Written §4.6.7 block, §4.1.9 pointer, Ch12 §12.1.3 table row, letter §1. The identification 'surgery = attractor flow' is I; it identifies the flow with the radial BPS equation, not the full field equations (Ch11 §11.6.8d unchanged). Lepton levels (121b): 14/15 — one moved-self-loop run at 197 differs (vertex 0 kept), so 'independent of the self-loops' holds at 167 (8/8) and is weakly violated at 197; text says so (42/43 over four levels).

104. **Attractor-entropy quantisation (receipt 121 arithmetic):** S = π√|D| ⇒ 5 | J_i; J = 5 → D = −20 (the ladder generator's discriminant), c_i = 4, Σ = 12; J = 15 → D = −180, c_i = 12, Σ = 36. Two candidates; written in §4.1.4d's 'if the loop holds' list as I.

105. **Proof structure for the attractor property written (Ch4 §4.6.7, receipts 122/122b/122c).** Lemmas A (fixed point ⟺ constant curvature) and B (relative death identity) proved; Theorem C exact rational curvatures with the NEGATIVE that static signs do not give the dead set; Prop D Aut order 2; Obs E: receipts 94/121/121b's 50-step recompute gives a period-500 limit cycle (surgery outcome unaffected, fixed point not reached) — any future flow run should recompute every step; Theorem F: exact map converges to κ* = −0.217613 on all 15 live edges, Jacobian spectral radius 0.9936 (local Banach; 122d — 0.9926 was the second eigenvalue, corrected). Global basin OPEN. The fixed-point weights are recorded without closed forms.

106. **CORRECTION found by 122d: receipts 94/118/121b (50-step curvature recompute) give the WRONG surgery at 197.** Exact map: core {0..15}, shed {16}, κ* = −0.314247, from both starts; the 121b 'exception' was right. Provisional until receipt 123 (exact map, 76 primes): all non-167 rows of receipt 94/118, the seam sentence 'sheds only sheet-swap-invariant CM cells at all 76 primes' (96), the §4.1.4d yield table, the lepton-core pattern 15/21/27, and the 'two hits in 76' count. 167 unaffected (exact = 50-step there). Precision notes added in §4.1.4d and §4.6.7 (Theorem G). 122e: intervals ≤ 10 reproduce the exact map at 197; interval 50 is run-length dependent (1500 steps → {0,16}; 4000 → six shed). Receipt 123 = exact map (interval 1) at all 76 primes, launched. Also: exact map reaches ONE fixed point from four starts incl. no self-loops (7e−9).

107. **Receipt 123 landed (exact map, 76 primes):** differs from 94 at 16 primes {107,109,113,127,131,137,157,181,193,197,233,269,293,307,313,347}; yield 4/5 at {113,167,227}; core 12 at {131,151,157,167}; levels: 167 unchanged, 197 → core 16 shed {16}, 263/349 unchanged. §4.1.4d table and counts replaced ('two hits' → 'three hits'); 'lepton cores 15,21,27' withdrawn. 15 primes unconverged at 5000 steps → 123b (30000 steps). RESOLVED by 123c: all 96 exact-map shed cells at 76 primes are class-number-one CM (0 exceptions); 'sheds only CM cells' stands at 96/96. Only the 'sheet-swap-invariant' qualifier (96) is provisional for the 16 changed primes. (Was: the CM identification of shed cells (94's fingerprint step) and the seam sentence 'sheds only sheet-swap-invariant CM cells at all 76 primes' (96) — to be rerun on the 123 shed sets.

108. **GR advancement written (Ch11 §11.6.8d addendum; Ch4 §4.6.7 Theorem H; receipt 124).** Fixed point ⟺ discrete Einstein weighting (Lemma A, theorem); the cell's flow reaches one with Λ = κ* = −0.217613107814716235… (45 digits, residual 2e−61, integer potentials re-verified by exact LP); algdep ≤ 8 finds nothing small — algebraic, NOT a framework constant, no closed form claimed; sign AdS. Ch11 §11.6.7's ⟨κ⟩ ≈ −0.175 (script 30) sharpened to the exact constant. Suggested rerun: the §11.6.8d G(v)-vs-T(v) probe at the fixed point (open). 123b: 347 now sheds 5 (all CM); 71/131/367 unconverged (near-Ricci-flat); 331 spread 0.012. 123c: 97/97 CM.

109. **CORRECTION: Ch11 §11.6.8d's 'local field equation fails' probe is degenerate (receipts 125, 125b).** Script 33's T(v) = Σ_{k≠eis}(3−λ_k)ψ_k(v)² = 3 − S_vv exactly (self-loop count) — the negative compared curvature to self-loops; withdrawn as a field-equation test (precision note added, nothing deleted). Fixed point: Einstein w.r.t. the ambient metric (Theorem H precision); intrinsic metric: 12 edges κ*, (4,5),(5,6) 1.164κ*, (7,13),(8,13) exactly 2κ* — scar at the killed triangle; shed CM cells do not source the intrinsic curvature (R vs d(shed) −0.68 is a degree/triangle confound). Open: define a genuine matter density.

110. **S⁷-horizon mislabel RELABELLED (Tom: 'change that').** Ch3 §3.7, Ch4 §4.1.3b (three phrases), §4.1.4 bullet, §4.1.7 route (ii), §4.1.4d two-view paragraph (my own instance), §4.8 bridge paragraph, Ch5 §5.2.4 heading/sentence and §5.2.5: 'horizon' → 'unit sphere of the ambient ℝ⁸ = ℂ⁴'; the d = 8 horizon is S⁶ with U(3). §4.1.4c retitled 'resolved', open item closed. Lean naming (`CP3LaplaceSpectrum.lean`, `SU4BranchingU3.lean` docstrings) untouched — formalisation, not physics reference.

111. **Lean re-attestation list (formalisation only, no physics change):** `YMClosure/RicciFlowSurgery.lean` `cascadeSurgeryTable` rows 107 (Lean core 10 shed 0; exact map core 7 shed 3) and 197 (Lean 15/2; exact 16/1) disagree with receipt 123 — the 50-step values; rows 23, 67, 167, 263, 349 agree; the theorem 'all particle levels shed exactly 2' is false at 197 under the exact map. `YMClay/RicciFlow.lean` and `RicciFlowConvergence.lean` docstrings describe the mechanism as 'contracts the positively curved bridges' — refuted by Theorem C (two bridges start at κ = 0); the theorems themselves (`flowStep_lipschitz`, single-step contraction) are true and unaffected. `curvatureMultiplicities` (5,4,6,4) matches Theorem C exactly.

112. **Shed-rate law (receipt 127):** force-ring CM cells (−3, −4, −7) shed at 0.667/0.641/0.585 over 76 primes; all other h=1 cells ≤ 0.174; −11 never. 70% of shed events at 23% presence. Not splitting-of-2 (−8: 1/42), not conductor. Written Ch4 §4.6.7 block + letter. Mechanism open.

113. **κ*(p) across the tower (receipt 126): NO clean law**, drift −0.22 → −0.5; limit unpinned (−0.43 to −0.67 by model); κ* = −1/2 exactly at 397 (curiosity). Written as data; no continuum-Λ claim.

114. **Leaf law + curvature onset (receipts 128, 128b).** Lemma L exact (36/36): loop-free leaf's bridge κ = μ_u(u). Two regimes: p ≤ 103 & 131 Ricci-flat fixed point, no surgery (19 primes); p ≥ 107 negatively curved, every leaf shed (51/51). Onset at 107 (cascade 'electron rung' in the Lean table — formalisation label, not physics). Non-leaf sheds at 15 primes uncharacterised. The 'electron rung' label and the 167 'onset of motion' reading are NOT reconciled here — flagged for Tom. Note: 107 = n_e (electron depth, Ch12) — coincidence recorded in §4.6.7, not read.

115. **Cycle-rank criterion (receipts 129, 129b):** flat fixed point ⟺ b₁ ≤ 3, curved ⟺ b₁ ≥ 4, 70/70; onset at 107 is dynamical (static negative edges from p = 47 are flattened). Tom's reading (primes = frequencies; shed cells = resonances/BPS states; negative curvature makes particles) written as [I] in §4.6.7 + letter. Conjecture (open): the normalised flow admits a Ricci-flat fixed point iff b₁ ≤ 3.

116. **W-ENTROPY MIS-SOURCING (Swing D found it).** Ch4 §4.6.6, Ch15 §15.10.6 table + §15.10.10c item 6 '[theorem]', the YM paper §6.3, and `Framework/YangMills/ContinuumLimit.lean` (axiom `munch_entropy_monotonicity`, docstring 'Münch 2017 Thm 1.3: W-entropy monotone along the discrete Ollivier–Ricci flow') attribute to Münch a monotone W-entropy along the RICCI FLOW OF WEIGHTS. From the abstracts: Münch–Wojciechowski (arXiv:1712.00875 — the correct ID; not 1712.02840) prove curvature lower bound ⟺ Lipschitz decay of heat solutions, no flow, no W; BHLLMY's Li–Yau needs non-negative curvature (CDE), not a gap; the thesis's W(t) = tI + N is the heat-flow (Ni-type) entropy, monotone on B₂(167) by computation (236g). Chain 'Deligne ⇒ λ₁ > 0 ⇒ Li–Yau ⇒ dW/dt ≤ 0' re-tiered in Ch4 §4.6.6 (precision note). Ch15 is stale (Tom) — flagged, not edited. Ch16 lean_rh_final: two DOCSTRING mentions only (`ClassicalRH/RicciFlow.lean` line 10 'the Li-Yau → Münch W-entropy monotonicity chain'; `RiemannHypothesis/RicciClip.lean` line 306 'the Perelman/Münch face in miniature'); no axiom, no theorem uses it — the RH close's axiom set is unaffected. Full papers not read — abstract-level only, stated as such.

117. **Swing D outcome:** no Lyapunov functional for the weight flow exists in the literature abstracts (BLLWY 2020: existence/uniqueness + stars; Bai–Hua–Lin–Liu 2025: trees/caterpillars); Petersen (b₁ = 6) is LLY-Ricci-flat, so 'flat iff b₁ ≤ 3' is isogeny-specific. Literature paragraph in §4.6.7; note file in Refs/notes.

118. **Theorem P written (receipt 130):** s = 1/(1 − δκ̄_w) exact; persistence of κ̄_w < 0 ⇒ loops decay + every loop-free leaf shed (proved).
 Hypothesis verified along exact trajectories at 167/197/263/349 (κ̄_w(0) = −3/20, −5/18, −26/99, −13/42; max over trajectory = start value).
 NOT an initial-sign criterion (107: +1/42 → curved; 131: −1/8 → flat). Static prediction: shed ⊆ pred 66/70, equal 21/70. 130b: κ̄_w(0) < 0 ⇒ stays negative at 48/48; max at start 68/70 (29, 131 exceptions); 107/109/113 start ≥ 0 and are driven negative. PREDICTION CONFIRMED (130c, 200k steps at 131 and 71): the bridges decay monotonically (131: 4e−6, 9e−9, 9e−5 of max), κ̄_w < 0 at every step, but κ̄_w → 0⁻ like −55/n — fixed point Ricci-flat, b₁ ≤ 3 criterion intact; leaves die geometrically in the curved phase and algebraically in the flat phase (width reading [I]).

119. **Second mechanism (receipt 131):** 15/22 non-leaf sheds are conductor-2/3 orders (−12, −16, −28, −27) adjacent to their maximal-order force-ring leaf; 7 unexplained at 109/269/347 where the fingerprint identification collides (three vertices ↔ one j(−163) mod 269). Written §4.6.7 + letter.

120. **Colour balance = the vacuum's balanced shed (receipt 132):** 167 sheds ω, i, √−7 with trace 3+1 (also 311, 383); leptons shed unbalanced subsets (197 ω; 263 ω+i; 349 √−7+cover). NOT unique to the leptons (ω alone at 137/233/281/317/389 etc.) — the surgery classifies, the masses select. Written §4.6.7 block, §4.6.3 pointer, letter. Observation (circular, recorded): H ∈ {17,23,29} ∧ defect type picks 197/263/349 uniquely (191/199 and 269/271 have other sheds).

121. **Three generations as three defect types (Tom's question, receipt 132 table):** dominant rings ω (3), i (4), √−7 (7) in mass order; shed trace 0, 1, 2 (vacuum 3); ℤ[φ] real → no fourth. Written as a candidate route on §4.9's open problem at identification grade with the circularity and the 1-in-6 chance stated.

122. **Mass-free selection chase (133/133b):** vacuum selected by one rule (golden ∧ balanced ∧ curved → {167, 383}; 383 has H = 33 = n_c β₀, data); leptons reproduced only by per-level criteria (197: H=17 ∧ golden absent; 263: H=23 ∧ p ≡ 11 mod 12; 349: H=29) — NOT a selection principle; single rules give 11–14 primes. Golden factor present at {23, 67, 107, 167, 191, 199, 251, 383}. Written §4.6.7 + letter.

123. **Defect type is arithmetic (134/134b):** present force-ring cells == shed force rings at 50/50 curved primes; type = (p mod 12, (p/7)); levels: vacuum (both, inert), e (ω, split), μ (both, split), τ (neither, inert). Golden primes < 1000: 23,67,107,167,191,199,251,383,461,499,677; vacuum class {167,251,383}, muon class {23,107,191}; no fencepost in the e or τ classes. REFUTED before writing: 'golden ⇒ p ≡ 3 mod 4' (461, 677).

---
**Session end, 2026-09-05 (late): GR / gravity status — and we stopped here.** Tom: "you're spun" after receipts 132–134b; chasing stopped.
- Stands as theorem: Lemmas A, B, L; Theorem P; the three Kerr/CFT closed forms. Stands as computation: κ* = −0.2176 fixed point (Einstein,
  Λ < 0, not a framework number), ρ = 0.9936, phase criterion b₁ ≤ 3 (70/70), leaf law (51/51), persistence (48/48 + long runs), shed law,
  defect type = corner class (50/50), vacuum selected mass-free ({167, 383}).
- Identification only: surgery = attractor flow (radial BPS eq., not Einstein's field equations); J_i = 15; the particle/resonance readings;
  generations as corner classes. Do NOT present any of these as derivations.
- Open, unchanged tonight: the field equations with sources (no valid matter density yet), the continuum Λ, the global basin, b₁ ≤ 3 as a
  theorem, a lepton-level selection principle.
- Letter §1: the late paragraphs (notebooks 132–134b: colour balance, generations, selection chase, corner classes) are data + readings and
  may be trimmed at Tom's discretion; the Kerr/CFT, attractor, Theorem P and phase-criterion paragraphs are the substance.
- Uncommitted: receipts 105–134b, chapter edits (Ch3, 4, 5, 9, 11, 12, 13), letter, flags 70–123, ledger E. Commit on Tom's word only.

124. **Grep-the-thesis corrections (Tom, session end).** (a) Joint 1 (J_i) is answered in Ch11 §11.6.6: J = ħ per Planck cell [T] × 15 constituents ⇒ ΣJ = 15ħ ⇒ Σc_i = 12 = Z_A total, J_i = 5, c_i = 4 per plane, D = −20; the 36 reading withdrawn (§4.1.4d, §4.9, letter updated; flags 91/104's 'J_i = 15 per plane' superseded). (b) The selection chase (133/133b, flag 122) missed Ch5 §5.4.5's curve route — a mass-free selection principle DOES exist in the thesis; §4.6.7 and the letter corrected. (c) Ch15 §15.10.6 'Phase 2 eternal EM breathing' = the interval-50 limit cycle (122b); the exact map converges — Ch15 stale, flagged only; precision in §4.6.7 Obs. E. (d) Flow parameter = radial depth (FKS), time = Ward mode (Ch11 Pillar 1): consistent, noted. (e) Gap 1 (a genuine matter density) still stands; Ch12's 'Kerr stress tensor' lead is about factors of 2, not a density.

125. **Letter §1 audit (Tom: 'how does it read'):** the tonight-added run (¶ at lines 157–215, ~5,500 words) reads as a lab diary with internal narration ('tonight we tested', 'made sure', 'one correction to ourselves', 'a pattern we checked and dropped'), the three programme paragraphs split apart, and data paragraphs (127–134b) in §1. Seven inconsistencies repaired now (36 → 12 per Ch11; 'two quantisations not decided' → decided; S⁷ horizon in ¶18; 131 'nothing shed'; L₀ at J = 5; ΣJ = 15ħ wording). Thesis §4.1.4d item (iv) aligned. RESTRUCTURE PROPOSED, awaiting Tom: collapse the run to ~7 present-tense paragraphs (closed forms + Ch11 quantisation; the loop; attractor flow with Lemmas A/B/L, Theorem P, κ*; phase criterion + shed law + corner classes; For you and Latham; For Nima; For Hartnoll; what is open) and move notebooks 127–134b to §11.

126. **'The gap grows under the flow' — verified in one convention, false in the other (135/135b).** Upper gap 3 − λ₂: 0.361 → 0.721 → 0.880 (Ch15's normalised-Laplacian claim stands). Absolute (Deligne) gap: 0.361 → 0.103 → 0.059 — λ_min driven −2.549 → −2.941 toward the photon's mirror −3; core keeps odd cycles (girth 4). Tom's email to Turok's group used the Deligne phrasing — the write-up must state the upper-gap version and name the mirror mode (ghost parity at the fixed point, [I]). Ch7 §7.7.1k0h item 5 precision added; Ch15 stale (flag only).

127. **Pared note drafted: `5_note_for_turok_pared.md` (v0.1, 3,366 words, 2026-09-05).** Frame = Turok's programme; spine = the seam (corners, Condition 1, the two moduli, the Kohnen sentence), Turok↔Hartnoll (walls, parity = root number, four trace-formula terms, the boundary conditions on the same cells), Turok↔Arkani-Hamed (the dictionary, AHO's real part, the composite theorem), the cell (closed forms, J = ħ per Planck cell ⇒ Σc = 12, the surgery yield, the attractor flow with Lemmas A/B/L + Theorem P, κ*, the tower facts 97/97, 70/70, 51/51, 48/48, 50/50), the §5 example (Ward, Deligne, Krein, the fixed point opening the upper gap 0.36 → 0.88 and driving λ_min → −2.94), status, 7 questions, cited notebooks. Present tense, tiers, no diary, no retractions; 36 and the Münch chain absent; the 50k-word working document untouched. Addressed to Neil, Franz, Sam, Maegan (thread of 2026-08-30 – 09-03); Boyle not addressed.

128. **Heegner census off-by-one (audit 2026-09-07, notebook 147).** Receipt 141's own table: 30 non-torsion Heegner points below 200 = 26 unit multiples + 2 `√5` (−120, −148) + 2 doublings (−163, −187). The prose "27 of 30 … one is 2 times it" in Ch7 §7.3.1b (×3), `THE_PICTURE`, `CHECK_CHEMICAL_HEIGHTS` A14/B6, `CLAUDE.md` and the write-up §2/Link 7 was off by one; all corrected 2026-09-07.

129. **`φ` for `φ²` (audit 2026-09-07).** Write-up §2 and Link 7 said the heights at `D = −15` are in ratio `1/φ, φ` to `D = −20`; the heights scale by `|σ(c)|²`, so the ratios are `1/φ², φ²` and the points are in ratio `1/φ, φ` (Link 14's table had it right). Corrected in place.

130. **Surgery tables carried the 50-step values (audit 2026-09-07).** Write-up §5 tower table and §7c quoted `10/0` at 107 and `15/2` at 197; the exact map (notebook 123, flags 107/111) gives `7/3` and `16/1`. An exact-map row added to the table, both prose sites corrected; 'sheds exactly q = 2 at every particle level' corrected to 263/349 two, 197 one.

131. **Candidate A re-tiered (audit 2026-09-07; flag 116; receipt `04_substrate/sage/64`).** Write-up §7, §2c row, §5 table/text and Q2 presented the Deligne ⇒ Ramanujan ⇒ Li–Yau ⇒ Münch chain as "every link a published theorem [T]". Re-tiered to [C] for the measured monotonicity; the exact statement underneath is the reversible dissipation identity `dR/dt = −½Σc_ij(f_i−f_j)²/(f_if_j)` over ℚ (five trials exact) [T]. Applied at all four sites.

132. **Two non-backtracking sequences and the sign of `log ζ` (audit 2026-09-07; receipt `10_sm/14`).** Write-up §7 Q4, §7b (×2) and §6 conflated the Ihara count `4, 5, 10, 13, 24, 83, 144, …` with the framework's `Tr p_k(B) = 4, 20, 18, 38, 60, 144, …` and wrote `ζ⁻¹ = exp(+Σ)`; corrected to `exp(−Σ)` with both sequences named. §4c's 'Euler product over prime cycles' given its exact form at 167: the directed linear determinant, prefactor `15/2` on the pencil.

133. **Gravity status (audit 2026-09-07, coordinator's item).** Write-up §9 quoted the local `−0.26` probe as a standing negative; Ch11 §11.6.8d withdrew it 2026-09-05 (density ≡ 3 − S_vv), and Ch4 §4.6.7 Lemma A/Theorem H hold the lattice-exact vacuum Einstein equation with Λ = κ*. §9 bullet replaced; §7c cross-reference added; open list extended to the chapter's own.

134. **§11 description errors and unverified precisions (audit 2026-09-07).** Notebook 140's description claimed a Fock rebuild, four levels for the departure and one control; the file has the pencil at four levels, the departure at three, two controls, no Fock block (the Fock rebuild is notebook 164, `1.5×10⁻⁶⁷`). Link 17's 'forty digits' → 'checked to 10⁻⁴⁰ at 200 bits'; notebook 146's 'q ≤ 97' → 'q ≤ 61 as saved'. Same corrections in Ch7 §7.3.1c and Ch4 (xvii).

135. **Register and terminology sweep (audit 2026-09-07).** Two 'temperature' uses of ours (Link 13 ×2) and one in §11 (notebook 138's description) replaced by cost per flip / depth in bits; ten internal-retraction narrations (§1 ×7, §2, §6b ×2, §7b, §9) rewritten in the present tense with tiers; the reading path's 'thirty-two questions' → thirty-eight and item 21 added; §11's '58–114' → '58–147'. Recorded here per the register rule; the write-up carries present-tense claims only.

136. **α⁻¹ at 400 bits — two values in the receipts (audit G6, 2026-09-07).** `06_alpha/sage/14` and `10_sm_lagrangian/sage/11` print `137.035999083999996628…`; `05_brandt_hamiltonian/sage/33`, `13_engagements/sage/06`, `13_engagements/sage/10` and the main session's own 300-bit recomputation on the exact characteristic polynomial print `137.035999083999997850…`. Exact roots and double-precision roots agree to 21 places on the second value, and the two receipts' δ agree to 20 places, so the 1.2×10⁻¹² gap is not eigenvalue precision or δ; **Cause found 06:55:** the two receipts print with Python's `"%.30f" % x`, which converts a Sage `RealField(400)` number to a double before printing; `137.035999083999996628335793502629` is exactly the nearest double to the true value. Their 400-bit computations are right (same roots to 10⁻¹²¹, same fixed point …9785 when printed with `.str(digits=)`); only the printed string is double precision. Twenty receipts use `%.Nf` on Sage reals (list in the session memory); none of their printed digits beyond the 16th may be quoted until reprinted. 06/14 and 10/11 patched and rerun 2026-09-07; the rest flagged, not edited. The write-up quotes twelve digits, unaffected.

