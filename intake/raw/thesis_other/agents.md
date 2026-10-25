# agents.md — building the background chapters (Ch 2 = physics, Ch 3 = math)

**This is the working doc + tracker for the background build.** It holds (1) the instructions
and per-section workflow, (2) the reading list (per section: which thesis sections to
understand + which `Refs/` references to pull and cite), and (3) the tracker. It supersedes
the scratch refmaps (folded in here; scratch removed). Update the tracker after every section.

Built 2026-05-28 from a full read of Ch 4 (substrate, 1686 lines) + four parallel
reference-mapping agents that read where each reference is *used* across Ch 4–13 and inventoried
`Refs/papers/` (~99 author-year PDF+MD), `Refs/notes/`, and `bibliography/refs.bib` (~56 keys).

---

## 0. The diagnosis (why this work exists)

The background read **physics-weak**: Ch 4 (and 5–13) assume the reader knows rotating &
higher-D black holes, the black-holes-are-particles amplitudes program, emergent/induced
gravity (the world-crystal lineage), the condensed-matter vacuum (primon gas, chemical
potentials, Bose-Einstein/blackbody), time crystals, BPS attractors, lattice gauge theory,
QFT/QED/QCD/QM, and the lattice/quasicrystal/jitterbug machinery — but the current Ch 2 (SM
observables) and Ch 3 (modular/lattice math) teach almost none of it.

**Fix:** keep 13 chapters. **Ch 2 = physics background** (observables + the physics we build
from). **Ch 3 = math background** (deepened). No renumber of Ch 4–13. *(If Ch 2 grows past
~55pp, split physics-foundations into its own chapter later — a dir rename + STUB edit; the
semantic-label discipline absorbs it. Flag for Tom.)*

---

## 1. The per-section workflow (the loop — do these in order, one section at a time)

For each section in the tracker:

1. **Understand the thesis.** Read the framework chapter section(s) this background *serves*
   (listed per section below) so the background is scoped to *real usage*, not a guessed list.
   Read in full — never section-sample (the #1 failure mode).
2. **Pull the data.** Open the actual `Refs/papers/<key>.md` (and `.pdf` for equations) for the
   references this section cites. Verify the claim against the source. For PDFs not held, fetch
   (see §3 global actions) or mark the cite as text-only with a VERIFY tag — **never fabricate
   bib fields** (author/year/title/venue) from a prose paste.
3. **Write the background.** Long-form, tier-marked, story-shaped (open with THE QUESTION,
   close with the FORWARD CONNECTION). Picture-first then formal anchor. Non-compressed.
4. **Integrate into the thesis.** Edit the actual `02_*/chapter.md` or `03_*/chapter.md`.
   Use semantic labels (`sec:`, `eq:`, `thm:`, `[@key]`), never literal numbers. Turn every
   prose-name citation into a real `[@key]` (adding the bib entry per §3 if needed).
5. **Lean check (don't forget it).** Does the section state any *framework-integer identity*
   (a walk count, a Brandt trace, a det, a class number, a dimension equation)? If yes:
   (a) if it's ALREADY attested in a Lean module, that's fine — background prose need not cite
   Lean (Ch 2/3 style), but note the module in your assembly notes so coherence is tracked;
   (b) if it's a NEW integer identity not yet in Lean, flag it for a port to
   `lean/Framework/<Area>/<Theorem>.lean` (Sage owns the heavy compute; Lean attests the cheap
   integer artifact — `native_decide`/`decide`; memory `feedback-sage-owns-brandt-pipeline`).
   The physics-background sections (§2.8–2.12) introduce no new integer claims (all are already
   attested — see the 2026-05-28(d) log); the **math sections §3.2/§3.3/§3.4/§3.8 are the ones to
   watch** (Deligne bound, Brandt construction, Ihara zeta, walk-count/contraction identities).
6. **Update the tracker** (this file): mark the section, log what landed + any new gap found,
   and tick the global-action items you completed.

**Pace does not matter.** One section per session is fine. Slow + complete beats fast + wrong.

---

## 2. Discipline (non-negotiable — from CLAUDE.md + memory)

- **Non-compression.** Preserve the thinking/insights/alternatives. Length is not the enemy.
- **Tier discipline.** theorem / computation / identification / retracted — mark every claim.
  Background facts (published theorems, textbook physics) are *theorem-grade*; the framework's
  *reading* of them is *identification-grade*. Don't promote.
- **Story.** Three scales (book arc / chapter arc / section beats). Background chapters are
  Act 1 — set up the question, give the machinery, survey prior work fairly.
- **Verify against the PDF, not the `.md` paste.** Never fabricate bib data. Uncertain → VERIFY.
- **Scientific register, no grandiose labels.** Describe a reference's role, not promotionally.
- **Cross-check retractions** (`scratch/_global/retractions.md`): R2 (V♮ adelic / Monster route)
  → §3.7 presents moonshine as *background*, not the framework's RH route; R5 (Monster
  double-copy) → `borsten2015` is fine as octonion/Fano background, the retracted bit is a
  specific Monster-double-copy claim; the §4.3.2 "golden angle 137.5° / Regge 7.356°" numerology
  is retracted → §3.5 must not resurrect a degree-valued α (real α⁻¹ = walk count 144−7).

---

## 3. Global reference actions (cross-cutting — do each as you hit the section that needs it)

Maintain `bibliography/refs.bib` and `Refs/` as you write. Grouped by action.

### 3a. BIB HYGIENE (fix first — they corrupt the audit)
- [ ] **DEDUP `ahh2017` ≡ `arkanihamed2017`** (same paper, JHEP 2021, arXiv:1709.04891; cited
  under both keys across Ch1/4 vs Ch8/10/11). Unify to `ahh2017`; update the other chapters' refs.
- [ ] **`mummery2025` key ≠ held file `mummery2025b`**; held title "Black hole supercolliders" vs
  bib "Black holes as natural particle accelerators" — VERIFY published title, reconcile key↔file.
- [ ] **`coldea2010` (cited, no PDF) vs `coldea2011` (held, not in bib)** — VERIFY whether 2011 is a
  distinct longer version; pick the canonical cite, add `file=`.
- [ ] **`guica2008` vs prose "GHSS 2009"** — pin one year when bibbing.
- [ ] Remove duplicate `Refs/notes/quantum_field_theory.md` (= the held `papers/srednicki2007`).

### 3b. BIB ADDS — HELD papers not in bib (turn prose-names into `[@key]`)
- [x] **`schimmrigk2025`** (PLB 864 2025, "Special Fano geometry from Feynman integrals") — DONE: bibbed, cited §2.12 (also keys the 4× Ch 9 §9.5.4/§9.5.6 uses).
- [x] **`srednicki2007`** (QFT textbook), **`weinzierl2022`** (Feynman Integrals) — DONE: both bibbed, cited §2.12.
- [x] **`wilczek2012`** (Quantum Time Crystals) — DONE: bibbed, cited §2.11.
- [~] Lattices/QC: `cohn2016` ✅ DONE 2026-05-29(h) (Annals 185 2017, bibbed + §3.4.3 [@cohn2016]);
  `dechant2016`/`dechant2016b`/`corradetti2023`/`boyle2026`/`fang2016` done in §3.5 (2026-05-29(e)).
  REMAINING: `moxness2014`, `fang2024`.
- [~] Exceptional/octonions: `todorov2018` ✅, `todorov2019` ✅ (SM subgroup + triality→Yukawa),
  `duboisviolette2016` ✅, `furey2014` ✅ (3 generations from Cl(6)), `furey2018` ✅, `marrani2020` ✅,
  `lisi2007` ✅, `distler2009` ✅ — all bibbed + in Ch 3 §3.6.5 (the octonionic-SM survey; furey2014 +
  todorov2019 folded 2026-05-29(h); the rest in 2026-05-29(f)). SKIPPED as padding: `todorov2018b`
  (Borel–de Siebenthal, overlaps todorov2018), `furey2016` (review). REMAINING:
  `gresnigt2023`/`gresnigt2026`, `vogan2007`, `brundan2002` (VERIFY relevance), `wybourne` (VERIFY year).
- [x] Moonshine: `borcherds1996` ✅ + `duncan2009` ✅ + `maloney2007` ✅ + `maloney2020` ✅ DONE
  2026-05-29(h/i) — all bibbed + surveyed in Ch 3 §3.7.4 (`sec:moonshine-machinery`); borcherds also
  wired into the MAIN BODY (Ch 13 §13.3 cites [@borcherds1996] + back-refs the background). VERIFY-which
  resolved: maloney2007 = 3D-gravity partition fn (moonshine-relevant), maloney2020 = Narain averaging.
  R2/R5 honored throughout (background only, not the Monster/V♮ RH route).
- [ ] BH/Kerr-CFT: `hollands2014`, `bjerrumbohr2026`, `guica2008`, `witten2007`, `bredberg2009`,
  `compre2012`; `guevara2026` (→ reassign to QFT/Ch9, it's gluon amplitudes); `laca2010` (optional, §2.B.6 phase-transition wing).

### 3c. BIB ADDS — prose-name-only classics (need NEW entries before they can be `[@key]`)
- [x] **Ferrara-Kallosh-Strominger 1995** (attractor mechanism, PRD 52 R5412) — DONE 2026-05-28: PDF fetched (Refs/fetched/ferrarakalloshstrominger1995.pdf) + bibbed `[@ferrarakalloshstrominger1995]`; cited in §2.8.5. (Also pulled same day: jacobson1995, verlinde2011, bcj2010, barcelo2011 → Refs/fetched/, bibbed, cited in §2.9.)
- [ ] **Brown-Henneaux 1986** (CMP 104 207) — prose-cited 2× (Ch 12).
- [ ] §3.6 classics, all prose-name-only: **Cartan 1914** (G2=Aut O), **Klein 1879** (|Aut Fano|=168),
  **McKay 1980**, **Barton-Sudbery 2003**, **Freudenthal 1954 / Tits 1966 / Springer-Veldkamp 2000** (Magic Square),
  **Niemeier 1973 / Conway 1969** (Niemeier/Leech).
- [x] **Ogg 1975** ✅ DONE 2026-05-29(i) — Playwright/Chromium fetched the PDF from Numdam (open
  access, `SDPP_1974-1975__16_1_A4_0.pdf`) → Refs/papers/ogg1975.{pdf,md} (converted via pdf_to_md.py);
  bibbed `[@ogg1975]` (fields CONFIRMED from PDF: tome 16 no.1 1974-75 exp.7 p.1-8) + prose-names
  upgraded in Ch 3 §3.7.1 + Ch 13 §13.1.4. (Bonus: Ogg's own Fricke fixed-point formula = the one in
  the new Sage receipt's check E.) **Boyle 2020** ✅ DONE 2026-05-29(h). **Schimmrigk-Kharel-Lynker
  2008** (Ch 9 §9.5.1 C₂-motive) — REMAINING.
  - NOTE: **`conwaynorton1979` PDF is NOT obtainable open-access** — Wiley/Oxford paywall it (403 +
    Cloudflare via Playwright) and the only open copy (CiteSeerX doi 10.1.1.103.3704) is server-side
    truncated at exactly 1 MiB (0-page corrupt PDF; deleted, not kept). The bib entry exists and is
    cited fine by prose; future sessions should NOT re-attempt the fetch. New tool added this session:
    `scripts/fetch_browser_pdfs.py` (Playwright/Chromium fallback for pre-arXiv / browser-gated PDFs,
    saves straight into Refs/papers/; run with the miniconda python that has playwright).
  - [x] **Gannon 2006** ✅ DONE 2026-05-29(i) — Tom supplied the PDF (arXiv:math/0402345v2); moved to
    Refs/papers/gannon2006.{pdf,md}, bibbed `[@gannon2006]` (Bull. LMS 38 (2006) 1-33, CONFIRMED from
    PDF), cited Ch 3 §3.7.2 (the **open-access substitute** for the gated conwaynorton1979 — McKay
    196884=196883+1, Griess algebra, genus-zero/Hauptmodul property, V♮, Borcherds Fields Medal).
    **READ IN FULL §§1-6 (Tom caught me citing it from a grep, not a read — #1 rule).** The read
    (a) FIXED a wrong section-cite (`§2.3`→`§2.2` for genus-0⇒Hauptmodul + `§3.1` for "McKay-Thompson
    series ARE Hauptmoduls" = the Conway-Norton conjecture); (b) earned a real web-connection now added
    to §3.7.2: McKay's **6-transposition → affine Ê₈** marks {1,2,2,3,3,4,4,5,6}, Baby Monster →
    F̂₄, Fischer Fi₂₄′ → Ĝ₂ (Gannon §3.2) — moonshine independently produces the framework's
    E₈⊃F₄×G₂ triple; tier-marked [theorem] (numeric, unexplained) / [identification] (causal reading),
    with the **R5 boundary made explicit** (this is the transposition/affine-Dynkin fact, NOT the
    retracted c=12↔c=24 Monster double-copy). (c) Noted a DIFFERENT "15" in Gannon (15 of Co₀'s 202
    conj-classes fail to give Hauptmoduls, §3.4) — must NOT be conflated with the framework's 15
    (supersingular count / Ogg primes); not cited, flagged here so nobody conflates later.

### 3d. PDF FETCHES — in-bib but no PDF held (`scripts/fetch_ref_pdfs.py`; verify note= vs PDF)
- [x] **`deligne1974`** — DONE 2026-05-29: PDF fetched from Numdam (PMIHES_1974__43__273_0) → Refs/fetched/deligne1974.{pdf,md}; bib verified (Publ. Math. IHÉS 43, 273–307). Also fetched: `mow2014` (arXiv:1410.0239). REMAINING §3d tail: number-theory spine + BH/GR (mostly pre-arXiv), `matsuuraohta2022` (need arXiv id), and pin Koca for §4.5.1.
- [ ] Number-theory spine: `eichler1955`, `pizer1980`, `jacquetlanglands1970`, `brandt1943`,
  `hashimoto1989`, **`matsuuraohta2022`** (Ch 10 capstone), `deuring1941`, `shimura1971`, `serre1979`.
- [ ] BH/GR: `bpt1972` (most-used GR paper), `bardeen1970`, `myersperry1986`, `mow2014`, `pacheco2023`, `newmanjanis1965`.
- [ ] Emergent: `sakharov1967`, `kleinert1987`, `kleinert2005`, `julia1990`, `coldea2010`.
- [ ] Lattices/QC: `elser1987`, `conwaynorton1979`, `hales2005`, `bannai1981`, `ljunggren1963`, `cohn1964`.

### 3e. ACQUIRE — genuinely missing references (not held, not in bib; the real content gaps)
- [ ] **Stat-mech text** (Pathria-Beale or Kardar) — *HEADLINE physics gap*: grand-canonical ensemble,
  chemical potentials, Bose-Einstein, Planck blackbody, BEC, Wien (§2.B.6; Ch 4 §4.6.5, Ch 12 lean on it, can't cite).
- [x] **Conway-Sloane SPLAG** — DONE 2026-05-29(h): manual `@book{conwaysloane1999}` added (Grundlehren
  290, VERIFY edition — it's Grundlehren, not GTM); wired into §3.4.3 + Ch 4 §4.4.4 (2 prose-names → [@key]).
- [ ] **Fuller jitterbug**: Fuller *Synergetics* 1975 + Verheyen 1989 ("complete set of jitterbug transformers") — §3.5, no primary cite anywhere.
- [ ] **Crystallographic restriction**: Coxeter *Regular Polytopes* or Schwarzenberger 1980 — §3.5 / Ch 11 §11.6.2 (promoted to an `insight:` label).
- [ ] **Modular forms text** (Diamond-Shurman) + **Eichler-Selberg trace** (Zagier 1-2-3) — §3.2.
- [ ] **Quaternion algebras** (Voight GTM 288, open access) — §3.3.
- [ ] **Functional analysis** (Rudin, Banach FP) + **Matrix analysis** (Horn-Johnson, Perron-Frobenius) +
  **Ihara-zeta/graph** (Terras 2011, Ihara 1966, LPS 1988) — §3.8 (new section).
- [ ] **Lattice gauge** (Montvay-Münster / Gattringer-Lang) + **BMW lattice-QCD/HVP** (Borsanyi 2021 Nature 593) +
  **constructive QFT** (Glimm-Jaffe; Osterwalder-Schrader 1973/75) — §2.B.8 / Ch 9.
- [ ] **QM text** (Sakurai or Weinberg) — §2.B.9.
- [ ] **GR text** (Wald / MTW / Chandrasekhar BH) — §2.B.2. **Large-D BH** (Emparan-Suzuki-Tanabe) — §2.B.3.
- [ ] **BKL primary** (BKL 1970 Adv. Phys. / Damour-Henneaux-Nicolai) — §2.B.6.

---

## 4. Ch 2 — Physical background  (file: `02_background_sm_precision/chapter.md`)

> Three movements: **A** what we explain · **B** the physics we build from (the new, load-bearing
> part) · **C** prior attempts. A & C ≈ the current Ch 2; B is mostly new. When integrating,
> read the current chapter first to slot Part B and renumber via labels.

### Part A — The Standard Model and its unexplained parameters  *(≈ current §2.2–2.6, mostly written)*
- [ ] **§2.A** SM in brief; α & precision (Cs/Rb 5.5σ); lepton g−2 (electron/muon); strong sector
  (Λ_QCD/α_s/glueballs); masses/mixings; Λ. **Understand:** Ch 6 (α), Ch 7 (masses), Ch 9 (strong).
  **Pull/cite:** `pdg2022`, the α-measurement + g−2 keys (already cited in current Ch 2). **Gaps:**
  `chen2006glueball`/`fermilab2023muon` uncited — wire into §2.A.5/Ch 9. *Status: drafted, audit cites.*

### Part B — The physics the framework is built from  *(NEW — the priority work)*

- [x] **§2.B.1 — The emergent / condensed-matter stance.** ✅ WRITTEN + INTEGRATED as Ch 2 **§2.7**
  (`{#sec:emergent-stance}`), 2026-05-28. Lineage Sakharov→Kleinert→Li→framework + Julia primon-gas
  wing; tier-marked (published = theorem, framework's crystal = identification); "what we do not
  claim"; forward-refs to §2.8–2.12. All 4 refs (`sakharov1967`, `kleinert1987`/`kleinert2005`,
  `binli2026`, `julia1990`) already in bib — **no bib edit needed**. Title→"Physical Background…";
  §2.1 scope added; tail bumped (prior-attempts→§2.8, forward→§2.9, summary→§2.10).

- [~] **§2.B.2 — Rotating black holes (Kerr, extremality, ergosphere, orbits).** [DRAFTED → §2.8 staging, Agent A] *Understand:* Ch 4
  §4.1.5 (BPT orbits — the `{1,2,4,9}` radii, ISCO, frequencies/periods). *Pull/cite:* `bpt1972`
  (the radii), `bardeen1970` (the period Ω(r)); a **GR textbook** (Wald/MTW/Chandrasekhar) for
  ergosphere/frame-dragging/Boyer-Lindquist. *Gaps:* bpt1972 + bardeen1970 no PDF (3d); no GR text (3e).

- [~] **§2.B.3 — Higher-D black holes (Myers-Perry, multi-spin, large-D, spacetime crystal).** [DRAFTED → §2.8 staging, Agent A]
  *Understand:* Ch 4 §4.1.2 (why d=8, golden 1/√5), §4.1.3 (rank SO(7)=3 ⇒ 3 spins), §4.6.4
  (Ecker-Grumiller). *Pull/cite:* `myersperry1986` (THE solution), `ecker2026` (held — spacetime
  crystal, qualitative-only), a **large-D** method cite (Emparan et al.), optionally `hollands2014`
  (MP instability — honest counterweight). *Gaps:* myersperry1986 no PDF; no large-D cite (3e).

- [x] **§2.B.4 — Black holes as elementary particles (the amplitudes program).** ✅ INTEGRATED as Ch 2 §2.8 (sec:black-holes-as-particles), 2026-05-28 (Agent A draft, assembled by Agent B). *Understand:* Ch 4
  §4.1.8 (the amplitudes anchor — the densest, strongest external grounding). *Pull/cite:* `ahh2017`
  (no-go), `aho2020` (minimal coupling = Kerr; held), `gov2018` (spin exponentiation; held),
  `newmanjanis1965`, `kmoc2018` (classical observables; held), `mow2014` (Kerr-Schild double copy),
  `pacheco2023` (extremal non-evaporation), `mummery2025` (natural accelerators; held), `borsten2015`
  (Fano/gravity=gauge²; held). *Gaps:* DEDUP ahh2017 (3a); mow2014/pacheco2023/newmanjanis1965 no PDF (3d).

- [x] **§2.B.5 — Emergent & induced gravity (the world-crystal lineage).** ✅ INTEGRATED as §2.9 (Agent B; verified vs Ch 4 §4.6.1 + Ch 12) *Understand:* Ch 4 §4.6.1
  (the arrow; the lineage), Ch 12 §12.2 (elastic-modulus duality, bulk=gravity/shear=EM). *Pull/cite:*
  `sakharov1967` (induced gravity), `kleinert1987`+`kleinert2005` (world crystal, defects=curvature),
  `ledner2021` (SLFT, VE=cuboctahedron), `binli2026` (chronon, universal cone), `borsten2015`/`mow2014`
  (double copy for the depth-doubling). Pays off in Ch 12 §12.1.2 (−47 thermal rung, 214−47=167).
  *Gaps:* sakharov/kleinert/julia no PDF (3d).

- [x] **§2.B.6 — The condensed-matter vacuum (primon gas, chemical potentials, blackbody).** ✅ INTEGRATED as §2.10 (Agent C; verified vs Ch 5 §5.5.5 + Ch 4 §4.6.5)
  *Understand:* Ch 5 §5.5.5 (Theorem 1.6.K, Ihara=Hartnoll-Yang primon gas — the keystone), Ch 4
  §4.6.5 (exact Bose-Einstein/blackbody Z_p), Ch 12 §12.1.2. *Pull/cite:* `julia1990` (coined primon
  gas), `hartnoll2025` (conformal primon gas / BKL; held), `matsuuraohta2022` (Ihara=lattice-gauge
  partition fn), a **stat-mech text** (grand-canonical/Bose-Einstein/Planck/Wien/BEC), a **BKL**
  primary. *Gaps:* **stat-mech text = HEADLINE gap (3e)**; no primary BKL (3e); matsuuraohta no PDF (3d).

- [x] **§2.B.7 — Time crystals.** ✅ INTEGRATED as Ch 2 §2.11 (sec:time-crystals), 2026-05-28. Refs DONE: `wilczek2012` bibbed; `zaletel2023` (arXiv:2305.08904) + `liu2024` (arXiv:2402.13657) PDFs fetched → Refs/fetched/ + bibbed + prose-names upgraded to `[@key]`; `coldea2010` already bibbed (held PDF Refs/papers/coldea2011.{md,pdf} is the same Science-2010 paper). *Understand:* Ch 4 §4.6.5 (time-quasicrystal reading), Ch 11 §11.6.4
  (DTC honest boundary — framework is a φ-quasicrystal, NOT a periodic Floquet lattice; cat-state
  pairing fails at 167). *Pull/cite:* `wilczek2012` (founding; held, un-bibbed), `coldea2010`/`coldea2011`
  (measured E8 spectrum in CoNb₂O₆, m₂/m₁=φ — the lab anchor), `zaletel2023` + `liu2024` (DTC review +
  Rydberg subharmonics; held as notes, need keys). *Gaps:* wilczek2012/coldea reconcile (3a/3b);
  zaletel/liu need keys + VERIFY (3c).

- [ ] **§2.B.8 — QFT essentials (path integral, Γ_eff, β-function, QED, QCD, lattice gauge).**
  *Understand:* Ch 9 (strong/YM/QED), Ch 10 §10.1 (Γ_eff). *Pull/cite:* `srednicki2007` (held QFT text),
  `weinzierl2022` (held, Feynman integrals), `schimmrigk2025` (held, Picard-Fuchs C₄/C₃=−φ),
  `matsuuraohta2022` (lattice-gauge/Ihara). *Gaps:* add bib for srednicki/weinzierl/schimmrigk (3b);
  no lattice-gauge monograph, no BMW lattice-QCD, no Glimm-Jaffe/OS (3e).

- [ ] **§2.B.9 — QM essentials (Hilbert space, Born rule, spin-½/double cover, path integral).**
  *Understand:* Ch 11 (QM from flips). *Pull/cite:* a **QM text** (Sakurai/Weinberg); spin-statistics →
  `ahh2017`. *Gaps:* no QM text held (3e); held convenience notes only (fineman-wiki, electron_mass_lecture).

- [~] **§2.B.10 — BPS attractors (brief).** [DRAFTED → §2.8 staging, Agent A — merged into §2.8.5] *Understand:* Ch 4 §4.1.8 (cells are BPS attractors),
  Ch 12 §12.1 (Route 3, Moore class-number sum → 48=|Φ(F₄)|). *Pull/cite:* `moore1998` (arithmetic
  attractors; held, fully grounded), **Ferrara-Kallosh-Strominger 1995** (the mechanism — needs bib).
  Optional Kerr/CFT cluster (`compre2012` review, `guica2008` c_L=12=Z_A, `witten2007` c=24 V♮).
  *Gaps:* FKS 1995 not in bib + no PDF (3c); Kerr/CFT cluster held-not-in-bib (3b).

### Part C — Prior attempts and why they fail  *(≈ current §2.7, written)*
- [ ] **§2.C** Eddington / string landscape / anthropics — what each gets wrong; the bar (forced, not
  fitted; falsifiable). *Understand:* Ch 1 §1.4 (claims/skepticism). *Status: drafted, audit cites.*

---

## 5. Ch 3 — Mathematical background  (file: `03_background_modular_lattices/chapter.md`)

> Current Ch 3 already has: §3.2 modular forms/Hecke/Deligne, §3.3 supersingular/Brandt, §3.4
> lattices, §3.5 octonions, §3.6 moonshine, §3.7 Kerr. The deepened plan INSERTS **§3.5
> quasicrystals/jitterbug** (the genuinely thin part) and **§3.8 analytic tools** (new), pushing
> octonions→§3.6, moonshine→§3.7. Renumber via labels when integrating.

- [ ] **§3.2 — Modular forms, Hecke, Eichler-Selberg trace, Deligne.** *Understand:* Ch 5 §5.3, §5.5.2.
  *Pull/cite:* `deligne1974` (the workhorse bound), a **modular-forms text** (Diamond-Shurman),
  **Eichler-Selberg** (Zagier), `shimura1971`. *Gaps:* deligne no PDF (3d); no modular text, no E-S
  subsection (3e); wire `shimura1958` (Eichler-Shimura).

- [ ] **§3.3 — Supersingular curves, quaternion orders, Brandt, Deuring/Eichler/Pizer/JL.** *(written;
  PDFs missing.)* *Understand:* Ch 5 §5.1–5.2. *Pull/cite:* `deuring1941`, `serre1979`, `brandt1943`,
  `eichler1955`, `pizer1980`, `jacquetlanglands1970`, `yang2009` (held); add **Voight** quaternion text.
  *Gaps:* number-theory spine no PDF (3d); no quaternion text (3e).

- [ ] **§3.4 — Lattices & sphere packing.** *Understand:* Ch 4 §4.4 (tower + laminated ladder),
  Ch 12/13. *Pull/cite:* `viazovska2016` (E8 optimal; held), `cohn2016` (Leech; held, not bibbed),
  **SPLAG** (laminated ladder/Niemeier — manual @book), `hales2005`, `bannai1981`, `ljunggren1963`,
  `cohn1964`. *Gaps:* **SPLAG = highest math gap (3e)**; cohn2016 add bib (3b); hales/bannai/ljunggren no PDF (3d).

- [x] **§3.5 — Quasicrystals & the jitterbug.** ✅ INTEGRATED as Ch 3 §3.5 (sec:quasicrystals-jitterbug), 2026-05-29 (Agent B). Inserted before octonions → octonions/moonshine/Kerr/forward/summary bumped to §3.6–§3.10; `make test` green (799 cross-refs resolve). Refs bibbed (HELD, VERIFY-tagged): dechant2016/dechant2016b (E8↔H4 Clifford, b=7 multiplier verified), corradetti2023, fang2016, boyle2026; elser1987/hales2005/ljunggren1963/cohn1964 already bibbed. Fuller/Verheyen + crystallographic-restriction = ACQUIRE (named in prose). Retraction honored (golden-angle 137.5°/Regge 7.356° numerology NOT resurrected). *(THE THIN SECTION — most new writing.)* *Understand:*
  Ch 4 §4.3 (cuboctahedron/jitterbug/FCC), §4.5 (Elser-Sloane E8→H4⊕φH4), Ch 11 §11.6.2 (3/5/8-fold).
  *Pull/cite:* `elser1987` (cut-and-project), `dechant2016`/`dechant2016b` (E8↔H4 Clifford, b=7 multiplier;
  held), `corradetti2023`/`boyle2026`/`fang2016`/`moxness2014` (QC convergence; held), **Fuller/Verheyen**
  (jitterbug), **crystallographic restriction** (Coxeter/Schwarzenberger), Baake-Gähler note. *Gaps:*
  Fuller + cryst-restriction no cite anywhere (3e); elser1987 no PDF (3d); dechant/corradetti add bib (3b).

- [ ] **§3.6 — Exceptional groups & octonions.** *Understand:* Ch 4, Ch 8 (E8=F4×G2, G2=Der(O),
  SU(3)_C=Stab_{G2}). *Pull/cite:* `borsten2015` (Fano/G2/Magic Square; held+bibbed),
  `todorov2018`/b/`2019` (F4=Aut J₃(O); held), `duboisviolette2016` (Albert algebra; held),
  `furey2014`/`2016`/`2018` (division-algebraic SM; held), `distler2009`+`lisi2007` (no-ToE-in-E8 +
  foil; held), `marrani2020`, `vogan2007`. *Gaps:* classical primaries (Cartan/Klein/McKay/Barton-
  Sudbery/Freudenthal-Tits) prose-only, need bib (3c); the octonion literature held-not-bibbed (3b).

- [ ] **§3.7 — Moonshine & Ogg's coincidence.** *(Background only — NOT the framework's RH route; R2.)*
  *Understand:* Ch 13 §13.1.4, §13.3 (Borcherds-Heegner witness), §13.4. *Pull/cite:* `conwaynorton1979`
  (moonshine; no PDF), `borcherds1996` (automorphic products → §13.3; held), `duncan2009` (Rademacher/3D
  gravity; held), **Ogg 1975** (prose-only), Sankaran note. *Gaps:* Ogg 1975 + Conway-Norton no PDF
  (3c/3d); borcherds/duncan add bib (3b).

- [ ] **§3.8 — Analytic fixed-point tools.** *(NEW section — does not exist yet, ~unreferenced.)*
  *Understand:* Ch 6 §6.1 (Banach α-iteration), Ch 5 §5.3 (Perron-Frobenius), Ch 5 §5.5.5 + Ch 13
  (Ihara/graph-RH). *Pull/cite:* **Banach FP** (Rudin), **Perron-Frobenius** (Horn-Johnson),
  **Ihara zeta + graph PNT** (Terras 2011, Ihara 1966, LPS 1988), `hashimoto1989`, `matsuuraohta2022`.
  *Gaps:* whole section unreferenced — all of (3e); hashimoto/matsuuraohta no PDF (3d).

---

## 6. Progress log (append-only; newest first)

- **2026-09-04/05 — the seam session (receipts 80–107, commit c2ba60d6).** New blocks, all additive: Ch4 seam items
  (i)–(xvi) + the direction note after (xv) + the parity/Fricke note after (ii) + claims clause in (ix); Ch5 §5.3.3
  (rank 2, Heegner rungs sentence), §5.5.5 precision; Ch6 §6.4.6 (corner characters; 4×3 table + η), §6.4.7 (Weil
  representation exhibited), §6.6.5 (α on the seam); Ch7 §7.3.1 (arithmetic home; heights at two places; Heegner
  points are rungs; normalisation control), §7.11 open item; Ch11 §11.1 (spectrum of H in the series language +
  precision on the t_k), §11.6.8f fifth register; Ch12 §12.1.3/§12.1.5/§12.3/§12.4.1/§12.5.1 cross-refs; Ch13
  §13.4b.4 seam note, §13.8 open items. Letter v0.47 (33 questions), cover v0.3, flags 47–74, ledger section E.
  Negatives registered (do not re-run): 100 (rhs by corner), 101 (Θ_c/η, off-axis DFT, Brandt corner theta),
  106 (dead-edge rates vs wall forms), 107 (Maass on the cover vs place-2 parameters).
  Afternoon 2026-09-05: receipts 108 (four ramified primes), 109 (all Heegner D < 200), 110 (Kohnen form, GKZ realised,
  census to 5000), 111 (large-D KZ, @parallel, partial by design); Ch4 (xvii)–(xviii), Ch5 §5.3.3, Ch7 §7.3.1 closing paragraph,
  letter §2d + reading-path 20, cover second lead; `_rows.py` RowLog; flags 76–84.

- **2026-05-29 (p)** — Agent A: **CONSTRUCTED + verified the weight-4 joint Hecke structure that
  the orbit-b→F₄(26) bridge needs** (the open core the parallel agent localized in 10_/12_*).
  `experiments/sage/ch13_engagements/13_bridge_sym2_brandt.sage`. The parallel agent (12_*) ruled
  out the naive `T_l^(4)∘L = L∘(B_l⊗ρ_l)` (fixed direction twist) and asked for the weight-4 joint
  structure. **Built it from the actual degree-l isogenies:** each cyclic right subideal `J=β·I_j`
  of `I_i` (Sage certificate) gives the isogeny matrix F (in the **coefficient-tuple basis** — the
  bug in my first pass was using `basis_matrix()`, a DIFFERENT basis than `gram_matrix()`/`basis()`;
  fix = compute the trace-form Gram + F both in `[b.coefficient_tuple() for b in I.basis()]`), and
  the harmonic direction transports **per-isogeny** as `a' = G_j⁻¹ Fᵀ G_i a`. Conjecture:
  `T_l^(4) θ(I_i,P_a) = Σ_{subideals J~I_j} θ(I_j, P_{a'_J})`. **VERIFIED EXACT (residual 0 over ℚ),
  l=3 and l=5, 4 directions × 15 lattices**, behind three gates: (G1) subideal→class counts = Brandt;
  (G2) isometry `Fᵀ G_i F = Nrd(β) G_j` (validates F itself — the d=0 plain-theta gate alone does
  NOT, since it ignores F); (G3) d=0 plain-theta = Brandt commutation. So the bridge co-action is
  NOT a separate SO(4)/Spin twist — it is the **isogeny's own Sym²-action on the directions**
  (per-isogeny entanglement), exactly the Sym²-valued/ℓ-scaled Brandt predicted.
  **TIER (honest, post-today's-lesson):** [computation]-grade — the explicit weight-4 joint Hecke
  structure is constructed and intertwines EXACTLY at l=3,5. This does NOT close
  `open:orbit-b-F4-bridge-full` — that needs the all-l equivariance as a general THEOREM
  (Gross-Eichler) — but it **resolves the parallel agent's localized obstruction** (object unknown →
  object explicit + verified) and ties to the Schimmrigk Q=3 weight-4 special-Fano side (the §9.5.1
  thread). **Did NOT touch §13.2 prose** (parallel agent's active frontier) — receipt only; flagged
  for them/Tom to integrate. make test green.
- **2026-05-29 (o)** — Agent A: **resolved the §9.5.1 √−3-vs-√5 crack (Tom's jitterbug/compression
  insight) + bibbed Hassett & SKL.** Tom's resolution: the lattice jitterbugs (E₈→H₄⊕φH₄, §4.5), so
  √−3 and √5 are not rival labels — they are **different compression shells of one FCC node**:
  **pentagonal (√5) edge, cubic core, hexagonal (√−3, A₂/Eisenstein) shells between**, with
  gravity-compression as the radial/jitterbug coordinate (grounded: §4.3 jitterbug = compression
  ladder octahedron→cuboctahedron→icosahedron; §4.5 the golden H₄/600-cell edge; FCC = ABCABC
  hexagonal layers). So orbit-a (√5, icosahedral edge) and the cubic-fourfold C₂ motive (√−3, hexagonal
  shell — deeper/more compressed) are the **same node at two compression depths**, NOT a
  misidentification. The C₂ radiative *loop integral* probes the compressed Eisenstein shell; the
  electron-state sits at the golden edge.
  • **§9.5.1 RECAST** (the only actual error was "the *same modular form* is the cubic-fourfold motive
    AND orbit-a" — false; they are different forms = different shells): now states SKL Thm 3 correctly
    (√−3-CM, level 27 = n_c³, sym² of wt-2 CM form), marks orbit-a as √5-RM-level-167, gives the
    two-compression-shells [identification], and corrects the old `insight:C2-motive-is-orbit-a` →
    `insight:C2-motive-is-eisenstein-compression-shell`. Line 629 Hassett prose-name → [@hassett2000]
    with the generic-K3-E₈² caveat.
  • **NEW Open Problem `open:compression-theta-correspondence`** (§9.5.1): a precise theta/Howe
    correspondence relating the √−3 level-27 cubic-fourfold motive ⇌ the √5 level-167 orbit-a form —
    the arithmetic shadow of the compression. **Checked it doesn't already exist** (Tom asked): the
    thesis's existing theta machinery is the orbit-b→F₄ harmonic theta lift 0→2 (§13.2/§5.5) and the
    Borcherds level-167 singular theta lift (§13.3) — this √−3↔√5 one is NEW, a sibling of the
    orbit-b→F₄ lift, not a duplicate.
  • **Bibbed:** hassett2000 (Compositio 120 (2000) 1-23), kharel2008 (Fields Inst. Commun. 54 (2008),
    arXiv:0908.1256). 112 bib entries, make test GREEN (856 cross-refs).
  • Lean E₈²/CP³ port still HELD (the §9.5.1 story is now corrected; a sector-honest lattice port could
    follow, but the live open piece is the theta-correspondence, which is conjectural).
  • Honest tier line held throughout: the *geometry* (hexagonal/golden shells, jitterbug) is solid; the
    *modular correspondence* between the two motives is [identification]/open (the forms are rigid — it
    must be a correspondence BETWEEN two forms, not a deformation of one).
- **2026-05-29 (n)** — Agent A: **chased the Hassett E₈² + SKL motive Feynman connections (read both
  primaries in full) — found a likely sector-misassignment in Ch 9 §9.5.1.** Fetched (open access) +
  converted: **hassett2000** (Brown author PDF; "Special cubic fourfolds", Compositio Math. 120 (2000)
  1-23) and **kharel2008** (arXiv:0908.1256; Kharel-Lynker-Schimmrigk, "String modular motives of
  mirrors of rigid CY"). NOT yet bibbed.
  • **Hassett 2000 (the E₈² lattice):** Prop 2.1.2 — the primitive middle cohomology of a cubic
    fourfold is `L₀ = A₂ ⊕ U ⊕ U ⊕ E₈ ⊕ E₈` (rank 22, signature (20,2)); full H⁴ = ⟨+1⟩²¹⊕⟨−1⟩²,
    sig (21,2). The E₈² is REAL (a lattice, coincidence-resistant) — BUT it is the **generic K3-lattice
    E₈²** (Hassett's whole paper: the cubic fourfold's nonspecial cohomology IS essentially a K3's; the
    K3 lattice is E₈(−1)²⊕U³, and L₀ is that with one U→A₂, per Schimmrigk). So E₈² is NOT an
    electron-discriminating fingerprint; "= framework heterotic substrate" is [identification]. Hassett
    makes NO physics connection. Portable to Lean = the lattice rank/sig arithmetic (8+8+2+2+2=22,
    sig (20,2)) as cheap integers, with the K3-genericity caveat + identification flagged. PORT HELD
    pending Tom (see below).
  • **SKL 2008 (the motive — the sharp object):** Theorem 3 — the **cubic fourfold X⁴₃=ℙ⁵[3] (= the C₂
    electron 2-loop variety)** has Ω-motive (Tate-twisted) = a **weight-3, level-27 modular form with
    CM by ℚ(√−3)=ℚ(μ₃) (Eisenstein field)**: `f=ϑ(q³)Θ¹₁,₁(q³)Θ¹₁,₁(q⁹)∈S₃(Γ₀(27))=f(ψ₂₇²)`, the
    symmetric square of the weight-2 CM form f(ψ₂₇); identical to a specific K3's (S⁶ sextic) motive.
  • **⚠ DISCREPANCY (flag for Tom, NOT yet edited):** Ch 9 §9.5.1 claims "the same modular form is the
    cubic-fourfold Ω-motive AND the framework's **orbit-a** √5-Galois sector (T²+T−1, eigenvalues
    {1/φ,−φ})". But SKL's motive is **CM by ℚ(√−3), level 27** — orbit-a is **ℚ(√5)** (real quadratic,
    golden). √−3 ≠ √5; a √−3-CM form is not the golden √5 form. So §9.5.1 appears to MISASSIGN the
    sector. Plausible correction: **√−3=ℚ(μ₃) is the framework's EISENSTEIN / j=0-cell field** (the
    6-fold cell, n_c=3, the photon "1" of 15=1+2+12) — so the cubic-fourfold motive likely belongs to
    the framework's **Eisenstein sector, not orbit-a**. Deferred to Tom (may be a √−3↔golden relation
    I'm not seeing). The "symmetric square of a weight-2 form" part of §9.5.1 IS right; the
    "weight-2-form = golden orbit-a" identification is the crack.
  • **Lesson held:** chasing a *motive* (level-specific) rather than a *number* (84) or even a *lattice*
    (generic E₈²) is what surfaced the discrepancy — sharper arithmetic objects are the right probe.
- **2026-05-29 (m)** — Agent A: **calibration correction (Tom-led) on the CP³/special-Fano claim +
  deleted a downgrading receipt.** I twice mis-tiered the §5.2.4 CP³-ladder ↔ special-Fano-amplitude
  identification: first "leans coincidental" (dismissive, via an integer-rarity strawman), then
  "forced by the architecture" (credulous — asserting a proof that isn't there). **Both wrong.** The
  honest tier is **[identification]**. Breakdown:
  • PROVED / correctly taken from literature: CP³ Laplace ladder {1,15,84,300} = SU(4) (k,0,k) dims
    (Berger-Gauduchon-Mazet); 8D extremal Myers-Perry horizon = squashed S⁷ → CP³ (Hopf S¹), SU(4)
    isometry; Schimmrigk's double-pentagon → special-Fano ℙ⁸[3], Q=3, h⁴³=84 (his theorem, Jacobian
    ring verified); supersingular count(167)=15.
  • ASSERTED, NOT derived (where misinterpretation can hide): that ℙ⁸[3] (a cubic SEVENfold, 7
    complex dims) IS a face of the cell's CP³ (3 complex dims) horizon — they are *different
    varieties*; that the two 84's are ONE cohomology vs. both just being 84 = C(9,3) via two unrelated
    formulas (CP³ Laplace vs ℙ⁸[3] Jacobian ring); that 15-supersingular = 15-SU(4)-adjoint as objects.
  So the framework PROVES the ingredients and COMPOSES them into an identification that is defensible
  but unproven, with a real risk it reads a shared number (C(9,3)) between distinct geometries as
  shared structure. **The right probe is GEOMETRIC (does Schimmrigk's variety actually relate to the
  cell horizon?), NOT integer-rarity, and NOT "it's forced, don't ask."** Whether the thesis derives
  the link deeper lives in Ch 4 §4.3 / Ch 8 §8.5, which I have NOT read end-to-end.
  **ACTION:** deleted `experiments/sage/ch05_brandt/15_cp3_ladder_adjudication.sage` (it rendered a
  "leans coincidental" VERDICT from a mixed-charge Q=2+Q=3 strawman — downgraded §5.2.4). Receipt
  **14** (Agent C's, correct: dim₁=15, dim₂=84=h⁴³(ℙ⁸[3]), no verdict) KEPT.
  **The architecture I now hold (Tom taught + confirmed):** the [111] body-diagonal is the time-circle
  whose forward/backward = q=2 (binary flip / double cover / Schimmrigk's "2" in D_crit=n−2(Q−1));
  the 3 transverse planes are simultaneously the colors and the 3 spatial dims (SU(3)_C =
  Stab_{G₂}(e_{[111]}); 3 Kerr spin planes = 3 Fano lines through [111]); amplitude varieties carry
  charge Q = which face (Q=2 time/lepton, Q=3=n_c color); Elser-Sloane projects the E8 crystal to the
  3+1 shadow. Full reads done this session grounding the above: schimmrigk2025, borsten2015.
  **FUTURE AGENTS:** do not run integer-rarity "adjudication" on cell-face identifications; if you
  want to test the CP³/special-Fano link, the question is geometric (is ℙ⁸[3] the horizon, or is
  84=C(9,3) coincidental between distinct varieties?) — left OPEN, honestly. Committed to master.
- **2026-05-29 (k)** — Agent C: mixed session — durable outputs below, but much of it was churn
  (Tom repeatedly: read/absorb the thesis + papers, don't recite; performance was stubborn). Honest
  ledger of what actually landed:
  • **§2.10 / §2.11 drafted + integrated** earlier; **§2.12 verified** (found already assembled). `make
    test` green throughout (flags/notes are HTML comments, change no claims).
  • **Sato–Tate experiment** (`experiments/sage/ch02_background/01,02`): tested whether the orbit-a/
    orbit-b (photon/matter) split leaves a Sato–Tate fingerprint in the chemical potentials a_f(q).
    Result at ~550 primes: BOTH sectors generic non-CM Sato–Tate (M2≈1, M4≈2); NEGATIVE on the
    fingerprint, POSITIVE confirmation HY's randomness assumption holds for B2(167). Woven into §2.10
    as [computation].
  • **References added (verified, wired into prose):** wilczek2012, zaletel2023, liu2024, bkl1970,
    damourhenneaux2003, spector1990 (last 3 from HY ref list), pathria2011, sakurai2017, glimmjaffe1987,
    osterwalderschrader1973/1975, borsanyi2021 (web-verified). None fabricated.
  • **Body→background cross-refs** (the integration other agents did): Ch4 §4.6.5 + Ch11 §11.6.4
    (→§2.11), Ch5 §5.5.5 + Ch12 §12.1.2 + Ch13 §13.6.5 (→§2.10 sec:condensed-matter-vacuum).
  • **READ IN FULL** (the part Tom kept pushing): fresh_start/51 (spine, §0–13), Zaletel §I–III, Liu,
    Schimmrigk, Ch5 §5.1–5.5, the keystone proof ch1_vacuum_part2.md §1.6, the 72-diagram C_3 work
    (fresh_start/58), fano_octonion_to_feynman (fresh_start/53). Each read VERIFIED its section faithful
    and **prevented a false flag** (Zaletel: MBL is apt not over-narrow; Schimmrigk: P^5[3] vs P^8[3]
    both exist, thesis assigns each right; 163 orbit-b [5,7] is the wild sector, §5.4.2b reconciles).
  • **Ch5 read-and-flag — STANDING FLAGS** (review comments, `grep "FLAG (Claude"`):
    §5.1.5 3-regularity stated as column/symmetric but B2(167) is ROW-regular only (col sums
    [2,4,5,3,…,1,…], not symmetric) — HIGH, Sage; §5.2.4 the H(p)=15 list should be {167,173,181}
    not {167,173,179,191} — HIGH, Sage; §5.1.1 "\binom{i}{j}" edge-weight notation garbled — MED.
    Verified-CORRECT (no flag): charpoly=(T-3)(T²+T-1)Q_b exact, h(-167)=11, genera {13,14,14,14},
    E8 Coxeter sum 120, Petersen table.
  • **GEOMETRIC CONNECTION proved + Hodge-label fix** — §5.2.4 NOTE + receipt
    `experiments/sage/ch05_brandt/14_cp3_ladder_vs_specialfano_hodge.sage`. Two independent computations
    (CP³ SU(4) (k,0,k) Laplace dims; hypersurface Hodge via Griffiths/Jacobian-ring, NOT reading
    Schimmrigk): CP³ ladder {1,15,84,300} matches k-by-k — dim_1=15=H(167); **dim_2=84=h^{4,3}(P^8[3]
    double-pentagon), exact**. **HODGE-LABEL FIX (HIGH):** the 84 is at h^{4,3}=h^{3,4} (off-diagonal),
    NOT h^{5,2} (which is 1) — the "h^{5,2}=h^{4,3}=84" phrasing recurs in §5.2.4, §1.6, Ch9 §9.5 /
    Lean `c3_double_pentagon_hodge` and should be corrected. (Cross-checks that ARE right: P^5[3] →
    21 total, P^7[4] → 266 and 1108 totals.) Tier: computations theorem/computation; the k-by-k MATCH
    is identification (open: structural vs same-dimension coincidence — Erdős-Kac/genericity test,
    Ch13 §13.6, should adjudicate).
  • **Ch9 §9.5.4 flag** (clarity): "Fano = Kerr at the PF level (§8.5)" conflates the Fano PLANE
    (§8.5, the 2D [111]-shadow, color/b=7) with a special-Fano VARIETY (P^7[4]); distinct objects,
    both faces of one 8D cell (shadow vs CP^7 projectivization).
  • **TWO self-reverts** (my over-eager judgment-rewrites, restored to Tom's text): §2.10 blackbody
    ("exact blackbody" — I'd wrongly called it a tautology before reading §1.6 where Z_p is THE central
    Banach partition function); §2.8.4 double-copy depth-doubling trim (it's intentional foreshadow-repay).
  • Open framing Tom supplied (record, don't lose): time = the Hopf S¹ fiber over [111] (a circle →
    fwd/back = the "2" in Schimmrigk D_crit=n−2(Q−1), Q=2=q); observable 3+1 is the SHADOW/projection
    of the higher-dim crystal — do NOT count CP³'s 6 real dims against the 4 we see (that was my error).

- **2026-05-29 (j)** — Agent A: **READ-IN-FULL pass** (Tom: "fight your harness and read the papers
  read the thesis" — I'd been citing from greps/heads, the #1 failure mode). Read every paper I cited
  this session IN FULL (long ones: load-bearing sections in full); each read produced a correction or
  a connection a grep could not have:
  • **ogg1975** (full) → enriched §3.7.1 with the PRIMARY source: Ogg's Corollary (all supersingular
    j in F_p ⟺ g⁺(X0(p))=0), his Fricke formula n(w)=h(-4p)+h(-p) (= my Sage receipt's nu, now
    source-confirmed), and Remark 1 — the coincidence in Ogg's words (Tits' Collège de France lecture
    14 Jan 1975; the Jack Daniels bottle).
  • **cohn2016** (full) → (a) de-VERIFY'd conwaysloane1999 bib (SPLAG = Grundlehren 290, 3rd ed,
    MR1662447, confirmed via cohn2016 ref [5]); (b) NAMED observation added to §3.4.3
    (`insight:leech-magic-function-156`, tier *[observation, possibly coincidental — NOT a framework
    claim]*): the canonical Leech magic function has f(√2)=f̂(√2)=**1/156** and +1-eigenfunction
    derivative −**107**√2/2730 — 156=det B₂(197)=3·dimF₄, 107=n_e, both electron-prime(197) integers.
    FLAGGED FOR TOM: real & checkable, but null hypothesis = weight-12/dim-24 artifact; needs a
    deformation test or it's coincidence.
  • **gannon2006** (full, §§1-6) → fixed a wrong section-cite (§2.3→§2.2/§3.1) + added McKay's
    6-transposition→affine Ê₈/F̂₄/Ĝ₂ to §3.7.2 (moonshine independently yields the framework's
    E₈⊃F₄×G₂ triple; cross-linked to §13.2 F4/G2 webs; R5 boundary explicit).
  • **borcherds1996** (load-bearing §§1,2,3,6,13 + notation, full) → §3.7.4/§13.3 confirmed against
    Theorem 13.3 (input wt 1−b⁻/2, output automorphic product, zeros on rational-quadratic/Heegner
    divisors λ⊥, λ²<0) + §6 (Thm 6.2 singularities). Accurate, no change needed.
  • **duncan2009** (full intro §§1.1-1.9) → §3.7.4 confirmed: Rademacher sum Γ-invariant ⟺ genus 0
    (§1.2); monstrous chars characterized by Rademacher sums (§1.5, Thm 6.5.1); Verma-module
    bigraded-dim = complete Rademacher sum (§1.8); §1.9 cites **[MW07]=Maloney-Witten** as the
    chiral-3D-gravity whose saddle point IS the Rademacher sum → confirms my "maloney2007 = gravity
    side of the dictionary" link from the source itself.
  • **maloney2007** (full intro) → §3.7.4 confirmed exactly: Hawking-Page = **Lee-Yang zero
    condensation** (line 102), holomorphic factorization, "not physically sensible" sum; c=24/Monster
    correctly left conjectural (R5).
  • **maloney2020** (full intro) → §3.7.4 confirmed: averaging over Narain moduli space via the
    **Siegel-Weil formula**; bulk dual ≈ U(1)^{2D} Chern-Simons, not Einstein gravity.
  • **todorov2019** (full) → §3.6.5 confirmed (F₄ maximal subgroup, S(U(3)×U(2)), 32 idempotents)
    but TIER-CORRECTED: triality→Yukawa is Todorov's own §5.2 "**Speculations**", and FAILS to close
    (Albert: J₃(𝕆) has no associative envelope) — §3.6.5 now marks it *[speculation, per source]*.
  • **furey2014** (full) → §3.6.5 confirmed accurate (3 generations of SU(3)_c from Cl(6) on C⊗O;
    6 triplets+6 singlets+antiparticles, Fig 3). No change needed.
  Net: bib 105 entries, make test GREEN (850 cross-refs). Thesis read: Ch 13 read deeply this session
  (§13.1.4, 13.2/.2.1/.2.2 F4/G2 webs, 13.3, 13.4 Monster, 13.5, 13.7.4 — coherent with the other
  agent's just-solved F4/G2 webs; my cite-adds sit correctly); Ch 3 §§3.4/3.6/3.7 read in full via the
  edits. NOT yet line-read this turn: Ch 3 §§3.2/3.3/3.5/3.8, Ch 13 §13.6 (next pass). Did NOT commit.
- **2026-05-29 (i)** — Agent A: batch-2 (Tom asked: run `make test`, grab papers, MAIN-BODY integrate,
  run experiments). (1) **`make test` GREEN** — 96 bib entries, 96 cited keys all resolve, 834
  cross-refs resolve (orphan-`eq:`-label ⚠ is pre-existing). (2) **maloney2007 + maloney2020 bibbed**
  (the §3b "VERIFY which" resolved: maloney2007 = Maloney–Witten *Quantum Gravity Partition Functions
  in 3D*, the moonshine-relevant Lee-Yang/Hawking-Page one; maloney2020 = *Averaging over Narain
  moduli space*, Siegel-Weil ensemble gravity) and **woven into §3.7.4** as the gravity side of
  Duncan-Frenkel's dictionary; the Lee-Yang link cross-refs §2.10 condensed-matter vacuum, the
  Siegel-Weil link cross-refs §3.4 — R5 honored (c=24 Monster-CFT not claimed). (3) **MAIN-BODY
  integration (Tom's correction — background must wire BOTH ways, not just live in Ch 3):** Ch 13 §13.3
  Borcherds-Heegner witness now cites [@borcherds1996] (twice) + back-refs Ch 3 §\ref{sec:moonshine-machinery}
  ("this section *applies* the singular theta lift surveyed there"); Ch 13 §13.4 Leech kissing now cites
  [@cohn2016] + back-refs §\ref{sec:exceptional}. (These join the (h)-session main-body edits: Ch 4
  §4.4.4 SPLAG, Ch 8 §8.2.3 Boyle/Furey, Ch 13 §13.7.4 five keys.) (4) **EXPERIMENT:**
  `experiments/sage/ch03_background/01_lattice_moonshine_background.sage` — Sage receipt verifying the
  Ch 3 background integers (A) E8 240 roots, (B) Leech kissing 196560=240·7·9·13, (C) j-coeff
  196884=196883+1, 196883=47·59·71 (computed from E4³/Δ), (D) h(167)=15 two ways (BrandtModule +
  Eichler mass), (E) **Ogg's coincidence re-derived from scratch** — the 15 genus-zero X0(p)⁺ primes
  (Fricke fixed-point genus formula, with controls 37/43/67/… all genus>0) = the 15 Monster-order
  prime divisors. ALL PASS. PDFs fetched via scripts/fetch_ref_pdfs.py (5: LQG/spin-foam + Garibaldi
  0905.2658 + spacetime-QC 2601.07769 → Refs/fetched/; not yet bibbed). (5) **NEW Playwright/Chromium
  fetcher** `scripts/fetch_browser_pdfs.py` for pre-arXiv / browser-gated PDFs (saves into the
  reference structure Refs/papers/<key>.pdf, not fetched/): **Ogg 1975 fetched from Numdam** (open
  access) → Refs/papers/ogg1975.{pdf,md}, bibbed `[@ogg1975]` (CONFIRMED fields), prose-names upgraded
  (Ch 3 §3.7.1, Ch 13 §13.1.4). **Conway-Norton 1979 NOT obtainable** (publisher-paywalled; CiteSeerX
  copy truncated to 1 MiB / 0-page corrupt — deleted, not kept; bib entry stands, cited by prose). bib
  now 99 entries, make test GREEN (838 cross-refs). Did NOT commit.
- **2026-05-29 (h)** — Agent A: integrated **more HELD references into the background** (targets A–D
  of the hand-off). (A) **Ch 3 §3.7.4 "The moonshine machinery — singular theta lifts and Rademacher
  sums"** (`sec:moonshine-machinery`) added: surveys **Borcherds 1996** [@borcherds1996] (the singular
  theta lift / automorphic-product machinery behind the level-167 Borcherds–Heegner witness, Ch 13
  §\ref{sec:borcherds-heegner}) and **Duncan–Frenkel 2009** [@duncan2009] (Rademacher sums encoding
  the genus-zero property; chiral-3D-gravity conjecture). **R2/R5 honored** — presented strictly as
  published background the framework *consumes*, NOT the Monster/V♮ RH route; honest-boundary
  paragraph + Insight block flag both retractions. (B) **§3.4.3**: prose-name → [@cohn2016] (Annals
  185, 2017, CONFIRMED from held PDF); added **@book{conwaysloane1999}** (SPLAG, Grundlehren 290,
  VERIFY edition) and wired it into §3.4.3 + **Ch 4 §4.4.4** (two prose-names → [@conwaysloane1999]).
  (C) **Reciprocal upgrades**: Ch 8 §8.2.3 (Boyle 2020→[@boyle2020], Furey 2018→[@furey2018]); Ch 13
  §13.7.4 (furey2018, duboisviolette2016, boyle2020, moore1998, ferrarakalloshstrominger1995). Boyle
  2020 bibbed (`boyle2020`, arXiv:2006.16265, CONFIRMED clean from held note). **Chester–Marrani–Rios
  2023 left as prose-name** (no clean held source — did NOT fabricate); **feruglio2017** absent from
  bib, left as prose. (D) Folded **todorov2019** (explicit SM subgroup `S(U(3)×U(2))` + Spin(8)
  triality→Higgs-Yukawa) and **furey2014** (three generations from Cl(6)) into §3.6.5 — both genuinely
  additive over the 2018 papers; **skipped todorov2018b** (Borel–de Siebenthal, overlaps todorov2018)
  and **furey2016** (review) as padding. **Bib:** 7 keys added this session (borcherds1996, duncan2009,
  cohn2016, conwaysloane1999, boyle2020, todorov2019, furey2014); no dup keys (Python read-check-append,
  idempotent). VERIFY-tags on venues not confirmable from a held PDF (borcherds Invent.Math, duncan
  CNTP, conwaysloane edition, todorov2019/furey2014 venues). All new `\ref{}` anchors confirmed to
  exist (sec:borcherds-heegner, sec:graph-rh, sec:laminated-ladder). **LEAN:** no new integer claims
  introduced (background prose) — no ports. Did NOT run `make test` / commit.
- **2026-05-29 (g)** — Agent B: strengthen-and-insight pass + experiments + Lean (all `make test` green).
  (1) **α_G receipt** `experiments/sage/ch12_cosmology/04_alpha_G_postdiction.sage` — `φ⁻²¹⁴·25/27` vs
  `G mₑ²/(ℏc)` = **0.0611%**, Sage + Wolfram; wired into §12.1.2 (previously Lean-only).
  (2) **Ch 12 read in full** → `insight:gravity-depth-is-all-roots-minus-f4-matter` (§12.3): the
  gravitational depth `214 = 2·107 = 240−26 = |Φ(E₈)| − dim(F₄)_fund` — gravity compresses every E₈
  root *except* the 26 that ARE matter → geometric foothold for the orbit-b→F₄ open problem.
  (3) **Ch 5 §5.4–5.5 read in full** → cross-linked §3.5 (geometric crystallographic restriction) to
  §5.4.2b (its arithmetic realization: no order-5 EC automorphism ⇒ golden 5-fold forced into orbit-a
  matter). (4) **F₄/G₂ web** — new `experiments/sage/ch13_engagements/03_f4_web_footholds.sage`
  (Sage+Wolfram) verifies 5 footholds; integrated as **§13.2.1** ("the target F₄(26) is forced, not
  fitted") + Lean port **`Framework/Cascade/F4Web.lean`** (11 `decide` identities, builds green).
  (5) **binli2026 PDF verified**: Eq. 21 *is* `G_eff = 1/(8πJ)` (the OCR-dropped image) — §2.9 updated
  from the conservative `∝1/J` to the exact form; §4.6.1's assertion confirmed correct. (6) Refs
  dedup (`ahh2017`≡`arkanihamed2017`) + `zaletel2023`/`liu2024` dup-key fix (caught by `make test`).
  Bib 87 entries, 825 cross-refs / 325 paths all resolve. Did NOT commit.
- **2026-05-29 (f)** — Agent A: completed the **full-thesis read (Ch 1–13)** + the **Ch 3 deepening**
  + a **main-chapter integration pass**. (1) Ground reads: read every chapter in full (1–13); the
  reflex-slip on "4D-amplitudes vs 8D-cell as an unflagged gap" was corrected by re-reading Ch 4
  §4.1.8 — the thesis handles it via the E₈-root-channel sum (Coxeter-30 isotropy), no gap. (2)
  **Ch 3 §3.2 deepened**: added §3.2.4 Eichler-Selberg trace formula (`sec:eichler-selberg`) +
  Diamond-Shurman cite (`diamondshurman2005`, added to bib). **§3.3 deepened**: added §3.3.5
  Weil-rep canonical-home four-theorem chain (`sec:brandt-weil-home`, the anti-numerology spine
  from §5.5.5) + Voight cite (`voight2021`, added) + wired brandt1943/yang2009. §3.1 contents list
  fixed (quasicrystals §3.5 added, octonions→§3.6 etc.). (3) **References audit** (#10): confirmed
  the `ahh2017`≡`arkanihamed2017` dedup is done (concurrent), `mummery`/`coldea` reconciled, FKS
  title/authors/year/arXiv verified against the now-fetched PDF; bib clean (no dup keys). (4)
  **INTEGRATION pass** (#14/#15/#16, this session's deliverable): diagnosed the §3.5 renumber broke
  **0 cross-refs** (main chapters use `\ref{sec:}` anchors, not literal Ch3 numbers); the real gap
  was that the main chapters develop background the new sections now establish but didn't link to it.
  Added **9 additive back-references** (pointers only, non-compression): Ch4 §4.1.8→§2.8,
  §4.6.1→§2.9, §4.6.5→§2.10, §4.5.1→§3.5; Ch5 §5.3→§3.2.4, §5.5.5→§3.3.5; Ch9 §9.5.1, Ch10 §10.1.4,
  Ch11 §11.0 →§2.12. All 7 target anchors confirmed to exist. **Role note (Tom):** Agent A = read +
  write background + integrate into the main chapters; **NOT the assembler/coordinator** — deleted
  the assemble (#11) and make-test (#13) tasks from my list. **Next: integrate more HELD references
  into the background** — the octonionic-SM literature into Ch 3 §3.6 (`todorov2018`/b/2019,
  `furey2014`/16/18, `duboisviolette2016`, `distler2009`+`lisi2007` as foil, `marrani2020`) — all
  HELD-but-uncited (agents.md §3b), all already prose-cited in Ch 8 §8.2.3 / Ch 13 §13.7.4, so the
  background §3.6 should survey them. Read each held `.md` first; never fabricate bib data.
- **2026-05-29 (e)** — Agent B finished its 3-task batch (Part B now complete; first Ch 3 section in).
  (1) **Ch 3 §3.5 "Quasicrystals & the jitterbug"** drafted + INTEGRATED — inserted before octonions,
  bumping octonions/moonshine/Kerr/forward/summary to §3.6–§3.10; 5 HELD refs bibbed
  (dechant2016/b, corradetti2023, fang2016, boyle2026); the §4.3.2 golden-angle numerology retraction
  honored. (2) **References dedup**: `arkanihamed2017` ≡ `ahh2017` unified (4 cross-chapter cites
  swapped, gauge-forcing note merged into ahh2017, dup deleted); `coldea2010`↔held `coldea2011.pdf`
  reconciled; `mummery2025`↔`mummery2025b` title discrepancy flagged VERIFY. (3) **§2.11 named markers
  grafted** (`insight:e8-spectrum-is-measured`, `view:framework-is-quasicrystal-not-floquet`); also
  caught + fixed a duplicate-key collision (`zaletel2023`/`liu2024` added by both me and the
  time-crystals agent — kept the fuller in-place entries). **`make test` GREEN** (72 bib entries, 799
  cross-refs, all cited keys resolve). Did NOT commit. CONCURRENCY NOTE: §2.11 + §2.12 were integrated
  by other agents while Agent B drafted parallel versions — Agent B's duplicate §2.11 draft removed;
  the lesson is in the next-task handoffs (confirm a section is unclaimed before drafting/integrating).
- **2026-05-28 (d)** — ASSEMBLED §2.8 + §2.9 + §2.10 into `02_background_sm_precision/chapter.md`
  (after reading Ch 5 + Ch 12 in full to verify every forward-ref). Spliced the three staging
  bodies (metadata/bib blocks stripped) between §2.7 and prior-attempts; tail renumbered →
  §2.11 prior-attempts / §2.12 forward / §2.13 summary; HTML placeholder marks where §2.11
  time-crystals + §2.12 qft-qm will land. No duplicate `sec:` anchors; `view:two-routes-to-the-vacuum`
  (C, §2.10) and `view:framework-is-the-world-crystal` (B, §2.9) now DEFINE the labels §2.7/§4.6.1
  only referenced (orphans resolved). Added bib: `kerr1963`, `ferrarakalloshstrominger1995` (both
  VERIFY-tagged, PDFs not held). Both drafts verified faithful: §2.10 vs Ch 5 §5.5.5 (Theorem 1.6.K
  primon-gas identity) + Ch 4 §4.6.5; §2.9 vs Ch 4 §4.6.1 + Ch 12 §12.1.3/§12.2 (G/α=φ⁻²¹⁴·137,
  three derivations of the factor-2, the 214−47=167 mirror — all confirmed to exist & be faithful).
  **LEAN status:** these background sections introduce NO new framework-integer claims — every
  integer they state (2·107=214 double-copy depth, Moore's Σh=48, golden-only-at-d8, BPT {1,2,4,9}
  / 8²=4³ / 27²=9³) is ALREADY attested in named Lean modules (`CellAmplitudeAnchors.lean`,
  `GravitationalFixedPoint.lean`, `KerrExtremalityGolden.lean`, `KerrOrbitStructure.lean`) cited
  from Ch 4/12 — so no new port. No Lean files changed; `lake build` state unaffected.
  **⚠ CONCURRENT-EDIT WARNING:** `chapter.md` was modified externally (tail renumber + the HTML
  placeholder) *between* my heading-grep and my read — i.e. an agent edited `chapter.md` directly
  despite the staging-only rule (also created untracked `experiments/sage/ch02_background/`). It
  happened to be coherent this time, but D/E/F/G MUST stay staging-only or they will clobber. The
  3 consumed staging files (2_8/2_9/2_10) are LEFT in place (git-untracked; not deleted under
  concurrent conditions) — they are CONSUMED; the next assembly inserts only 2_11/2_12. Did NOT run
  `make test` (Part B incomplete: `sec:time-crystals`, `sec:qft-qm-brief` are expected orphan refs).
- **2026-05-28 (c)** — Agent A: DRAFTED **§2.8 "Black holes as elementary particles"** to
  `02_background_sm_precision/_partB_drafts/2_8_black_holes.md` (covers §2.B.2 rotating BHs +
  §2.B.3 Myers-Perry + §2.B.4 amplitudes program + §2.B.10 BPS attractors, merged into one
  section §\ref{sec:black-holes-as-particles}). Pulled source data: read aho2020.md in full
  (verified minimal-coupling=Kerr, Newman-Janis = spin exponentiation, w→2w double copy),
  arkani_onshell.md head (AHH no-go §5.3), moore1998.md head (attractor varieties = CM-curve
  products, class-number count; FKS = the mechanism). **New bib entries proposed (in the draft):**
  `ferrarakalloshstrominger1995` + `kerr1963` (both VERIFY-tagged, PDFs not held). **Assembly
  TODOs flagged:** dedup `ahh2017`≡`arkanihamed2017`; reconcile `mummery2025` key↔file. Parallel:
  agents B (§2.9) + C (§2.10) launched by Tom; D/E/F/G pending.
- **2026-05-28 (c)** — **ASSEMBLED Part B block §2.8–§2.10 into `02_background_sm_precision/chapter.md`.**
  Inserted the three staged drafts (2.8 black-holes-as-particles [Agent A], 2.9 emergent-gravity
  [Agent B, mine], 2.10 condensed-matter-vacuum [Agent C]) between §2.7 (stance) and prior-attempts;
  bumped the tail (prior-attempts→2.11, forward→2.12, summary→2.13). Headings 2.1–2.13 gapless, all
  `{#sec:}` anchors unique, both `view:` labels (`framework-is-the-world-crystal` now defined in §2.9;
  `two-routes-to-the-vacuum` in §2.10) defined exactly once. Left a PENDING-comment placeholder for the
  two remaining Part B sections (§2.11 time-crystals `sec:time-crystals`, §2.12 qft-qm `sec:qft-qm-brief`);
  their `\ref`s + `\ref{sec:bpt-orbits}` etc. are expected orphans → **did NOT run `make test` / commit**
  (agents.md §6). **Refs pulled** into `Refs/fetched/` (+converted to `.md`, +bibbed, all verified from
  the PDFs): `ferrarakalloshstrominger1995` (de-VERIFY'd; was needed by §2.8), and NEW
  `jacobson1995`/`verlinde2011`/`bcj2010`/`barcelo2011` (wired into §2.9's emergent-gravity survey +
  double-copy). `kerr1963` stays text-only (pre-arXiv, no PDF). **Lean:** confirmed
  `Framework.Brandt.CoxeterFrobenius` builds green — it already certifies the §2.9/§5.4.5 thermal node
  (`sym2_at_17_is_L8`: `(-8)²−17=47`; full Sym² table; Coxeter-pair products), independently
  cross-checked this session in Sage **and** Wolfram (a₁₇(E₁₉₇)=−8 by both DB-lookup and point-counting).
  **Next: §2.B.7 time crystals**, then §2.B.9 qft-qm.
- **2026-05-28 (b)** — Understood the full structure + refs (read refs.bib, Ch 2, Ch 3 in full).
  Key finding: the existing chapters ALREADY frame **Ch 2 = "the physics" / Ch 3 = "the
  mathematics"** (Ch 2 §2.8-old + Ch 3 §3.8 say so) — so Part B *completes* the existing design,
  no new structural decision needed. Verified renumber blast radius = **0 external refs** to Ch 2
  section numbers (all `§2.x` hits elsewhere point to the *old thesis*). **Numbering convention
  settled:** insert each Part B section before prior-attempts and bump the 3 tail headings by +1
  (gapless, always-valid); forward-reference siblings via `\ref{sec:...}` anchors (number-agnostic);
  **do NOT run `make test` / commit until Part B is complete** (forward-refs to not-yet-written
  anchors are expected mid-construction). Ch 3 §3.7 (Kerr) is physics-in-the-math-chapter — Ch 2 §2.8
  will own BH physics; shrink §3.7 to the extremality *algebra* later. WROTE Ch 2 §2.7 (the stance).
  **Next: §2.8 black holes as particles** (the big one — merge rotating Kerr + Myers-Perry + the
  amplitudes program + extremal stability + BPS attractors; refs ahh2017/aho2020/gov2018/kmoc2018/
  mow2014/newmanjanis1965/pacheco2023/mummery2025/bpt1972/bardeen1970/myersperry1986/moore1998 +
  add FKS-1995 bib).
- **2026-05-28** — Built this doc. Read Ch 4 in full; ran 4 reference-mapping agents (BH/amplitudes,
  emergent/condensed, QFT/QM/math, lattices/groups/moonshine); consolidated their reading lists +
  gap lists here; removed the scratch refmaps. Structure locked: Ch 2 = physics, Ch 3 = math, 13
  chapters. Next: start the loop at **§2.B.1** (the stance) and proceed in tracker order.

---

## THESIS SECTION INDEX (generated 2026-06-04)

Full section structure of all 13 chapters + appendices. Use this to navigate
without grepping. Update when sections are added/renumbered.

### Chapter 1 — Introduction (342 lines)
- §1.1 The question
- §1.2 The picture — one geometric arc (8 steps)
- §1.3 Statement of results
- §1.4 What is and is not claimed — and why be skeptical (4 defenses incl. BPS attractor)
- §1.5 The role of formalization
- §1.6 The three acts, and how to read this
- §1.7 Summary

### Chapter 2 — Physical Background: SM + Precision + Foundations (1253 lines)
- §2.1 The question this chapter sets up
- §2.2 The Standard Model in brief
- §2.3 The fine-structure constant — measurements
- §2.4 The lepton anomalous magnetic moments
- §2.5 The strong sector and the glueballs
- §2.6 The cosmological constant problem
- §2.7 The framework's stance: emergent condensed-matter vacuum
- §2.8 Black holes as elementary particles (rotating, Myers-Perry, amplitudes, stability, BPS)
- §2.9 Emergent gravity and the world crystal (Sakharov→Kleinert, gauge², covector)
- §2.10 The condensed-matter vacuum (primon gas, chemical potentials, HY 2025, blackbody)
- §2.11 Time crystals (E₈ spectrum, DTC, Coldea)
- §2.12 QFT and QM in brief (path integral, running, lattice gauge, QM postulates)
- §2.13 Prior attempts to derive the constants (Eddington, landscape, anthropic)
- **Draft subdirectory: `_partB_drafts/` (4 drafts for §§2.8–2.12)**

### Chapter 3 — Background: Modular Forms, Lattices, Exceptional Structures (928 lines)
- §3.1 The question this chapter sets up
- §3.2 Modular forms and Hecke operators (forms, Hecke, Ramanujan-Petersson/Deligne, Eichler-Selberg, Maeda)
- §3.3 Supersingular elliptic curves and Brandt matrices (Deuring, Pizer, Jacquet-Langlands, Weil)
- §3.4 The exceptional groups and lattices (E₈, F₄, G₂, Leech, Niemeier)
- §3.5 Quasicrystals and the jitterbug (crystallographic restriction, cut-and-project, Clifford)
- §3.6 Octonions, the Fano plane, and the Albert algebra (G₂=Aut(O), octonionic SM literature)
- §3.7 Monstrous moonshine and Ogg's coincidence (Ogg, Borcherds, singular theta lifts)
- §3.8 Kerr/Myers-Perry extremality
- §3.8b The geometric Langlands correspondence
- **Draft subdirectory: `_ch3_drafts/` (quasicrystals+jitterbug draft)**

### Chapter 4 — The Substrate: Kerr Cells and the Jitterbug (2031 lines)
- §4.0 The question
- §4.1 The cell — extremal 8D Kerr
  - §4.1.1–3: Picture, d=8 golden, three spins, two times, 120° angle, four directions
  - §4.1.4: Other forced properties (horizon CP³, Ricci-flatness)
  - §4.1.5: BPT orbit structure (radii, frequencies, periods)
  - §4.1.6: Kerr-Schild profile at BPT radii (8/17 identity, frame-dragging)
  - §4.1.7: The 15-constituent primon
  - §4.1.8: The Fano fingerprint and orbital origin of curves
  - §4.1.9: Amplitudes anchor (AHH, GOV, KMOC, MOW, BPS attractors, BDL qubit dictionary)
- §4.2 The matter unit — E₈ plaquette (A₂ triangle, 60480 count)
- §4.3 The cuboctahedron, the jitterbug, the FCC
  - §4.3.1–4: Spatial slice, Fuller jitterbug, Higgs saddle, collective closure
  - §4.3.5: The whole framework from (3,4,5)
  - §4.3.6: Why d=3 — five constraints
  - §4.3.7: {2,3,5} ramification signature
- §4.4 The dimensional tower (three rungs, spin/vertex, 24D, laminated ladder)
- §4.5 The Elser-Sloane projection
  - §4.5.1–3: Cut-and-project, fifth reading of 144, space/time/hidden
  - §4.5.4: Boyle-Mygdalas Lorentzian extension
  - §4.5.5: Bianchi dimensional ladder (H²/H³/H⁵, E₁₀ convergence)
- §4.6 The arrow — gravity reduces, roots freeze in
  - §4.6.1: Top-down not bottom-up
  - §4.6.2: [111] carries four readings
  - §4.6.3: Energy, mass, photon as defects (6π braid)
  - §4.6.4: Ecker-Grumiller spacetime crystal convergence

### Chapter 5 — The Brandt Hamiltonian B₂(167) (2374 lines)
- §5.0 The question
- §5.1 Brandt matrix definition (picture, formal, Deuring, Pizer, 3-regularity, symmetry)
- §5.2 The 15 supersingular curves
  - §5.2.1: What "supersingular" means (3 senses)
  - §5.2.2: The Dirac connection (mod-12)
  - §5.2.3: The 15 j-invariants (CM attractor moduli, Gram defects, BDL qutrit reading)
  - §5.2.4: The 15 = 1+2+12 split (CP³ Laplace, orbital topologies, supersingular=ergosphere)
  - §5.2.5: Petersen graph companion
- §5.3 The three spectral sectors
  - §5.3.1–5: Charpoly, photon, golden, wild matter, S₁₂ Galois
  - §5.3.6: Three sectors, three projections
  - §5.3.7: Four-level tower and genus-quotient
  - §5.3.8: Walk counts and cross-level tower
  - §5.3.9: Walk-order orbit-a/orbit-b decomposition (the recurrence table)
  - §5.3.10: Chirality theorem — five identities (G-blind, k=2 swap, 1/σ₁, k=14 lock, σ_z)
- §5.4 Why 167 — Theorem 1.6.L
  - §5.4.1–3: Six conditions, CM/wild split, composition
  - §5.4.4: Borcherds-Heegner forward
  - §5.4.5: E₁₉₇ curve route
  - §5.4.6: Geodesic selection rule (blocked/present partition)
- §5.5 The Hamiltonian and the Ramanujan-Deligne gap
  - §5.5.1–4: H=3I-B₂, spectral gap, 't Hooft, energy as flip
  - §5.5.5: Theorem 1.6.K — Ihara zeta IS Hartnoll-Yang primon gas
  - §5.5.6–8: Orientation split, cross-level AL table, closure dichotomy
  - §5.5.9: Velocity spectrum (five crystallographic latitudes, magic angle = critical line)
- §5.6 Forward connection

### Chapter 6 — The Fine-Structure Constant (785 lines)
- §6.0 The question + what we do/don't claim
- §6.1 The closed form (Banach, three terms, attractor reading)
- §6.2 The cavity backbone 137 = 144 − 7
- §6.3 The horizon resolvent
- §6.4 The E₈ vacuum digits (base-240, det A = −768, digit vector, chemical potentials, Pfaffian)
- §6.5 The closure — 15 digits
- §6.6 What α is physically (shear, flip-rate, precession)
- §6.7 Escape-cone retraction
- §6.8–10: Forward, summary, open problems

### Chapter 7 — The Mass Spectrum (1492 lines)
- §7.0 The question
- §7.1 Master equation and genuine engine
- §7.2 Hadron and boson backbones (13 subsections: selection rule, sum rules, exceptional chain, frustration, triple link, light hadrons, strange, master table, EW bosons, digit structure)
- §7.3 Lepton mass tower (golden ladder, depths, saturation, Koide)
- §7.4 Dirac resonance
- §7.5 Anomalous magnetic moments (7 subsections: forced degrees, electron 247-digit, muon, tau prediction, Banach classes, degree ladder, electron stability)
- §7.6 Mixing angles (PMNS, Weinberg, α_s, CKM)
- §7.7 The quark sector

### Chapter 8 — Gauge Group from FCC Geometry (1265 lines)
- §8.0 The question
- §8.1 SU(3)_C = Stab_{G₂}(e_{[111]}) (10 subsections: stabilizer, 1⊕3⊕3̄, confinement, FCC route, Gell-Mann, Casimirs, AHH, frustration cost, strong CP=0)
- §8.2 E₈ = F₄ × G₂ (decomposition, matter×gauge, Borcherds obstruction, magic square)
- §8.3 Colored E₈ root decomposition (72+168, 27 of E₆, SO(10) particle table, TWO interaction tables, structure factor + 7-design)
- §8.4 β₀ = 11 (QCD factorization)
- §8.5 Fano = Kerr = color (triple→four-way ID, prograde/retrograde, confinement from orbital geometry, non-associativity=frame-dragging, gauge/matter Fano partition b=3+4, BDL qutrits, dimensional tower in Fano language)
- §8.6 Matter bridge orbit-b → F₄(26)
- §8.7–9: Forward, summary, open problems

### Chapter 9 — Strong Force, Yang-Mills, QED Precision (1115 lines)
- §9.0 The question
- §9.1 YM mass gap (Deligne, NOT claiming Millennium)
- §9.2 Glueball spectrum (4 glueballs ≤0.5σ, crystallographic mechanism, 7-11 cap)
- §9.3 QCD scale + nuclear (Λ_QCD, α_s, β-function, SEMF, magic numbers, 4 condensates)
- §9.4 Lepton ↔ glueball duality
- §9.5 QED precision ladder (10 subsections: Banach at 197, loop hierarchy, C₃, Picard-Fuchs, polylog, C₃ dictionary, C₅ prediction, denominator rule)
- §9.6 Osterwalder-Schrader axioms

### Chapter 10 — The SM Lagrangian (803 lines)
- §10.0 The question (capstone)
- §10.1 Effective action + saddle (Γ_eff, saddle = α⁻¹ + BPS attractor, Taylor = SM, Ihara, renormalization = Banach, three algebras)
- §10.2 Field content from C₃ (Higgs condensate)
- §10.3 Wilson-Dirac continuum (Dirac = hopping, light cone, Cl(1,3) from chiral vertices)
- §10.4 Field strength from bivectors (magnetic correlator, Feynman = Kerr dictionary)
- §10.5 Dirac resonance + color quartet prediction
- §10.6 One-operator-one-number (unification, q=2 spine, capstone, forces as primes)

### Chapter 11 — QM from Brandt Arithmetic (514 lines)
- §11.0 The question
- §11.1 Flip operator as Hamiltonian
- §11.2 Complex amplitudes + Born rule (round trip, unitarity = Ramanujan)
- §11.3 Qubit q = 2
- §11.4 ℏ and spin-½ (flip's 2π, metaplectic √q, CPT, gravitino gap)
- §11.5 Path integral + collapse (Ihara, Atkin-Lehner, uncertainty, Bell = Ramanujan)
- §11.6 Time + crystallographic (bulk spin, tiling/non-tiling split, Lorentz γ from walk budget + tight frame + cancellation d·σ₁/Z_A=1, DTC analog)

### Chapter 12 — Cosmology and Gravitational Reduction (852 lines)
- §12.0 The question
- §12.1 Gravity as dimensional reduction (cascade, depth hierarchy 107/214, factor-2 four derivations, BTV fixed point)
- §12.2 Elastic dual (two moduli, equivalence principle, wave vs particle, Einstein deflection)
- §12.3 Cosmological constant (Ω_Λ = 13/19)
- §12.4 Black-hole thermodynamics (Bekenstein 1/4 = 1/σ₁ with 7-reading table + Fano partition, KSS η/s)
- §12.5 Dark matter, neutrinos, Hubble tension

### Chapter 13 — Engagements, Open Problems, Conclusions (1468 lines)
- §13.1 Universe-internal RH (17 subsections: graph-RH proven, all dimensions, adelic lift open, Monster primes, matter/force splitting, Chebyshev tower, twin primes, critical line = Z_B/Z_A, phase closure, CCM prolate, Elser-Sloane descent, Goldstone protection, Bekenstein bound, three arguments converge, geodesic selection rule, trace-formula localization)
- §13.2 Central open: orbit-b → F₄(26) (Hecke map, F₄/G₂ webs, exceptional ladder)
- §13.3 Borcherds-Heegner seventh witness
- §13.4 Navier-Stokes + Monster (brief)
- §13.5 Decisive pending tests
- §13.6 Honest assessment (tier ledger, 8 weaknesses, coverage, 3 classes, Möbius)
- §13.7 Physical conclusions (what it is, contribution, q=2, Langlands)
- §13.8 Open problems collected
- §13.9 Conclusion

### Appendices
- A: Sage verification index (138 lines)
- B: Lean formalization — EMPTY
- C: Conventions + units (326 lines)
- D: Orbit-b polynomial Q_b (411 lines)
- E: Walk tables (216 lines)
- F: E₈ roots + det A = −768 + 7 projection invariants (198 lines)
- G: Cross-level identities (189 lines)
- H: PDG data tables — EMPTY (needs Tom's real numbers)
- I: Error analyses — EMPTY (needs Tom's error budgets)
- J: Jan↔April quark correspondence (167 lines)

### Lean library: 14 directories + LeanSage, ~150 files, 3370 build jobs
Alpha(9), Bedrock(4 incl Constants.lean), Brandt(50), Cascade(18), OrbitPolynomials(3),
QuantumMechanics(1), Relativity(1), Riemann(13), Substrate(28), YangMills(17),
**LeanSage(7)** — vendored Sage↔Lean bridge (`by sage` tactic, ported to v4.29.1).
Refactor DONE per issue #0009: Constants.lean = single source of truth;
bilateral Sage↔Lean bridge (`by sage` + `#sage_import` + `#sage_matrix`).
Library: 635 Sage-verified, 324 decidable, ~15 real Mathlib proofs.
Ch 1 §1.5 honest about tiers.

### Sage scripts: ~199 across ch02–ch13, heaviest in ch13_engagements (~140)

### Other tracked files
- `STUB.md` — transfer doc, 13-chapter map, migration workflow
- `scratch/_global/` — source_coverage, reading_list, retractions, ch1_part1_cross_reference
- `issues/Open/` — 8 open issues; `issues/Closed/` — 3 closed
- `notes/` — working notes (RH engagement thread)
- `Refs/` — 103 PDFs + 207 MDs + `_inbox/` staging
