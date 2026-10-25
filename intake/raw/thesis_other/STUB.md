# thesis_final — transfer stub

*Read this first. Next session picks up the rewrite from here.*

## State of the scaffold

- **13 numbered chapter dirs** + `00_front_matter/` + `appendices/{A..J}/` + `experiments/{sage,python,data}/` + `lean/` + `figures/` + `bibliography/`. All empty. 33 directories.
- Chapter dirs are **flat** — sections live as `# 4.1`, `## 4.2` headings inside one `.md` per chapter, NOT as subdirs (user explicitly does not want section subdirs).
- Companion docs at the framework root: `lean.md` (Lean setup + agentic workflow), `adelic_borrow.md` (15-part structural-borrow plan including the Week 2–7 Lean port targets).
- Lean infrastructure already set up at `New Physics/formalization/` with Lean 4.29.1 + Mathlib v4.29.1 + Physlib v4.29.1 (PhysLean + QuantumInfo merged March 2026); 5 working demo files compile. For the thesis rewrite, fresh Lean lives in `thesis_final/lean/`.

## Chapter content map (what goes where)

Each row: chapter title + one-line content + primary sources. Source pointers use `thesis/chapters/` and `fresh_start/` paths from `New Physics/`.

| # | Title | One-line content | Primary sources |
|---|---|---|---|
| 1 | Introduction | Sells the question (what is α, lepton masses, gravity-matter); statement of results with precision; roadmap | Write fresh; `the_matrix_story.md`, `fresh_start/00, 51, 55` |
| 2 | Background: SM + Precision | SM essentials, Cs vs Rb α (Müller/Morel), lepton g-2 measurements (Fan, Fermilab E989), cosmological constant problem, Eddington-to-string-landscape history | Write fresh; cite published papers + textbooks |
| 3 | Background: Modular Forms, Lattices, Exceptional | Modular forms + Hecke (Deligne 1974 bound); supersingular curves + Brandt matrices; E₈/F₄/G₂/Leech; octonions/Fano/J₃(𝕆); moonshine + Ogg's coincidence; Kerr/Myers-Perry extremality | Write fresh; `thesis/references/` (108 docs); `monster_moonshine §1-2` |
| 4 | Substrate: Kerr Cells + Jitterbug | 8D extremal Kerr cell (r₊/a = 1/√5 at d=8); crystallization + {2,3,5} prime selection; E₈ quasicrystal; dimensional cascade 24→16→8→3+1; Elser-Sloane projection; three forces as elastic moduli (compression / shear / interface) | `ch1_part1 §1.0-§1.4`; `appendix_b` (Fano/octonions); `fresh_start/00, 01, 19, 22, 26, 28, 29, 31` |
| 5 | Brandt Hamiltonian B₂(167) | B₂(167) as Hamiltonian via Moore-attractor + Eichler-Shimura + Jacquet-Langlands; 15-vertex graph; spectrum (Eisenstein λ=3 + cuspidal ≤2√2); charpoly = (T-3)(T²+T-1)Q_b(T); walk counts NB_k; **Theorem 1.6.L** (167 forced via Viazovska + Moore + genus formula); **Theorem 1.6.K** (Ihara zeta = HY primon-gas = lattice gauge partition function); 8-constraint system A·x = b with det A = −768 | `ch1_part2 §1.5-§1.6`; `appendix_a` (Q_b); `appendix_c` (walks); `appendix_d` (det A); `appendix_e` (cross-level); `fresh_start/25, 50`; `monster_moonshine §2.11` |
| 6 | α | α⁻¹ = 137.035999084 to 15 digits (no α input); backbone NB₆ − b = 144 − 7 = 137 (cavity − frustration); resolvent Tr[B(βI-B)⁻¹]; vacuum digits c = [1,-2,16,-8,-97,113,35,-26] forced by A·c = RHS with det A = −768; base-240 encoding δ = Σc_k/240^k = g(1/\|Φ(E₈)\|); 200-bit Banach iteration; escape-cone retracted; comparison with Cs/Rb/CODATA | `ch2 §2.3`; `ch3 §3.2`; `appendix_d`; `fresh_start/19, 22, 24, 35` |
| 7 | Mass Spectrum (leptons + hadrons + mixing) | **Lepton g-2 tower** at H(p)+1: degree-18 at 197 (electron, 247 digits), degree-24 at 263 (muon, 800-bit, resolves 5σ WP2020), degree-30 at 349 (tau, zero-param prediction a_τ = 0.00116144 ±1.3%); universal Schwinger coupling μ = 288π/α; **mass tower** m = m_e · φⁿ with n ∈ {0, 11.077, 16.944}; quark masses via orbit-a powers + orbit-b ratio + E₈→E₇×A₁ chain; **hadrons** — pion (1D string), proton (m_p/m_e = 1836 = σ₃·54), neutron (Eisenstein shift = isospin), strange baryons (Λ/Ξ/Ω), kaon, J/ψ, Σ octet; **mixing** — Weinberg θ_W from Josephson phases, CKM, PMNS from Brandt det ratios (sin²θ_12^PMNS = det(B₂(349))/det(B₂(197)) = 48/156 = 4/13); g-2 wobble = φ-conjugate component under Elser-Sloane (anti-aligned with α vacuum at cos = −0.248); electron is 16D heterotic, muon nearly orthogonal | `ch2 §2.4-§2.7`; `ch3 §3.2b`; `ch3 §3.4`; **fresh_start/35** (2088 lines, g-2 wobble + vacuum digits); `fresh_start/42` (lepton↔glueball duality); `appendix_e §E.3`; `appendix_g` |
| 8 | SM Gauge Group from FCC | SU(3)_C from three face-diagonal planes through [111]; SU(3)_C = Stab_{G₂}(e_{[111]}) (octonion stabilizer); SU(2)_L from Atkin-Lehner color reduction (orbit-a / orbit-b split); U(1)_Y from the [111] projection; confinement as geometric frustration; strong CP = 0 from [111]-axis exactness; Gell-Mann matrices from plane intersections | **ch3 §3.1** (Agent 2: "complete chapter on its own"); `fresh_start/46` (7=11 harmonic cap); `fresh_start/44` (11 is propagator) |
| 9 | Strong Force + YM + QED Precision | α_s = 1/√72 = 1/√(Z_A·Z_B) from Tr(T₃²); Λ_QCD = m_e·φ¹⁴/(2·(145/144)) ≈ 216.88 MeV; β₀ = p₃^(b) = 11; Yang-Mills mass gap **Δ(q) = (√q−1)² > 0** (Deligne 1974 Ramanujan bound) — for q=3, Δ(3) = 0.5359; four glueballs at N·Λ_QCD with N ∈ {b=7, dim SU(3)=8, β₀=11, Z_A=12} matching lattice ≤ 0.5σ; QED loop denominator rule (primes ⊆ {2,3,5}); C_4/C_3 = −φ to 0.05%; Lamb shift, magnetic moments | `ch3 §3.2-3.2b, §3.3`; **fresh_start/41-46** (May 2026 YM, not yet in current thesis) |
| 10 | **The Standard Model Lagrangian** (capstone) | **Γ_eff(z) = −z + log P(z) + 122 log z** with saddle = α⁻¹ = 137.035999084; Taylor expansion around saddle = SM Lagrangian with NB_k walk counts as coefficients; α⁻¹ = 144 − 7 emerges at order 6; field content from C₃ color decomposition of 240 E₈ roots (40 D₅ + 32 spinors + 60 leptoquarks + ...); F_μν from W_even bivectors (γ⁰γ³ = electric, γ¹γ² = magnetic / g-2); Wilson-Dirac continuum limit (r=n_c=3, κ_c=1/24, light cone E²=c²\|p\|² at a→0 to 10⁻⁶); Dirac resonance at p ≡ −1 mod 12 (j=0 + j=1728 doubly supersingular) — explains why 167 and 263 carry Dirac, 197 and 349 don't; A_μ as [111]-color-cycling connection; **everything from Chs 5–9 assembles here** | `ch4 §4.5` (currently undersold, expand to be self-contained — was a section, now the climactic chapter); `fresh_start/37` (Lagrangian = Ihara zeta); `fresh_start/38` (continuum limit closure); `fresh_start/67` (kinematic was in Lagrangian all along) |
| 11 | Quantum Mechanics from Brandt Arithmetic | Born rule = round-trip closed walk on B₂(167) (verified to machine precision); measurement collapse = Atkin-Lehner involution W (W² = I, projects onto definite ±1); spin-½ from AL eigenvalue + metaplectic √q double cover; uncertainty Δx·ΔE ≥ \|⟨[x,B]⟩\|/2 (position-on-graph vs energy/flip-rate); path integral Tr U(t) = Σ e^{-iE_k t} = Σ over closed flip-paths = Ihara zeta; ℏ = action per flip's 2π turn; entanglement from non-classical Brandt walks; identification-tier (NOT from-axioms derivation of why nature is quantum) | `ch4 §4.2-§4.4`; `fresh_start/39` (QM beachhead from flips); `fresh_start/40` (god plays with integers ground axiom) |
| 12 | Cosmology and Gravitational Reduction | Ω_Λ = 13/19 (direct from E₁₉₇ elliptic-curve geometry); dark matter ratio from Brandt determinants; baryon asymmetry; neutrino masses Σm_ν ≈ 0.06 eV; Hubble tension (13/12 framework number, epoch mismatch flagged); **gravity as dimensional reduction** 24D Leech → 16D E₈×E₈ → 8D E₈ → 3D FCC (jitterbug = compression mode, EM = transverse shear); equivalence principle from bridge formula Σ(α·β)⁴ = 144; cosmology and gravity both derived **from the Lagrangian assembled in Ch 10** | `ch4 §4.1`; `fresh_start/01` (dimensional reduction); `fresh_start/27` (Ogg primes as shear-free vacua); `fresh_start/26` (α = shear, gravity = compression) |
| 13 | Engagements + Open + Conclusions | **Graph-RH at 167** proven: cuspidal \|λ\| ≤ 2√q ⟺ \|u\|=1/√q ⟺ Re(s)=1/2 (Deligne + Ihara→Dirichlet); **ζ-FCC ladder**: ζ(−n)⁻¹ hits framework integers at n=1,3,5,7,9, breaks at n=11 via 691 (Ramanujan-tau irregularity); **Navier-Stokes in 24D Leech** (structural reading, not proof); **Monster prime structure**: framework primes {2,3,5,7,11,13,17} = first 7 Ogg primes = first 7 Monster divisors; **decisive tests pending**: C₅/C₄ = −n_c (5-loop QED), second scalar at 95.66 GeV, r = 25/729 (CMB tensor-to-scalar), Σm_ν ≈ 0.06 eV, tau g-2; **honest assessment**: 8 structural weaknesses (3 resolved, 4 substantially downgraded, 1 open = Hubble tension epoch); **central open problem**: orbit-b → F₄(26) Hecke-equivariant Howe map; **physical conclusion**: universe runs on integer arithmetic on B₂(167); α is a hop-count; gravity is dimensional reduction; SM gauge group is a 3-coloring; framework's contribution = providing the physical-substrate interpretation for published mathematics | `monster_moonshine §2.11-§3`; `ch5 §5.1-§5.5`; **fresh_start/47-50, 60, 70, 71** (May 2026 Riemann/NS/closure) |

## Appendices

| Appendix | Source | Action |
|---|---|---|
| A_sage_verification | `paper_gold/verification/` (80+ scripts, ~1900 checks) | symlink during dev; fresh Sage in `thesis_final/experiments/sage/` |
| B_lean_formalization | `formalization/` (5 working demo files compile) | symlink during dev; fresh Lean in `thesis_final/lean/` |
| C_conventions_units | — | write fresh (ℏ=c=1, signature, α convention variants) |
| D_orbit_b_polynomial | `thesis/chapters/appendix_a_orbitb.md` (219 L, 10 sections) | migrate |
| E_walk_tables | `thesis/chapters/appendix_c_walktables.md` (150 L, 7 sections) | migrate |
| F_e8_roots | `thesis/chapters/appendix_d_e8roots.md` (117 L, 8 sections; det A = −768 lives here) | migrate |
| G_cross_level | `thesis/chapters/appendix_e_crosslevel.md` (119 L, 8 sections) | migrate |
| H_data_tables | — | write fresh (PDG comparison tables, error bars) |
| I_error_analyses | — | write fresh (200-bit MPFR precision propagation chains) |
| J_correspondence | `thesis/chapters/appendix_g_jan_correspondence.md` (63 L) | migrate |

## 15 load-bearing identities (anchors for the rewrite)

1. **α⁻¹ = NB₆ − b + Tr[B(βI−B)⁻¹] + δ = 144 − 7 + resolvent + Σ c_k/240^k** → 137.035999084 (15 digits, no α input)
2. **det A = −768 = −\|2O\| · σ₁² = −48 · 16** (8-constraint forcing identity, makes vacuum digits unique)
3. **NB₆(167) = 144 = Z_A² = M₄(E₈)** (cavity locks to E₈ central shell, three independent proofs)
4. **charpoly(B₂(167)) = (T−3)(T²+T−1)Q_b(T)** with Q_b deg 12 and Galois S₁₂ (matter)
5. **Q_b(−1) = 1** (frustration conservation), **Q_b(0) = 9 = n_c²**, **Q_b(2) = 13 = N₊**
6. **p ≡ −1 mod 12 ⟺ 4 chiral vertices** (Dirac resonance via j=0 + j=1728 doubly supersingular)
7. **Δ(q) = (√q − 1)² > 0** for any q (Yang-Mills mass gap from Deligne 1974); Δ(3) = 0.5359
8. **m = m_e · φⁿ** with n ∈ {0, 11.077, 16.944} for {e, μ, τ}
9. **α_s = 1/√72 = 1/√(Z_A·Z_B)**; **β₀ = p₃^(b) = 11**
10. **SU(3)_C = Stab_{G₂}(e_{[111]})** (color = octonion stabilizer of time axis)
11. **Glueball spectrum**: 0⁺⁺ = 8·Λ_QCD, 2⁺⁺ = 11·Λ_QCD, 0⁻⁺ = 12·Λ_QCD, f₀(1500) = 7·Λ_QCD (all ≤ 0.5σ from lattice)
12. **sin²θ_12^PMNS = det(B₂(349))/det(B₂(197)) = 48/156 = 4/13**
13. **Γ_eff(z) = −z + log P(z) + 122 log z** (effective action; saddle = α⁻¹; Taylor expansion = SM Lagrangian via NB_k walks)
14. **ζ(−n)⁻¹ ∈ framework integers at n = 1,3,5,7,9**; break at n=11 via 691 (Ramanujan-tau irregular)
15. **Universal Schwinger μ = 288π/α** (appears in every lepton g-2 Banach polynomial; sum 139+149 from Laporta C₃)

## Tier discipline (mark every load-bearing claim)

- **Theorem-grade** — composition of cited published theorems (Deligne 1974, Viazovska 2016, Eichler 1955, Jacquet-Langlands 1970, Hartnoll-Yang 2025, Matsuura-Ohta 2022, Bannai-Sloane 7-design); framework theorems 1.6.K (Ihara=primon-gas) and 1.6.L (167 forced)
- **Computation-grade** — Sage-verified to stated precision (15-digit α; 247-digit electron g-2; 800-bit muon; ppm hadrons; ≤0.5σ glueballs)
- **Identification-grade** — defensible structural reading, not formal derivation (cells = 8D Kerr; B₂(167) spectrum = SM spectrum; Γ_eff Taylor = SM Lagrangian)
- **Retracted** — escape-cone α reading (scripts 51/57, commit 4e26860, gone); replaced by hop-count Banach + E₈ vacuum δ

## Where to start (suggested order)

1. **Set up Lean fresh** in `thesis_final/lean/` (copy lakefile from `formalization/`; same v4.29.1 pins; Framework/ subdirs already in place)
2. **Write Appendix C (conventions)** first — fix ℏ=c=1, metric signature, α convention variants
3. **Write Ch 5 (Brandt Hamiltonian)** — establishes B₂(167) notation everything cites
4. **Write Ch 4 (Substrate)** — physical-geometric context for Ch 5
5. **Write Ch 6 (α)** — the headline derivation
6. **Write Ch 7 (Mass Spectrum)** — leptons + hadrons + mixing unified
7. **Write Chs 8, 9** (gauge, strong+YM+QED precision)
8. **Write Ch 10 (SM Lagrangian)** — THE CAPSTONE; everything from Chs 5–9 assembles here
9. **Write Ch 11 (QM from Brandt arithmetic)** — foundational interpretation
10. **Write Ch 12 (Cosmology + Gravity)** — consequences of the Lagrangian
11. **Write Ch 13** (math engagements + discussion + conclusions)
12. **Write Chs 1, 2, 3 LAST** (intro + 2 background chapters; depend on results being settled)

## What the next session should know

- The framework's discipline is multi-tiered: every claim labeled (theorem / computation / identification / retracted). Maintain this discipline.
- Every section in Chs 6–12 ends with **prediction-vs-measurement** comparison (physics-thesis convention).
- Use "we find X = Y" voice; reserve "theorem" for genuine theorem-grade claims.
- **Cleanest publication structure**: chapter prose in `NN_*/chapter.md`; Sage in `experiments/sage/chNN_*/01_*.sage`; data outputs in `experiments/data/chNN_*/`; figures in `figures/chNN_*/`; Lean proofs grouped by framework object in `lean/Framework/{Brandt, OrbitPolynomials, Alpha, Cascade, YangMills, Riemann}/`; citations in single `bibliography/refs.bib`.
- `paper_gold/verification/` stays in place as the legacy verification suite; fresh derivations in `experiments/sage/` are written during the rewrite from scratch (NOT migration).
- Companion docs at framework root: `lean.md` (Lean infrastructure + workflow), `adelic_borrow.md` (Lean port plan + structural-borrow analysis from May 2026 adelic-spectral-zeta-main project).
- Major content NOT yet in current thesis: YM mass gap (fresh_start/41-46), Riemann graph-RH closure (fresh_start/47-50), α re-derivation via hop-count + E₈ δ (fresh_start/22, 24, 35), QM beachhead from flips (fresh_start/39-40), continuum limit closure (fresh_start/38).

---

## Migration workflow (this is a migration + rewrite + rederive, not pure rewrite)

### The 5-bucket triage

Every chunk of source material gets one bucket:

| Bucket | What it is | What you do |
|---|---|---|
| **migrate-verbatim** | Settled math, correct framing, integer values + tables | Copy chunk → new `chapter.md`, light edit for voice, add tier markers |
| **migrate-refresh** | Right math but predates current framing (e.g., α derivation predates hop-count framing) | Lift math, rewrite framing, update tier markup |
| **rederive** | Math is right but derivation chain was retracted/replaced (e.g., escape-cone α) | Compute fresh in new Sage script; cite retraction explicitly |
| **drop** | Retracted / superseded | Move to `scratch/chXX_*/dropped.md` with reason; don't delete |
| **new** | Not in current thesis (May 2026 content: YM mass gap, Riemann at 167, etc.) | Write fresh from `fresh_start/X.md` source |

### The non-compression rule (applies to every bucket above)

**Never compress the thinking, the insights, or the alternatives-considered context when migrating.** Tom has called this out repeatedly — most recently 2026-05-27: *"I don't want to compress the insights and the thinking in the thesis, files or calculations — the thinking and the insights are huge and you typically lose in the transfer."*

The failure mode is the same in every bucket: a 2088-line fresh_start writeup gets "summarized" into a chapter section that reads like a sequence of results without the path that produced them. The next session reads the compressed version, can't reconstruct what's load-bearing, and rederives badly. **The full reasoning is the value, not the conclusion alone.**

Per bucket:

- **migrate-verbatim** — keep the chunk's reasoning intact. If the source has a 3-paragraph buildup explaining why a particular formula is the right one, KEEP all 3 paragraphs. Don't strip to "we use formula X."
- **migrate-refresh** — when rewriting the framing, KEEP the wrong-turns-discarded ("we initially tried Y, but it failed because Z; the correct path is W because..."). The retraction history is part of the proof's value.
- **rederive** — the fresh Sage script's COMMENTS get the full reasoning: which fresh_start writeup motivates this computation, which earlier attempt it replaces, what tier the resulting claim is, what alternative computations were considered. Not a terse `# verify det A`.
- **drop** — the dropped chunk goes to `scratch/chXX_*/dropped.md` with FULL context: what it claimed, why it was retracted, what replaces it, grep-phrases for future detection. Not just "dropped: see commit X."
- **new** — fresh writing gets the SAME level of detail as the fresh_start source. Don't compress a 2088-line writeup into 200 lines of chapter prose; let the chapter be long. Chapters in Chs 4-13 can be 30-50 pages each. That's fine. The framework's value is in the COMPLETE chain, not in tight summary.

**How to apply in practice**: when you find yourself writing "to summarize..." or "in short..." or "the key idea is..." STOP. Those phrases signal compression. Either write the full chain or quote the source's full statement. The Explanatory output style is aligned with this — lean in. See memory `writeups-detailed-not-compressed`.

### The write-long-then-trim rule (companion to non-compression)

**When in doubt about whether to include a connection, alternative, cross-reference, or piece of context — INCLUDE it. Trim later on review with explicit justification.** Tom's principle, 2026-05-27: *"I'd prefer to write more and explain all the connections and then trim later than to have to hunt through shit that I had again."*

The cost asymmetry is the argument:
- Trimming a paragraph that turns out redundant: 30 seconds. Bounded scope.
- Re-discovering a connection that was in `fresh_start/35:1487` but didn't make it: 20+ minutes. Unbounded scope.

The framework is structurally a WEB (144 = NB₆ = Z_A² = M₄(E₈) = Bannai–Sloane constant). Cut one connection in a tight first draft and the future reader has to re-find it.

**Operational consequences for the migration workflow specifically:**

- **`from_fresh_start.md` briefs (`scratch/chXX_*/`)** — LONG, 800-2000 words per source. The staging area is where verbosity is free.
- **Bucket defaults to migrate, not drop.** The drop bucket should be small — genuinely retracted material that cross-checks against `retractions.md`. Almost every fresh_start chunk goes somewhere (chapter, appendix, or scratch).
- **First-draft chapter prose** — aim for the UPPER end of the 30-50 page target. Long-first.
- **Trimming on review requires written justification** — "redundant with §X.Y" or "duplicated in Ch 13 §13.6" — not vibe-trimming. Vibe-trimming is what loses connections.

See memory `write-long-then-trim`.

### Name open items, insights, and alternative views (living-doc rule)

Open problems, framework insights, and alternative-view readings get NAMED inline so they're greppable. Three new label namespaces:

- `\label{open:DESCRIPTIVE}` — open problems for future work
- `\label{insight:DESCRIPTIVE}` — unexpected connections / "moment it clicked"
- `\label{view:DESCRIPTIVE}` — alternative reading of same object (e.g. `view:144-as-NB6` vs `view:144-as-ZA-squared`)

Use in-prose markers: **Open Problem \ref{open:foo}**, **Insight \ref{insight:bar}**, **View \ref{view:baz}**. Chapter `.md` files are LIVING artifacts — first pass long with named markers; subsequent passes add connections; final pass trims with justification but markers survive. See `CLAUDE.md` § "Name open items..." for the full convention.

### Tell a story (narrative arc at three scales)

The thesis TELLS A STORY. Every section is RELEVANT to where the reader is in the framework's arc. Without the story, 13 chapters read as unconnected derivations.

- **Book macro-arc**: Act 1 (Chs 1-3) set up; Act 2 (Chs 4-9) build machinery; Act 3 (Chs 10-13) pay off + open frontiers.
- **Chapter micro-arc** (5 beats per chapter): the question → machinery needed → derivation → stakes → forward connection.
- **Foreshadow and pay off** the framework's web structure (the 144 appearing in Chs 6, 7, 12 as four independent readings).
- **Open every chapter** with the QUESTION, not the setup. **Close every chapter** with the forward connection.

See `CLAUDE.md` § "Storytelling" for the full discipline + worked example.

### Two trackers (different questions)

- **`scratch/chXX_*/triage.md`** (per chapter) — "What's in THIS chapter, by source chunk?" Build at start of each chapter; mark rows `[TODO]` → `[DRAFTING]` → `[DONE]` / `[DROPPED]`.
- **`scratch/_global/source_coverage.md`** (master, already drafted) — "Have I touched every source file yet?" Big files chunked by H2 section. Update at end of each chapter completion.
- **`scratch/_global/retractions.md`** (to create) — registry of every retracted argument with grep-able phrases (escape-cone α, V♮ adelic-tensor, genus-14 vocab-density, etc.). Cross-check migrate-verbatim chunks against this registry.

### Atomic-commit discipline (the single most important rule)

For each chunk migrated (one row of `triage.md`), **one commit contains everything tied to that chunk**:

1. **Prose** in `NN_*/chapter.md` with semantic labels (`\label{eq:foo}`, `\ref{thm:bar}`)
2. **BibTeX entry** added to `bibliography/refs.bib` (if a new citation appears)
3. **Sage script** in `experiments/sage/chNN_*/` (if a computation is referenced)
4. **Lean theorem** in `lean/Framework/<Object>/` (if theorem-grade — see Lean exception below)
5. **triage.md** row updated to `[DONE]`
6. **source_coverage.md** updated if this chunk completes a source's coverage
7. **`make test`** passes (6 mechanical checks)
8. **One commit** with descriptive message

Never leave a bracketed citation at-key without its BibTeX entry. Never leave a `\ref{eq:X}` without `\label{eq:X}`. Never reference a Sage script that doesn't exist. The `make test` suite enforces all of this — run it before every commit.

### Lean exception

Bib, equations, Sage paths are cheap — never defer them. Lean proofs can be expensive — if the theorem is cheap (`by decide`, `by native_decide`, small `simp`), do it in the same commit; if it's expensive (real proof work), mark in prose as `*[theorem-grade — Lean port TODO]*` and add the Lean theorem in a later commit. **Don't let Lean block chapter writing.**

### Asymmetry between Sage and Lean

| | Sage | Lean |
|---|---|---|
| Migration | Hybrid: read legacy `paper_gold/verification/*.sage` as REFERENCE, rewrite fresh in `experiments/sage/chXX_*/`, cross-check outputs | Copy + extend: lift `formalization/Demo.lean` into `lean/Framework/<Object>/` (one-time, ~30-60 min) then add new theorems per chapter |
| Verification | Outputs match expected values (cross-check vs legacy) | Typechecker enforces — if `lake build` succeeds, the theorem is verified |
| Migration time | 30-60 min per script (re-derivation, not paste) | 5 min per theorem (typechecker catches breakage) |

### Day-1 commands

**Already done this session (Lean bootstrapped, retractions registry populated)**:

```bash
# Lean infrastructure live at thesis_final/lean/:
#   - lakefile.lean: package «Thesis», lean_lib «Framework» pointing at Framework/
#   - lean-toolchain: leanprover/lean4:v4.29.1 (matches formalization/)
#   - Framework.lean: top-level entry with framework discipline docstring
#   - Framework/{Alpha, Brandt, Cascade, OrbitPolynomials, Riemann, YangMills}/: empty subdirs ready for theorem-grade Lean files
#
# Retractions registry live at thesis_final/scratch/_global/retractions.md
# with 4 entries (R1 escape-cone α, R2 V♮ adelic-tensor, R3 genus-14, R4 δ-shadow).
# Extend as new retractions surface during fresh_start backward sweep.
```

**Next session, first three actions**:

```bash
# 1. Cache Mathlib + Physlib (~30 min download, one-time)
cd thesis_final/lean
lake update && lake exe cache get && lake build
# A clean `lake build` (no errors, no warnings beyond unused-variable noise) means
# the toolchain is healthy and ready for theorem-grade ports.

# 2. Start fresh_start backward sweep — Tier A first, newest first
#    Reference: thesis_final/scratch/_global/reading_list.md (3-tier checklist).
#    Begin with fresh_start/76, then 75, 74, 73, 72, 71, 70 (latest session writeups
#    + retractions). As each writeup yields a substantive theorem-grade claim,
#    add Framework/<Area>/<Theorem>.lean with FULL docstring (see Framework.lean
#    discipline section). The typechecker = cross-fresh_start coherence check.

# 3. Build the FIRST per-chapter source-extract brief
#    cd thesis_final/scratch/ch05_brandt && touch from_fresh_start.md
#    As fresh_start reading produces material that feeds Ch 5 (Brandt Hamiltonian),
#    record FULL reasoning per source (NOT compressed — see non-compression rule above).
#    Ch 5 is the load-bearing first chapter to draft.
```

**Then content work begins**: read fresh_start newest-first → port theorem-grade claims to Lean as you go → build per-chapter `from_fresh_start.md` briefs (uncompressed) → start Ch 5 prose when material is locked.

### Risks specific to migration

1. **Retraction-blindness** — lifting a chunk that depends on retracted framing. Mitigation: grep every migrate-verbatim chunk against `retractions.md` before committing.
2. **Voice drift** — old prose register vs current. Mitigation: read each chapter aloud after assembly; rewrite paragraphs where voice jumps.
3. **Tier-marker rot** — old chapters used tier discipline less systematically. Mitigation: audit each load-bearing claim during migrate-refresh; add explicit tier markers.

---

## Status (update as you write)

Status values: `stub` (empty dir) → `drafting` (active writing) → `draft complete` (all sections present) → `reviewed` (read-through done) → `finalized` (publication-ready).

Status legend: `stub` (empty) → `drafting` → `draft complete` (all sections present) → `reviewed` → `finalized`.

Progress (2026-05-27): Lean library at 33 substantive files / 633 build jobs; **ALL 13 chapters now in first draft** + Appendix C. Order: Lean → Appendix C → Chs 5,4,6,7,8,9,10,11,12,13 (framework chapters) → Chs 1,2,3 (framing, written last). `make test` passes after every chapter. **Next phase: review passes (voice, trim-with-justification), matrix-level Lean ports, appendices D–J migration, and folding in fresh_derivation/ honest-calibration INSIGHTS (note: fresh_derivation/ is OLDER (2026-04) and superseded by fresh_start/ May-2026 work — its insights like the 5-digit-theorem-core vs vocabulary-layer split and the g(-1) free-row honesty are worth weaving into Ch 6's tier discipline, but it does NOT override the later resolved position).**

| Ch | Title | Status | Notes |
|---|---|---|---|
| 1  | Introduction | **draft complete** | first draft 2026-05-27 (7 sections); macro-arc, statement of results, claims/non-claims, Lean role, reading guide |
| 2  | Background: SM + Precision | **draft complete** | first draft 2026-05-27 (9 sections); SM params, α/g-2/glueball/Ω_Λ measurements, prior attempts (Eddington/landscape/anthropic); 10 published-measurement bib entries |
| 3  | Background: Modular Forms, Lattices, Exceptional | **draft complete** | first draft 2026-05-27 (9 sections); modular forms+Deligne, supersingular+Brandt, E₈/F₄/G₂/Leech, octonions/Fano/Albert, moonshine/Ogg, Kerr/Myers-Perry |
| 4  | Substrate: Kerr + Jitterbug | **draft complete** | first draft 2026-05-27 (9 sections); spine brief §1+§2; cites Cascade+Substrate Lean |
| 5  | **Brandt Hamiltonian B₂(167)** | **draft complete** | first draft 2026-05-27 (8 sections + Thm 1.6.L); spine brief §3+§4; 3 Sage scripts in `experiments/sage/ch05_brandt/` |
| 6  | α (Fine Structure Constant) | **draft complete** | first draft 2026-05-27 (10 sections); spine brief §5; Alpha Lean sector; escape-cone retraction documented |
| 7  | Mass Spectrum | **draft complete** | first draft 2026-05-27 (9 sections); spine brief §6; reuses Ch6 vacuum-digit forcing; MassBackbones/LeptonPhiDepth/PMNSAngle/DiracResonance Lean |
| 8  | SM Gauge Group from FCC | **draft complete** | first draft 2026-05-27 (9 sections); spine brief §7+§8; E8DecompositionF4G2/FanoOctonion/F4AsMatter/BetaZeroFactorization Lean |
| 9  | Strong + YM + QED Precision | **draft complete** | first draft 2026-05-27 (9 sections); spine brief §10; all 6 YangMills Lean modules; completes Act 2 |
| 10 | **SM Lagrangian** (CAPSTONE) | **draft complete** | first draft 2026-05-27 (9 sections); spine brief §11; α = saddle of Γ_eff = Ihara zeta |
| 11 | QM from Brandt Arithmetic | **draft complete** | first draft 2026-05-27 (9 sections); spine brief §9; identification-grade (q=2 qubit spine); FrameworkPrimes Lean |
| 12 | Cosmology + Gravity | **draft complete** | first draft 2026-05-27 (8 sections); spine brief §2+§14; BekensteinAtVacuum Lean; Hubble tension flagged as the 1 open weakness |
| 13 | Engagements + Open + Conclusions | **draft complete** | first draft 2026-05-27 (9 sections); spine brief §13–§15; graph-RH at 167 proven, classical RH/adelic open; NS+Monster brief (deprioritized); honest tier ledger + 8-weakness audit + conclusions |

| Appendix | Status | Notes |
|---|---|---|
| A_sage_verification | stub | fresh Sage growing in `experiments/sage/ch05_brandt/` (3 scripts); legacy at `paper_gold/verification/` |
| B_lean_formalization | stub | Lean live at `lean/Framework/` — 33 files, 633 build jobs (see `scratch/_global/reading_list.md` Lean port status) |
| C_conventions_units | **draft complete** | first draft 2026-05-27 (10 sections: ℏ=c=1, signature, α convention, framework-integer table, tier discipline, labels, precision, Sage/Lean cross-cite) |
| D_orbit_b_polynomial | stub | migrate from `thesis/chapters/appendix_a_orbitb.md` |
| E_walk_tables | stub | migrate from `thesis/chapters/appendix_c_walktables.md` |
| F_e8_roots | stub | migrate from `thesis/chapters/appendix_d_e8roots.md` |
| G_cross_level | stub | migrate from `thesis/chapters/appendix_e_crosslevel.md` |
| H_data_tables | stub | write fresh |
| I_error_analyses | stub | write fresh |
| J_correspondence | stub | migrate from `thesis/chapters/appendix_g_jan_correspondence.md` |

## Conventions (also documented in `appendices/C_conventions_units/`)

### Writing style (full discipline lives in `CLAUDE.md` § "Writing style")

**This is a THESIS, not a paper.** A monograph with room to breathe — 200-400 pages across 13 chapters, each chapter 30-50 pages, full development of every load-bearing claim. Paper-tight compression is the wrong register; thesis-discursive prose is the right register. Lean into the Explanatory style.

Four governing constraints:
1. **Scientific professional register** — active voice, precise notation, every published theorem cited author+year (Deligne 1974, Viazovska 2016, etc.)
2. **Calibrated claims — no overclaiming** — verb tracks tier: "we prove" (theorem-grade), "we compute / we verify to N digits" (computation), "we identify X as Y / naturally read as" (identification), explicit retraction acknowledgment (retracted)
3. **Not compressed** — full reasoning preserved, alternatives shown, retraction history acknowledged; length is not the enemy
4. **Clear via metaphor anchored to formal statement** — picture first ("Think of B₂(167) as..."), formal anchor immediately after ("Formally, B₂(p) is the Brandt matrix on..."); metaphor SERVES formality, never replaces it

Plus the voice constraint: first-person plural for results, first-person singular for personal observations, direct subject-verb-object, no academic passive, no fog-hedging. See `CLAUDE.md` for the worked example paragraph showing all five constraints composing.

### File and naming conventions

- **Chapter file**: `NN_*/chapter.md` (uniform name, predictable, agnostic to chapter renames)
- **Appendix file**: `appendices/X_*/appendix.md`
- **Sage scripts**: `experiments/sage/chNN_*/01_*.sage`, `02_*.sage`, ... (section-prefixed)
- **Data outputs**: `experiments/data/chNN_*/foo.json` (chapter-aligned)
- **Figures**: `figures/chNN_*/01_*.svg` (section-prefixed; SVG/PDF preferred over PNG)
- **Lean modules**: `lean/Framework/<FrameworkObject>/<Theorem>.lean` (grouped by object, not chapter)
- **Scratch / working notes**: `scratch/chNN_*/notes_*.md`, `scratch/chNN_*/draft_*.md`, `scratch/chNN_*/attempted_*.md`, `scratch/_global/` for cross-chapter exploration — **explicitly exempt from `make test`** (no formatting / cross-ref / equation-label checks here; dump freely)
- **Cross-references in prose**: "Ch 5 §5.3" (with space) and "Appendix D §D.2"; equation labels `\label{eq:foo}` referenced by `\ref{eq:foo}`
- **Tier markup**: inline italic markers `*[theorem]*`, `*[computation]*`, `*[identification]*`, `*[retracted]*` immediately after each load-bearing claim
- **Voice**: "we find X = Y" (physics), not "we prove Theorem X" (math) — reserve theorem for genuinely theorem-grade results

### Scratch workflow (the research notebook)

`scratch/chNN_*/` is the in-progress thinking layer for each chapter — failed approaches kept for reference, paragraph drafts pre-polish, derivation explorations, half-formed ideas. **The check scripts deliberately do not touch scratch/** so you can dump messy markdown, malformed equations, broken cross-refs, anything. When a scratch note matures into chapter content, lift it into `NN_*/chapter.md` and the check scripts pick up the discipline at that point. `scratch/_global/` holds cross-chapter or framework-level scratch (e.g., debating whether an identity belongs in Ch 6 or Ch 7).

## Running checks

From `thesis_final/`:

```bash
make test            # all mechanical checks (bib, equation labels, cross-refs, format) — fast
make test-sage       # smoke-run all Sage scripts (heavy)
make test-lean       # build Lean proofs (heavy)
make clean           # remove build artifacts
```

CI runs the mechanical checks on every push (`.github/workflows/thesis-check.yml`). Sage and Lean checks run locally before commits; in CI they're commented out by default until content volume justifies the runtime.

---

*Stub created 2026-05-27 after multiple planning iterations + three deep-read Explore agents. The next session should be able to read this file and start writing chapter content without re-deriving structure decisions.*
