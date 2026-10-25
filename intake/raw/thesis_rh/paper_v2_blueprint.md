# Paper v2 blueprint — "The Riemann Hypothesis as Vacuum Stability: the Confluence on B₂(167)"

*2026-07-01, end of the scripts-68–78 day. The v1 paper ("Classical RH from Wick Rotation and
Ricci Flow…") presents the Li/explicit-formula route and is kept as history. v2 is re-architected
around the ledger's actual route: the positivity/confluence route, closed keystone, and the
framework-native method (quasi-Hermiticity with positive metric). Source of truth: `proof.md`
(the ledger) + receipts 45–78 in `sage/_out/`. Style: the YM paper
(`15_self_energy_synthesis/paper/`) is the sibling template — same §§2–6 shared geometry,
§10.3-style honest-residue discipline, tier marks throughout.*

## The spine (what changed from v1)

v1: per-level nonvanishing → prime sieve → Li positivity → RH (a CHAIN).
v2: **RH is a confluence** — six conditions holding at once on one operator — with:
1. the keystone CLOSED (one positivity, two Poisson-dual faces, certificate 73);
2. the transfer RE-MAPPED (k̂_λ→Ξ = proved Fact 6.4; open = minimizer-pinning, measured);
3. the gap stated ONCE (unbroken κ-symmetry; zero-margin ⟹ identities/indices only);
4. the native method (Eichler = BBM's η̂-equation; both ends of a→0 verified the same structure).

## Section architecture

- **Abstract.** The confluence statement; keystone closed (29/29 certificate); the transfer
  re-mapped with pinning measured; the残 one open transport stated honestly; zero overclaim.
- **§1 Introduction.** The question; prime side not zero side; the confluence-not-chain thesis
  (why one-thread attacks stall = simultaneity); the zero-margin principle (Rodgers–Tao Λ ≥ 0 ⟹
  estimates structurally excluded; only identities + integer indices).
- **§2 The operator** (from v1 §2 + ledger). B₂(167); Eichler relation B·D = D·Bᵀ EXACT; the
  Hom-lattice realization (68: entries = theta shell counts 225/225); charpoly (x−3)(x²+x−1)Q₁₂;
  Krein (8,7) computed; orbit-a = φ²−φ=1.
- **§3 The critical circle** (v1 §3 compressed + the new face). Theorem 3.1 (Vieta+Deligne);
  **Theorem 3.1 = Hasse's Cauchy–Schwarz** (the local factor IS the degree form deg(m−nφ_F);
  the circle = PSD boundary; Born = deg = ψψ̂). 2258-prime verification.
- **§4 The keystone, closed.** The two faces: packing (magic-function guts = framework machinery:
  {12,36,144}, {2,5}=S, ± split = Krein (8,7), a = Sym²(orbit-a)) and arithmetic (Rosati =
  conjugation = the same θ; definite-at-∞). Poisson duality = Fricke on the operator's own
  lattices (70); covol = p/σ₁; one genus p²/16. The certificate (73, 29/29). Tier: computation +
  cite (Viazovska formalized; Weil); the weld = one positivity, two languages.
- **§5 The tower.** Level-universality 70/70 (72); trace(W_p) = class number (3 residue branches);
  β₀ = 11 = h(−167); D → I thinning; the scaffold a continuum limit rides on.
- **§6 The native method** (NEW — the heart). Quasi-Hermiticity with positive metric:
  the Eichler relation IS BBM's η̂-equation (same equation, 35/78); deficiency (1,1) continuous
  vs (0,0) finite — the arithmetic fixes the domain; the hop-Gram correspondence (78, 11/11):
  same equation exact at both stops, kernel = photon = the pole (ψ(0)=0 removes it), IR forms
  meet at σ₁; the a→0 transport = the one open step, identity-shaped. Cross-references:
  Ch11 §11.1/§11.2.4, Ch10 §10.3, BBM 2016, Tamburini/Hartnoll 2025.
- **§7 The gap, stated once + the mechanism.** Unbroken κ-symmetry; the eight parts (perfect
  squares · Ward/difference-kernel · Euler Γ-reflection · Born · Krein-on-transition ·
  entropy/no-breathers · φ⁴ carrier · quadratic gravity); φ's four self-referential identities =
  the four scaffold operations; the 1 in φ²=φ+1 = tr J = photon = time.
- **§8 The transfer benches** (the measured face; Connes as reference NOT frame). The validated
  Weil-form instrument (74; two-sided gate); the parity structure exact + the refuted ghost-gap
  prediction KEPT (75); pinning measured even+simple at x=5, letter zeros γ₁/γ₂ at 3e-6/3e-5 (76);
  Slepian interlacing 7/7 with margins (77); the Slepian reduction to one pinning lemma
  [parallel analytic face — Tom's caution verbatim: corner neither face].
- **§9 Honest residue** (YM-paper §13 style). What is proved / computed / cited / open — the
  single open transport named exactly; the Lean state; no status percentage.
- **§10 RH and YM from one geometry** (v1 §8.3 updated): Ward identity > Deligne inequality;
  the two sectors of one operator.
- **References**: v1 list + Connes 2026 · BBM 2016 · Slepian–Pollak 1961 · Rodgers–Tao 2021 ·
  Tamburini 2025 · Hartnoll 2025 · Turok (BTV/PS refs) · Ono–Saad · Schmidt et al.

## What v1 keeps (moved, not deleted)

Golden fold / Wick / Ricci flow / W-entropy (v1 §§4–6) → compressed into §2/§5 background with
pointers to the thesis chapters; the Li-route §7–8 → one honest paragraph in §9 ("the v1 route;
superseded as presentation, its computations remain true"). The 1221/2258-prime tables stay.

## Execution notes

- One section per sitting, ledger open; every claim re-checked against its receipt before it
  lands (no writing from memory of the day — from `proof.md` + `_out/*.json`).
- Full-detail discipline (no compression of reasoning); tier-mark every claim inline.
- Target length: YM-paper scale (~1900 lines).

---

# Lean phase plan (AFTER the paper stabilizes)

*Constraints on record: the tree is "not ready" (Tom); Mathlib is limiting; the v4.28 move exists
specifically for vendored SpherePacking. Discipline: ONE CHANGE THEN BUILD · build individual
files · burn tokens searching Mathlib first · Sage owns math, Lean attests structure, LeanSage
bridges witnesses.*

**Tier 1 — pure identities (Mathlib-now, no new infrastructure):**
- `eichler_quasi_hermitian`: for positive diagonal D with B·D = D·Bᵀ, D^{−1/2}BD^{1/2} is
  symmetric ⟹ real spectrum. (Finite linear algebra — the native method's kernel statement.)
- `degree_form_local_factor`: Res_T(T²−aT+q, m−nT) = m²−amn+qn² and PSD ⟺ a²≤4q ⟺ roots on
  |u|=1/√q. (nlinarith/polyrith — Theorem 3.1 = Hasse.)
- `pole_parity`: M₁ = ±M₀ under the reflection ⟹ pole term = ±2M₀². (Algebra.)
- `phi_identities`: x²=x+1 ⟹ the four self-referential identities; T²+T−1 has no integer roots.
  (Mostly exists in the tree already — audit first.)
**Tier 2 — witness imports via LeanSage (cheap-typed artifacts from `_out/`):**
- certificate 73's integer facts (charpoly factors, Krein counts, theta matches 225/225);
- tower facts (72): trace(W_p) = class-number branch at the tested levels;
- Brandt-entry = shell-count instances (68).
**Tier 3 — the two welds (LAST, after tree fixes):**
- keystone weld: ĝ ≥ 0 (SpherePacking, v4.28 tree) ⟹ the PSD-form face — the elementary
  Cauchy–Schwarz shape established in 68 (no étale cohomology);
- the transport axiom: state the a→0 transport as the ONE axiom with its exact hypotheses
  (positive-metric quasi-Hermiticity at every level + structure equality at endpoints), replacing
  `serre_euler_transfer` with the framework-native statement.

**Order of work:** paper §§2–6 first (spec freeze) → Tier 1 in **`lean_rh_v428`** (the active tree —
Tom: lean_clean is the prior stage) → Tier 2 → Tier 3 (SpherePacking weld, same tree).
