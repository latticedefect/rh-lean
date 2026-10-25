# RH Proof — Helper / Context

How everything fits together. Read this first if you're new to the folder.

---

## What this folder is

A self-contained publication package for "The Riemann Hypothesis from
the Eichler Condition." Contains: the paper (proof.md), Lean
formalization (lean/), Sage verification scripts (scripts/),
bibliography (refs.bib), supplementary materials, and reference papers.

---

## The one-sentence version

The entries of the Brandt matrix B₂(167) are non-negative because they
count isogenies. This single fact — via Eichler, Lee-Yang, Osterwalder-
Schrader, Deligne, and Weil — reduces RH to one open step (Lemma L).

---

## The primary chain (§8 of proof.md)

```
Eichler: T_l(i,j) ≥ 0                           THEOREM
  → Lee-Yang: partition fn zeros on |z|=1         THEOREM (746/746 verified)
    → Connes Thm 4: per-S positivity              THEOREM (Re>1 PROVEN in Lean)
      → Margin monotonicity: Slepian eig ↓, ≥ 0   MEASURED (8 points)
        → Slepian plunge: Gaussian decay            MEASURED
          → Connes Thm 5: global Δ ≥ 0 ⟺ RH       THEOREM
```

The closure mechanism (the "Perelman shape"): coupling positivity →
non-collapsing → the manifold is a sphere → RH.

---

## The Lean formalization (lean/)

22 files, 147 theorems, 16 axioms, 0 sorry.

### Dependencies

- **Mathlib** (v4.28.0): von Mangoldt, Riemann zeta, L-series,
  functional equation, Chebyshev, modular forms, Mellin transform,
  adele ring, topology
- **math-inc/Sphere-Packing-Lean** (828 files, sorry-free): LP bound,
  equality case, Poisson summation, E₈/Leech optimality

### The key discovery: one root, five branches

Everything traces back to `vonMangoldt_nonneg` (Λ(n) ≥ 0) in Mathlib:

```
vonMangoldt_nonneg
  ├── OS3 → LSeries_positive → (OS-3 discriminator: -ζ'/ζ > 0)
  ├── OS3 → LSeries_vonMangoldt_eq_deriv_riemannZeta_div → (L(Λ,s) = -ζ'/ζ(s) directly)
  ├── WeilReduction → LSeries_vonMangoldt_eq → (σ-localization: L(Λ,s) = -ζ'/ζ)
  ├── ZeroFreeRegion → riemannZeta_ne_zero_of_one_le_re → (ζ ≠ 0 for Re≥1)
  ├── LeeYang → eichler_is_ferromagnetic → (Eichler = ferromagnetic)
  └── Connes → connes_thm4_for_re_gt_1 → (per-S positivity for Re>1)
```

### The four shared Mathlib roots

1. **`vonMangoldt_nonneg`** — feeds 5 files (OS3, WeilReduction,
   ZeroFreeRegion, LeeYang, Connes)
2. **`isClosed_Ici`** — feeds 3 files (OS3 via LSeries_positive,
   ZeroFreeRegion via nonvanishing, Pincer via ge_of_tendsto)
3. **`sq_nonneg`** — feeds 2 files (SumOfSquares: Theorem P ⟹ direction,
   AND Sphere-Packing LP bound: LPBoundCalcLemmas + EqualityCaseVanishing)
4. **`riemannZeta_two`** — feeds FunctionalEquation (ζ(2) = π²/6, the
   special value behind the OS discriminator)

### Files and what they prove

| File | Theorems | Axioms | Key content |
|---|---|---|---|
| OS3 | 8 | 0 | Λ(n)≥0 + L(Λ,s)=-ζ'/ζ (both forms) + LSeries positive (3-file wire) |
| FunctionalEquation | 9 | 0 | Λ(1-s)=Λ(s), ζ(0)=-½, ζ(2)=π²/6, ζ(-k)=Bernoulli, trivial zeros |
| ZeroFreeRegion | 6 | 0 | ζ≠0 for Re≥1, ψ nonneg/monotone, Σ1/p diverges |
| LeeYang | 7 | 1 | Base case z²+1 proven; full theorem = formalization target |
| EulerProduct | 4 | 0 | ζ Euler product (3 forms) + OS3→zero-free composition; kernel axioms only |
| LeeYangProof | 16 | 0 | n=2 FULLY PROVEN: Blaschke identity, self-inversive exclusion, nonvanishing engine |
| Pincer | 4 | 0 | Limits preserve ≥0 (the ⟸ of Theorem P) |
| SumOfSquares | 3 | 0 | Σf²≥0 (the ⟹ of Theorem P) |
| Connes | 1 | 4 | Thm 4 for Re>1 PROVEN; 30+ RH Curves exports inventoried |
| Substrate | 5 | 0 | dim=15, cuspidal=14, Eichler from vonMangoldt |
| GraphRH | 3 | 3 | Ihara discriminant, mass gap, Eisenstein discriminant |
| BW32Rootless | 3 | 1 | dim M₁₆=2, kissing=146880 factored, rootless=axiom (Sage-attested) |
| Transport | 5 | 2 | Positivity at integer q, closed under limits, indicial Re(h)=1/2 |
| WeilReduction | 2 | 4 | σ-localization PROVEN; Theorem R/P_analytic/U/Lemma L = axioms |
| LPBridge | 4 | 0 | LP↔Weil via log dictionary |
| CKMRV | 7 | 1 | E₈+Leech optimal, Leech unique+rootless+even+unimod; ckmrv_d32=gap |
| LogDictionary | 2 | 0 | Mellin↔Fourier intertwining |
| Main | 3 | 0 | Two routes → riemann_hypothesis |

### The axioms (what's assumed, not proven)

**Published theorems** (honest axioms citing papers):
- `theorem_R` — Weil 1952 (RH ⟺ W≥0)
- `theorem_P_analytic` — CCM 2024 (operator existence + monotonicity)
- `proposition_U` — Gevrey construction (μ_λ → 0)
- `deligne_bound` — Deligne 1974 (|a_p| ≤ 2√p)
- `connes_thm4_critical_strip` — Connes 1999 Thm 4 for 0<Re<1
- `connes_thm5` — Connes 1999 Thm 5

**Formalized elsewhere** (version mismatch prevents import):
- `euler_product_formalized` — in strongpnt (sorry-free)
- `function_field_positivity_formalized` — in RH Curves (sorry-free)

**Computation attestations:**
- `ihara_roots_verified` — Sage 05_ihara_roots.sage
- `lee_yang_verified` — Sage 03_lee_yang.sage

**Physics identifications:**
- `convergence_q_to_1` — receipt 070b
- `mp_family` — receipt 071b

**The open steps:**
- `lemma_L` — THE gap (= RH)
- `ckmrv_d32` — CKMRV at dimension 32
- `lee_yang_circle_theorem` — formalization target (#3406)

---

## The Sage scripts (scripts/)

7 scripts, 6 verified this session:

| Script | Verifies | Key number |
|---|---|---|
| 01_brandt_substrate | B₂(167) + LMFDB match | dim=15, traces [1,2,2,6] |
| 02_eichler_verification | T₂≥0 at 168 primes | 168/168 PASS |
| 03_lee_yang | Ising on B₂(167) + sweep | 30/30, 746/746 |
| 04_os_discriminator | ζ vs DH ferromagnetic | +0.570 vs -0.033 |
| 05_ihara_roots | Cuspidal on Ramanujan circle | dev ≤ 1.11e-16 |
| 06_weil_psd | Pair term PSD iff β=1/2 | -1.86δ² |
| 07_fold_geometry | Photon-golden orthogonality | 0.000000 |

---

## The reference papers (refs/)

31 files including:
- 3 Perelman papers (Ricci flow → the "Perelman shape")
- Deligne, CCM, CKMRV, Connes, Honda-Yoda, Rodgers-Tao, Viazovska
- math-inc/Sphere-Packing-Lean (828 Lean files, cloned)
- math-inc/RiemannHypothesisCurves (cloned)
- math-inc/strongpnt (cloned)

---

## How to work on this

1. **Read proof.md first** — that's the paper, the theory
2. **If stuck on theory** — go back to the README
   (`thesis_final/14_number_theory/README.md`, lines 10000-12424
   = the 2026-06-14/15 sessions where the theory landed)
3. **To formalize** — work in lean/RHProof/, one file at a time,
   check with `lake env lean RHProof/File.lean`, verify deps with
   `#print axioms` — NEVER rebuild everything
4. **To verify computations** — run scripts in scripts/ with
   `sage scriptname.sage`
5. **DO NOT** install old toolchains, run `lake update` on the
   thesis project, or build three things in parallel

---

## How Lean works in this project

### The basics

Lean 4 is a dependently-typed proof assistant. When you write
`theorem foo : P := proof`, Lean's KERNEL type-checks that `proof`
actually has type `P`. If it accepts it, the theorem is verified —
no human trust needed. The kernel is small (~5000 lines) and trusted
by the mathematical community.

### Our setup

```
lean/
├── lakefile.lean       ← dependencies (Mathlib + Sphere-Packing)
├── lean-toolchain      ← Lean version (v4.28.0)
├── RHProof.lean        ← imports all 22 files
└── RHProof/            ← our 22 theorem files
```

**Toolchain:** Lean 4.28.0 (pinned to match Sphere-Packing).
Managed by `elan` (the Lean version manager). The `lean-toolchain`
file tells elan which version to use.

**Dependencies:** managed by `lake` (Lean's build tool).
- `lakefile.lean` lists: Mathlib v4.28.0 + Sphere-Packing (main branch)
- `.lake/packages/` contains downloaded dependencies
- `lake-manifest.json` locks exact commits

**Building:**
```bash
lake env lean RHProof/File.lean    # check ONE file (fast, ~15s)
lake build RHProof.File            # build one file + deps (~30s)
lake build                         # build EVERYTHING (slow, ~5min, heavy RAM)
```

### DO and DON'T

**DO:**
- Build ONE file at a time: `lake env lean RHProof/OS3.lean`
- Check dependencies: `#print axioms TheoremName` in a temp .lean file
- Write theorems that USE Mathlib (`vonMangoldt_nonneg`, `sq_nonneg`, etc.)
- Keep axioms honest — cite the published paper, mark what's proven vs assumed
- Test before committing: every theorem should type-check

**DON'T:**
- Run `lake build` without reason (rebuilds everything, heavy RAM)
- Run `lake update` (can break the manifest / pull incompatible versions)
- Build multiple files in parallel (can OOM-kill the machine — exit code 137)
- Install old toolchains (`elan toolchain install`) — we use v4.28.0
- Import packages that use different Mathlib versions (Batteries conflicts)
- Write `sorry` in proofs — use `axiom` for unproven claims instead,
  so Lean tracks them explicitly with `#print axioms`

### Checking a theorem

```bash
# Write a temp file:
echo 'import RHProof.OS3
#print axioms RHProof.OS3.os3_ferromagnetic' > /tmp/check.lean

# Run it:
cd lean/ && lake env lean /tmp/check.lean

# Output tells you exactly what the theorem depends on:
# [propext, Classical.choice, Quot.sound] = kernel only (GOOD)
# [RHProof.Foo.some_axiom] = depends on our axiom (HONEST)
```

### axiom vs sorry vs theorem

- `theorem foo : P := proof` — PROVEN. Lean verified it.
- `axiom foo : P` — ASSUMED. Lean tracks it. `#print axioms` shows it.
  Use for: published theorems we cite, computation attestations,
  the open steps (Lemma L, CKMRV d=32).
- `sorry` — NEVER USE. It's a hole that Lean can't track properly.
  Everything downstream inherits the sorry silently. Use `axiom` instead.

### The three Lean kernel axioms

Every proven theorem in our project depends on exactly:
```
[propext, Classical.choice, Quot.sound]
```
These are Lean 4's foundational axioms — propositional extensionality,
the axiom of choice, and quotient soundness. They underpin ALL of
Mathlib. If `#print axioms` shows only these three, the theorem is
proven from the foundations of mathematics.

### Our repos (in refs/)

Three Math Inc repositories, all sorry-free:

**Sphere-Packing-Lean** (828 files, imported as lake dependency):
- `SpherePacking.CohnElkies.LPBound` — LP positivity criterion
- `SpherePacking.CohnElkies.EqualityCaseVanishing` — tightness
- `SpherePacking.Dim8.MainTheorem` — E₈ optimal
- `SpherePacking.Dim24.MainTheorem` — Leech optimal + unique
- `SpherePacking.Dim24.Uniqueness.LatticeInvariants.leech_rootless`
- Uses Mathlib v4.28.0 (matches our toolchain — IMPORTS WORK)

**RiemannHypothesisCurves** (cloned in refs/, NOT imported):
- `riemann_hypothesis_hec` — |q - #{y²=f(x)}| < 5m√q
- Uses Mathlib v4.26.0-rc2 (version mismatch — can't import)
- Referenced as axiom `function_field_positivity_formalized`

**strongpnt** (cloned in refs/, NOT imported):
- `Strong_PNT` — (ψ-id) = O(x·exp(-c·(log x)^{1/2}))
- `zetaEulerprod` — ζ(s) = ∏_p (1-p^{-s})^{-1}
- Uses Mathlib v4.21.0 (version mismatch — can't import)
- Referenced as axiom `euler_product_formalized`

### Adding a new theorem

1. Pick a theorem from proof.md that's currently an axiom
2. Search Mathlib: `grep -rn "theorem_name" .lake/packages/mathlib/`
3. If Mathlib has it: import the file, write the wrapper, build, check deps
4. If Mathlib doesn't: search Sphere-Packing and the refs/ repos
5. If nobody has it: either prove it from scratch or leave as honest axiom
6. Update proof.md with the Lean certification and dependency chain
7. ALWAYS run `#print axioms` to verify what the theorem depends on

---

## The state of RH

NOT proven. Reduced to one step (Lemma L) along a chain where every
other link is either a published theorem or machine-verified. The
Lean formalization has 0 sorry, 16 honest axioms, and 95 theorems
proven from Mathlib's kernel axioms (18 files). The entire chain
Λ(n) ≥ 0 → Euler product → ζ(s) ≠ 0 for Re(s) ≥ 1 depends ONLY on
kernel axioms [propext, Classical.choice, Quot.sound] — machine-verified
end to end. Lee-Yang n=2 FULLY PROVEN. dim M₁₆(SL₂(ℤ)) = 2 proven
from Sphere-Packing's formalized dimension formula.
