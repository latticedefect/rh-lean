# Toolchain audit + bump plan

**Session 2 (2026-06-20) — Task #53.**

## Current landscape

| Project | Toolchain | Mathlib pin |
|---|---|---|
| `thesis_final/lean/` (framework main) | v4.29.1 | v4.29.1 |
| `thesis_final/14_number_theory/rh_proof/lean/` (ch14 RH) | v4.28.0 | v4.28.0 |
| `~/Projects/FLT/` (Buzzard's FLT) | **v4.31.0** | rev `fabf563a7c95a166b8d7b6efca11c8b4dc9d911f` |
| `thesis_final/lean/.lake/packages/SpherePacking/` (vendored) | v4.28.0 | v4.28.0 |

## The split

**FLT (v4.31.0) and SpherePacking (v4.28.0) cannot coexist at their published pins** —
they require different Mathlib versions. Any Lean project that wants BOTH must either:
- Bump SpherePacking to v4.31.0 (the FLT pin)
- Fork SpherePacking
- Take only one of them at its published pin

## ch15 decision

**ch15 = independent Lean project pinned at v4.31.0** (matching FLT).
This way:
- ch14 (v4.28.0) untouched
- framework main (v4.29.1) untouched
- ch15 gets FLT for free
- SpherePacking deferred — bump it after first build green if needed

### Why v4.31.0 (FLT's pin)?

- FLT has **6 sorry-free Tier 1 files** at module-level that directly serve framework's Brandt-as-quaternion-automorphic-form bridge (see `FLT/AutomorphicForm/QuaternionAlgebra/`, `FLT/Data/Hurwitz.lean`, `FLT/DedekindDomain/AdicValuation.lean`).
- FLT's `QuaternionAlgebra/HeckeOperators` modules are the formalization framework needs for the Hecke-action on Brandt class group at level 167.
- v4.31.0 has the Gaussian/CharFun.lean machinery (per Session 2 Mathlib audit) — Glimm-Jaffe substrate works.

### Why defer SpherePacking?

- Framework uses Viazovska 2017 (d=8) + CKMRV 2017 (d=24) as **cited theorems**, not as formalized proof internals. The cascade rungs need their *results* not their internal proofs.
- A "SpherePackingStubs.lean" file inside ch15 can declare the *statements* of Viazovska/CKMRV and cite the SpherePacking-Lean repo for the *proofs*. This keeps framework deployment lightweight.
- Full SpherePacking-Lean vendoring at v4.31 is a separate session: bump the package, verify build green, then expose.

## What's NEW since Session 2 audit

Session 2 Mathlib audit was done at framework's pin v4.29.1. We're bumping to v4.31.0,
which means:

- Likely API drift in `MeasureTheory/Measure/CharacteristicFunction.lean` (marked deprecated since 2026-03-03 at v4.29.1; may be removed or replaced at v4.31).
- New material added in v4.30 / v4.31 we haven't surveyed yet.
- The framework's two skeletons (CMSZLatticeAtH167.lean, BrandtAsCMSZBigraph.lean) need their imports re-validated.

## Plan: 5-step bump

1. **Create lakefile.lean + lean-toolchain in ch15/lean/** pinned to v4.31.0 with Mathlib at FLT's rev.
2. **First build EMPTY** — just an `import Mathlib` smoke test. Verify lake fetches OK.
3. **Add FLT as a require** in lakefile, fetch.
4. **Build the 2 skeletons** (CMSZLatticeAtH167.lean, BrandtAsCMSZBigraph.lean) under the new toolchain. Fix any imports.
5. **Bump SpherePacking deferred** — separate task once main build green.

## Open at start of bump

- `open:` Will Mathlib's `Gaussian/CharFun.lean` still exist at the FLT pin? (audit assumed v4.29.1.)
- `open:` Will framework's `CMSZ.disc = -15 : ℤ` style use `Int.natAbs` API consistently across v4.29 → v4.31?
- `open:` Are there FLT files we can lift directly that prove the framework's H(167) = 15 already?
- `open:` Does FLT's quaternion-Hecke API match Sage's `BrandtModule(167)` semantics?
