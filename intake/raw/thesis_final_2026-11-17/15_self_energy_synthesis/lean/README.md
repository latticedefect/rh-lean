# ch15/lean/

The YM Banach closure Lean project. Analog to
`thesis_final/14_number_theory/rh_proof/lean/`.

## Deferred until Session 2

The Lean project is not yet created. Session 2's first task (after the
lit-search reads land) is to:

1. **Audit framework Lean files against a hypothetical Lean 4.31
   toolchain bump** (without performing the bump yet). Surface API drift
   in the rh_proof/lean/RHProof/ package and the main
   `thesis_final/lean/Framework/` library.

2. **Decide the toolchain pin**. Options:
   - Match FLT's pin (likely v4.31+) — enables FLT Tier 1 vendoring but
     requires bumping framework Lean from v4.29.1.
   - Stay at v4.29.1 — keeps existing framework Lean working but blocks
     FLT vendoring.
   - Maintain a v4.29.1 fork of FLT Tier 1 — vendor effort, no
     dependency drift.

3. **Create the lakefile** with the chosen toolchain + Mathlib pin + FLT
   Tier 1 vendoring requirements (once Step 2 resolved).

4. **Type-signature-only skeleton** of `YMClosure/BrandtAsTypedHecke.lean`
   with sorry-bodies — the bridge file scaffold. Even without FLT
   vendored yet, the type signatures can be specified and the file can
   build.

## Expected file roster (per `proof.md` §7 + `chapter.md` §15.14)

```
lean/
├── lakefile.lean                       (pinned to FLT toolchain + Mathlib)
├── lean-toolchain
├── YMClosure.lean                      (top-level import-all)
└── YMClosure/
    ├── Substrate.lean                  (typed B_q(p) at four levels)
    ├── BrandtAsTypedHecke.lean         (THE bridge file, ~300 lines)
    ├── EichlerCondition.lean           (T_l(i,j) ≥ 0 cited)
    ├── LeeYangAtQ3.lean                (Lee-Yang ferromagnetic at q=3)
    ├── DeligneGapAtQ3.lean             (mass gap at q=3 via Mathlib Real.sqrt)
    ├── BanachClosure.lean              (THE closure theorem, ~one-screen)
    ├── FourCondensates.lean            (typed four-condensate package)
    ├── InterCondensateDuality.lean     (Track A.3 identities typed)
    ├── VacuumImpedance.lean            (9/8 five ways)
    ├── TraceSquaredTable.lean          (Pythagorean decomposition typed)
    └── ContinuumTowerLimit.lean        (Serre 1997 + Murty-Sinha typed)
```

Total estimated: ~1500-2000 lines across 12 files, with the bridge file
+ closure theorem being the two load-bearing pieces.

## Per-file inventory

Once files land, `../helper.md` carries the file-level catalog with
sorry counts, axiom ledgers, and dependency map (analog to
`rh_proof/helper.md`).
