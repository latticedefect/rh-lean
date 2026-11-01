# Ruelle's Lee–Yang circle theorem (`ruelle_core`) ported to the pin (intake, not built)

Tom: "whats ruelle core", "yeah lets see if we can use it". Folder `intake/raw/plans_2026-11-01/ruelle/` (untracked; nothing
committed, `lake build` not run, no branch switch). Pin: Lean v4.33.1 / Mathlib `0df444a3`.

## Sources (read-only) and what was done to them
Source tree: `/Users/tomblackburn/Developer/new-physics/thesis_final/16_riemann_hypothesis/lean_rh_final/` (Lean v4.28).
`lean_flt_base/rhclose_port/ClassicalRH/LeeYang/*` (declared v4.33.0) is byte-identical to it for `NSpinFull`, `AsanoLemma`,
`Brandt167` (checked with `diff -q`; its `PORT_NOTES.md` says those 743 modules were copied and never compiled), and `lean_clean/`
(v4.31) has no LeeYang directory, so the copies below are from `lean_rh_final`. The older `lean/Framework/Vendored/LeeYangNSpinFull.lean`
(with the `sorry`) was not used.

| File here | Source | Change |
|---|---|---|
| `Proof.lean` | `ClassicalRH/LeeYang/Proof.lean` | none (byte-identical) |
| `Full.lean` | `ClassicalRH/LeeYang/Full.lean` | line 1 import only |
| `AsanoLemma.lean` | `ClassicalRH/LeeYang/AsanoLemma.lean` | line 1 import only |
| `NSpinFull.lean` | `ClassicalRH/LeeYang/NSpinFull.lean` | lines 1-3 imports only |
| `BrandtData.lean` | `ClassicalRH/BrandtData.lean` | none (byte-identical) |
| `Brandt167.lean` | `ClassicalRH/LeeYang/Brandt167.lean` | lines 5-6 imports only |
| `PrimonFerromagnet.lean` | `RHClose/PrimonFerromagnet.lean` | line 5 import `RHClose.LeeYangDoor` -> `Plans.Nov01.Ruelle.LeeYangFamily`; line 6 import `RiemannHypothesis.PrimonGasLeeYang` dropped (used only in a docstring); `open ... RHClose.LeeYangDoor` -> `open ... RH.ConnectRuelle` (`isingZ_ne_zero_of_norm_gt_one` lives there now) |

Imports respelled `ClassicalRH.LeeYang.X` / `ClassicalRH.BrandtData` -> `Plans.Nov01.Ruelle.X` (modules named like the `Plans.Nov01.*`
hasse intake). **Version drift: none.** Every ported file elaborated on the first try at the pin; no proof was edited. Statements verbatim.

New glue (written here, not from the thesis): `LeeYangFamily.lean`, `Ising167.lean`, `PrimonStages.lean`.
`LeeYangFamily.lean` contains `isingZ_inv` and `isingZ_ne_zero_of_norm_gt_one` copied verbatim from the thesis
`RHClose/LeeYangDoor.lean` lines 66-134 (only dependencies: `ruelle_core`, `Brandt167.isingWeight_compl`; the rest of that file imports
`RiemannHypothesis.LeeYangBridge` and was not ported).
`connect_leeyang/RealZeroDoor.lean` (another agent's, uncommitted, sha256 prefix `28cd79601cfd96ef`) is compiled read-only into
`.lake/ruelle/build` and imported; it was read end to end first.

## Build (nothing outside the repo, nothing installed)
`.lake/ruelle/c.sh Stem` (gitignored) runs `lake env sh -c "LEAN_PATH=$LEAN_PATH:.lake/ruelle/build lean -o ... file"` as in
`.lake/hasse/c.sh`. Order: `Proof`, `BrandtData`, `Full`, `AsanoLemma`, `NSpinFull`, `Brandt167`, (`../connect_leeyang/RealZeroDoor`),
`LeeYangFamily`, `PrimonFerromagnet`, `Ising167`, `PrimonStages`. All 0 errors. Warnings: linter/deprecation only (`push_neg`, unused names).
Whole port takes about 3 s per file; `NSpinFull` 3 s.

## Axioms (scratch `#print axioms`, not left in the files), as printed
```
'ClassicalRH.LeeYang.NSpinFull.ruelle_core' depends on axioms: [propext, Classical.choice, Quot.sound]
'ClassicalRH.LeeYang.NSpinFull.lee_yang_at_level_167' depends on axioms: [propext, Classical.choice, Quot.sound]
'ClassicalRH.LeeYang.Brandt167.brandt167_zeros_on_circle' depends on axioms: [propext, Classical.choice, Quot.sound]
'ClassicalRH.LeeYang.AsanoLemma.asano_general' depends on axioms: [propext, Classical.choice, Quot.sound]
'ClassicalRH.LeeYang.AsanoLemma.biaffine_split' depends on axioms: [propext, Classical.choice, Quot.sound]
'ClassicalRH.BrandtData.B167_eichler_relation' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.ConnectRuelle.wZ_zeros_real' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.ConnectRuelle.rh_of_leeYang_ising_approximants' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.ConnectRuelle.leeYang_limit_realZeros' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.ConnectRuelle.ising167_zeros_on_circle' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.ConnectRuelle.brandt167_two_circle_theorems' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.ConnectRuelle.ihara_rh_of_leeYang_site' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.ConnectRuelle.rh_of_primon_stages' depends on axioms: [propext, Classical.choice, Quot.sound]
'RHClose.PrimonFerromagnet.primonZ_zero_re' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.ConnectRuelle.eichler_mass' depends on axioms: [propext]
```

## Stale prose in the ported files (not code; kept verbatim)
`forbidden-scan.sh` does not scan `intake/`, but a move into `Vendor/` would need these reworded (words `sorry`/`axiom` in comments):
`Brandt167.lean:174` ("Inherits `ruelle_core`'s sorry" — stale, `ruelle_core` is proved), `NSpinFull.lean:27, 622, 671, 721` (history of the
old gap, including line 721 "Ruelle A2 (sorry)" — stale), `Proof.lean:15, 30, 153, 233, 235`, `Full.lean:24, 27, 84`, `BrandtData.lean:10`.
No `sorry`, `axiom`, `native_decide`, `#eval`, `unsafe`, `extern`, `implemented_by`, `partial def` as code anywhere in this folder
(`grep -nE` over the folder returns only the lines above). `decide +kernel` is used in `Ising167.lean`.

## The sign correction (why `ruelle_core` is true)
`isingZ` weights `exp(-2 beta * sum_{i in S, j not in S} J i j)` (ferromagnetic); the thesis's earlier `+beta` weight made `ruelle_core`
false (n = 2 counterexample in the `NSpinFull` header, 2026-09-03). The proof is `asano_general` (triangle inequality, no Rouché) +
`biaffine_split` + four weight-ratio lemmas + `edge_step` + strong induction on the number of nonzero off-diagonal entries of `J`.
`ruelle_core` needs only `beta > 0`, `J >= 0`, `J` symmetric (not `J <= 1`; `lee_yang_at_level_167` adds `J <= 1` redundantly).
`isingZ` only reads off-diagonal entries of `J`.
