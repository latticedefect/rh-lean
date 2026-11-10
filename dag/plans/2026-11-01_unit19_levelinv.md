> History (2026-11-10): the current state is `dag/STATE.md`; this plan is kept as the record.

# Unit 19 — the level involution on FLT's quaternion class set (2026-11-01; Tom, relayed by the coordinator: "lets do it up")

**One pass, statements and solutions together.** Tom's standing instructions for statements proved verbatim from compiled
sources: frozen and sealed in one pass, no blind read-back, no stop for Gate A ("just jam it in there", "why the fucking
readback"); heartbeat raises allowed (none needed). Branch `node/unit19-levelinv` from main 6191bd16.

## 1. Source

`intake/raw/plans_2026-11-01/levelinv/LevelInvolution.lean` (commit 6f42937, written for this unit and compiled at the pin),
one module `Plans.Nov01.LevelInvolution`, the whole file, no preamble, no source patches. It imports only the vendored FLT
theorem `QuaternionAlgebra.IsEichlerOrder.exists_primeHeckeSet_eq_setOf_mul_of_isDefiniteRamifiedExactlyAt`.

The argument (U = `finiteIdeleStabilizer S`, M = `classSetHeckeMatrix U (primeHeckeSet S q')`):
1. FLT's theorem at the ramified prime q' gives π ∈ `primeHeckeSet S q'` normalising U, `π * π = diag(q') * u` with u ∈ U,
   and M = `Matrix.of fun i j => if classSetShift U π j = i then 1 else 0`.
2. `classSetShift U π [x] = [x π]` for every representative: `[x].out = δ x u'` and `u' π = π (π⁻¹ u' π)` with
   `π⁻¹ u' π ∈ U` (`ClassSet.mk_diagonal_mul`, `ClassSet.mk_mul_of_mem`).
3. `diag(q')` is central (its image is `algebraMap ℚ _ q'`), so `[x π π] = [x diag(q') u] = [diag(q') x] = [x]`: the shift is
   an involution σ, and M is `σ.permMatrix ℤ` (σ⁻¹ = σ).
4. Mathlib's permutation-matrix API: `permMatrix_mul`, `permMatrix_one`, `permMatrix_mulVec`, `transpose_permMatrix`; the ℂ
   versions by `Matrix.map_mul` / `Matrix.map_one` along `Int.castRingHom ℂ` and the entrywise cast of a 0/1 matrix.

## 2. Nodes (6), no definitions

All in `RH.Thesis.Ricci.LevelInv`, hypotheses `q'.Prime`, `IsDefiniteRamifiedExactlyAt a b q'`, `IsEichlerOrder S N`:
* `levelHecke_isPerm` (`[DecidableEq (ClassSet U)]`): ∃ π ∈ `primeHeckeSet S q'`, ∃ σ : `Equiv.Perm (ClassSet U)`,
  `(∀ x, σ (ClassSet.mk U x) = ClassSet.mk U (x * π)) ∧ σ * σ = 1 ∧ M = σ.permMatrix ℤ`.
* `levelHecke_sq` (`[Fintype (ClassSet U)] [DecidableEq (ClassSet U)]`): `M * M = 1`.
* `levelHecke_mulVec_one` (`[Fintype (ClassSet U)]`): `M *ᵥ (fun _ => 1) = fun _ => 1`.
* `levelHecke_transpose`: `Mᵀ = M`.
* `levelHecke_sq_complex` (`[Fintype] [DecidableEq]`): `M.map (Int.cast : ℤ → ℂ) * M.map (Int.cast : ℤ → ℂ) = 1`.
* `levelHecke_mulVec_one_complex` (`[Fintype]`): `M.map (Int.cast : ℤ → ℂ) *ᵥ (fun _ => 1) = fun _ => 1`.

These are the fields `T_level_sq` and `photon_level` of `RH.BrandtTower` for the actual object (ℂ-valued matrices on the class
set rather than on `Fin H`). No `BrandtTower` is built: its `ramanujan` field (Deligne) is not available. `Fintype (ClassSet U)`
(finiteness of the class number) is a hypothesis, as in FLT; `DecidableEq` only where `1 : Matrix` needs it.

No J1 promotions: the three lemmas `classSetShift_mk_of_normalizes`, `mul_finiteIdeleDiagonal_natCast_comm`,
`classSetShift_involutive_of_sq` are reached only by `levelHecke_isPerm` (the other nodes go through that node).

## 3. Pipeline

* `scripts/pipeline/units/unit19.json` (source kind plan, `scoped_context`); layout, compile, Stage 1, used-modules pass and
  Stage 2 in the scratchpad exactly as unit 18.
* `stubs_plan.py --units unit19` wrote the six stubs (unchanged script).
* `vendor.py unit19` (unchanged) wrote `Vendor/Nov01/LevelInvolution.lean` (no frozen declarations to remove), the six one-line
  solutions and the closing lines.

## 4. Checks

Axioms of all six sealed statements: `[propext, Classical.choice, Quot.sound]`. statements.lock 705; roots; ledger 6 node rows
(stage verified); nodes.yaml 6 entries; blueprint chapter "The level involution on the class set (2026-11-01)" (6
`\inputleannode`). `lake build`: "Build completed successfully (11178 jobs)"; `lake build Vendor Definitions Theorems`: ok
(11468 jobs); forbidden-scan clean; lock-check ok; receipts-index 49 runs (INDEX unchanged); blueprint built and declarations
checked; `lake build FinalCheck` fails as expected:
`'RH.riemann_hypothesis' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]`.
