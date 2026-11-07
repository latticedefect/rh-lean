# Connect167 definitions for the six unfiled SheetSwap statements (draft, nothing filed)

Files in this folder: `Stubs.lean` (the proposed definition plus the six statements as `Vendor/Nov03/SheetSwap.lean` spells them,
`:= by sorry`), `Equal.lean` (the proposed body equals Connect167's `frobMat` by `rfl`; the two vector facts hold with the body
unfolded). Both elaborate with `lake env lean` and no error (Stubs: only the six "declaration uses sorry" warnings; Equal: clean).

## 1. The six theorems (helper-skipped in unit 41)

Rule (`scripts/pipeline/file_unit.py` line 137): a theorem is listed as a helper if any constant in its type comes from a
`Vendor.*` module other than `Vendor.FLT.Definitions.*`. In `work_unit41/w/run/Plans.Nov03.SheetSwap/used_mods.jsonl` the SheetSwap
theorems whose type mentions `Vendor.Nov01.Connect167` are seven; one of them, `W_comm_B`, is triage-dropped (IN_DAG, `DROP` in the
spec), so six reach the helper branch. All six are absent from `unit41.json` nodes. Statements (namespace `RH.Plans.SheetSwap`
in the intake source, `RH.SheetSwap` after the unit's rename; `open RH.Thesis.FLT167` in section InstanceW):

1. `W_gold1 : frobMat *ᵥ RH.Thesis.GoldenFive.gold1 = -RH.Thesis.GoldenFive.gold1`  (triage: SPECIAL_CASE_OF, closed by rfl/decide)
2. `W_gold2 : frobMat *ᵥ RH.Thesis.GoldenFive.gold2 = -RH.Thesis.GoldenFive.gold2`  (same)
3. `W_iotaK (v : Fin 2 → K5) : castZ frobMat *ᵥ iotaK v = (-1 : K5) • iotaK v`
4. `sigma_comm_W (v : Fin 15 → K5) : sigmaV (castZ frobMat *ᵥ v) = castZ frobMat *ᵥ sigmaV v`
5. `sigma_ne_W : sigmaV (iotaK (E r5 Xb *ᵥ castV ![1, 0])) ≠ castZ frobMat *ᵥ iotaK (E r5 Xb *ᵥ castV ![1, 0])`
6. `one_swap_four_places : (σ facts) ∧ (a) goldE8 ∧ (b) B2(167) on the golden plane with W ∧ (c) order-5 in SL2 ∧ (d) image sum`
   (long conjunction, SheetSwap.lean lines 1123-1163; mentions `RH.Thesis.FLT167.frobMat` three times, inside (b)).

## 2. Connect167 definitions the types mention

Exactly one: `RH.Thesis.FLT167.frobMat : Matrix (Fin 15) (Fin 15) ℤ := frob167.permMatrix ℤ`
(`Vendor/Nov01/Connect167.lean` line 296). Transitively it unfolds to `RH.Thesis.Ramanujan167.frob167`
(`Equiv.swap 4 6 * Equiv.swap 7 8`), already frozen in `Definitions/Def_RH_Thesis_Ramanujan167.lean` (Connect167 reaches it through
`open RH.Thesis.Ramanujan167` from source patch `Connect167_open_frozen`; its own copy was cut by `Connect167_frob167_frozen`),
and Mathlib's `Equiv.Perm.permMatrix`. Nothing else in Connect167 occurs in the six types: `brandt167` there is the frozen
Ramanujan167 one, `frobMat_comm` appears only in the proof of the dropped `W_comm_B`. Every other constant (`K5`, `castZ`, `iotaK`,
`sigmaV`, `E`, `r5`, `Xb`, `castV`, `sigmaMat`, `Bk`, `gold5`, `GD.imageSum`, `GD.gR`, `contrib`, `evR`, ...) is already in
`Definitions/Def_RH_Triangle_SheetSwap.lean` or `Def_RH_Thesis_GoldenFive.lean` (shown by `Stubs.lean` elaborating against them).

## 3. Already bundled?

No. `grep -rl frobMat Definitions Theorems Solutions` finds nothing; it exists only in `Vendor/Nov01/Connect167.lean`,
`Vendor/Nov03/SheetSwap.lean`, and the triage/dupscan tsvs. `frob167` is bundled three times (Ramanujan167, Lattice_BrandtGolden,
NaturalHodge uses the latter), but the permutation matrix `frobMat` is not. Precedent for freezing a definition that lives in a
vendored module: unit 23w2's `external_bundles` entries with `"reuse": true` (also units 8 and 24) are cut from a module's laid-out
text by `vendor.py` (lines 112-114) and the bundle is imported instead; file_unit's helper rule (unit 42's comment) is exactly the
gap this fills.

## 4. Worth it?

- Route: none. `dag/ROUTES.md` lists `RH.SheetSwap` as 98 nodes, 0 open, none on a route; every `RH.SheetSwap.*` row in
  `dag/routes.jsonl` has `live:false`, `reaches_open:[]`, `used_by_doors:[]`. The triage rows for all six say Route: none.
- Duplicates: `W_gold1`/`W_gold2` are SPECIAL_CASE_OF per triage and are the integer-vector form of the `←` direction of the sealed
  `RH.Connect.BrandtGolden.frob_minus_space` (`(∀ i, v (frob167 i) = - v i) ↔ ∃ a b, v = a•gold1 + b•gold2`), though over a
  different `gold1` constant (`GoldenFive` vs `BrandtGolden`) and as a matrix action. `W_iotaK`, `sigma_comm_W`, `sigma_ne_W` have no
  sealed counterpart (dupscan NEW). `one_swap_four_places` is a bundle: every conjunct except the three W facts is already a node
  (`sheets_goldE8`, `sheets_brandt167`, `order5_sheet`, `companions`, `imageSum_split`, ...), so it adds packaging only.
  The proofs already exist and are kernel-checked in `Vendor/Nov03/SheetSwap.lean`; nodes would add statements, not proofs.
- Net: three genuinely new small facts (`W_iotaK`, `sigma_comm_W`, `sigma_ne_W`) plus a bundle, all off every route.

## 5. The change if done anyway (Option A, recommended form)

New bundle `Definitions/Def_RH_Thesis_FLT167Frob.lean` (name via the unit prefix), one declaration, same name so no statement text
changes anywhere:

```lean
import Mathlib.LinearAlgebra.Matrix.Permutation
import Definitions.Def_RH_Thesis_Ramanujan167
namespace RH.Thesis.FLT167
/-- <docstring: what it states, then why on the proof path> -/
def frobMat : Matrix (Fin 15) (Fin 15) ℤ := RH.Thesis.Ramanujan167.frob167.permMatrix ℤ
end RH.Thesis.FLT167
```

Spec edits (sketch; a diff against nothing exists because these files are frozen records, so this is what would be added):

```diff
 # scripts/pipeline/units/unit23w2.json  (external_bundles; needs Tom's yes, it is a sealed unit's record)
+ "Def_RH_Thesis_FLT167Frob": { "reuse": true,
+    "decls": [["Plans.Nov01.Connect167", "RH.Thesis.FLT167.frobMat"]],
+    "why": "the Frobenius flip matrix, frozen so SheetSwap's six W statements can name it" }
```
then `vendor.py unit23w2` regenerates `Vendor/Nov01/Connect167.lean` minus `frobMat` (it imports the new bundle instead; the `frobMat_*`
theorems stay in the vendored module with unchanged names, so the five `Solutions/S_RH_Thesis_FLT167_*` importers are unaffected).
`stubs_plan.py` must also write the bundle file (a `reuse` bundle's file "is never rewritten", so the bundle has to be created by a
unit that owns it: either a small new unit, call it unit43, whose spec lists the bundle without `reuse` and the SheetSwap file
with a `spans` cut of just Parts 7 and 12, `import_bundles: [Def_RH_Triangle_SheetSwap, Def_RH_Thesis_GoldenFive, ...]`,
`import_units: [unit41]`; I did not check that `stubs_plan.py` supports this combination).
file_unit.py: no change. Once `frobMat`'s defining module is `Definitions.*`, `typeMods` no longer contains a `Vendor.*` name
and the helper rule passes the six through. Only the order matters: re-vendor first, then (re)run the Lean stage that writes
`used_mods.jsonl`, then file. `docs/ARCHITECTURE.md` needs no edit.

Option D (fallback, avoids touching Connect167): a source patch in the new unit's SheetSwap file entry replacing `frobMat` and
`RH.Thesis.FLT167.frobMat` in the six statements by `(RH.Thesis.Ramanujan167.frob167.permMatrix ℤ)` (and in the proofs of
`W_iotaK`, `sigma_comm_W`, `sigma_ne_W`, `one_swap_four_places`, where `rw [W_gold1]` still matches syntactically). No new bundle and
no re-vendor, but the statements then spell the body, and the patched `Vendor/Nov03/SheetSwap` is regenerated. Not tested.

## Could not check
- `lake build`, `vendor.py`, `stubs_plan.py`, `file_unit.py` (forbidden); so no check that the re-vendored `Connect167` compiles,
  that the pipeline accepts a span-cut re-filing of an already-filed module, or that the proofs of the six still elaborate against
  the new constant (only `W_gold1`/`W_gold2` by `decide +kernel` on the unfolded body, and the six statements, were checked).
- Docstrings for the six (the spec `review` step) are not drafted; with Route: none, a proof-path "why" cannot be written truthfully.
