# Architecture

One repository with one job: a kernel-checked Lean 4 proof of Mathlib's `RiemannHypothesis`, grown as a DAG of frozen
statements and generated solutions, with nothing trusted beyond Lean's three standard axioms. The layout is Prove2me's
workspace; the operating shape is the one anthropics/fermats-last-theorem used on top of it; the receipt and ledger
disciplines are this project's own.

## Principles
1. **The roots are Mathlib's objects.** `Theorems/Thm_RH_riemann_hypothesis.lean` states
   `theorem RH.riemann_hypothesis : RiemannHypothesis` and nothing else; no file may restate or weaken it. The second root,
   `Theorems/Thm_RH_generalized_riemann_hypothesis.lean` (Tom 2026-11-21), states GRH for Dirichlet `L`-functions right of the
   critical line with Mathlib's `DirichletCharacter.LFunction`, as the comparator challenge's `GRH_for_comparator` does.
2. **Statements live apart from proofs, and are frozen.** `Theorems/Thm_<id>.lean` holds one theorem; once committed
   the only later edit is the closing line that proves it from its solution (the edit hook enforces it).
3. **Solutions are generated, never typed.** `Solutions/S_<id>.lean` is produced from a source project by the
   Prove2me pipeline (declaration graph, proof-span oracle, skeleton subtraction) and carries a provenance header.
4. **Lean is the only status.** Open, reduced, proved is read off the build: `FinalCheck`'s axiom list, the
   blueprint's `\leanok`, the declaration graph. No file stores a status.
5. **Every number has a receipt; every negative is registered.** `compute/receipts/` and `LIVE_PROOF.md` §8.
6. **External theorems not in Mathlib are leaf nodes, never axioms.** `Imported`-tier statements stay visible on the
   frontier until proved.
7. **One environment.** Lean 4.33.1 / Mathlib `0df444a`, Prove2me's default, committed; changed only on a `bump/` branch.

## Layout
| Path | Role |
|---|---|
| `Theorems/Thm_<id>.lean` | one statement each, fully-dotted name under `RH.`, ASCII identifier; open ⇒ ends `by sorry`; proved ⇒ ends `p2m_exact_reverting @P2MW.S_<id>.solution` |
| `Solutions/S_<id>.lean` | `theorem solution` in `namespace P2MW.S_<id>`; imports exactly the `Theorems.Thm_*` it cites plus Mathlib; a solution importing an open statement is a reduction |
| `Vendor/<X>/<M>.lean` | a plan module laid out at Gate A, compiled once (`scripts/pipeline/vendor.py`, Tom 2026-11-01: "yeah please here"): minus the declarations frozen in `Definitions/`, node theorems renamed `<name>_vendored`; a vendored solution is `theorem solution : type_of% @<name>_vendored := @<name>_vendored`; scanned like `Solutions/`; every proof still kernel-checked, once; a later-wave bundle that imports a sealed statement (rule J2) cannot be imported by its own source module, so the declarations depending on it move to `Vendor/<X>/<M>_wave<k>.lean` (`vendor.py <unit> <stage> --wave k`) |
| `Vendor/FLT/...` | Anthropic FLT's Frobenius↔Hecke closure (the 1217 files behind `CerednikDrinfeld.ssFrobMatrixC_apply_eq_classSetHeckeMatrix_primeHeckeSet_of_forall_toValuationSubring_eq_comap_moduliPlace`, axioms the trio; and, by `--extra`, the 20 files that state the FLT inputs of `brandt_ramanujan` but not their proofs, Tom 2026-11-19: "Statements only (20 files)", `intake/raw/plans_2026-11-16/brandt_ramanujan/`, less `Def_AlgebraicCurve_Repartitions`, which `Vendor/P2M` already carries (rule P2MDUP: not vendored, importers point at the `Vendor/P2M` copy); 1236 files), anthropics/fermats-last-theorem @ 6e837e753555 (Apache-2.0), library code, Tom 2026-11-01 (relayed): "download and fix this". `scripts/pipeline/vendor_flt.py <layout> --extra <fetched>` places FLT's `Definitions/`, `Theorems/`, `P2M/Sol/` under `Vendor/FLT/` with the import lines rewritten; FLT's five Definitions files frozen here as unit-17 bundles are not duplicated (their importers import our `Definitions.*`); FLT names and namespaces as upstream (not under `RH.`). Every other change is marked `-- PORT:`: rule INST (anonymous instance names follow the module root, `_definitions` → `_vendor`) and the minimal Mathlib-drift fixes (FLT pins Mathlib db584cd) recorded in `scripts/pipeline/vendor_flt_ports.json` (the script re-applies them and `--record` rebuilds the file from the tree); proofs only, never a statement or data. Unit 17's `Vendor/Oct31/GaloisDickson` imports `Vendor.FLT`'s copies of the four FLT files it had pasted (`vendor.py`, config `vendor_drop`); scanned like `Solutions/` |
| `Vendor/P2M/...` | the platform-verified Prove2me sources fetched 2026-11-02 (`intake/raw/prove2me_fetch`, Mathlib `0df444a`), library code, Tom: "sure run it". `scripts/pipeline/vendor_p2m.py <fetch-dir>` places the import closure of the Proved theorems of the research namespaces (ConnesRZ, ConnesGreen, Zeta23, Bochner, DeBruijnNewman, Poisson, WeilConjectures, ...) under `Vendor/P2M/{Definitions,Theorems,Sol}` with import lines rewritten, each platform statement closed by its solution (`p2m_exact_reverting`), raw solutions laid under `namespace P2MW.S_<key>` (rule WRAP; a compile-driven exception list, rule PRIV), files already in `Vendor/FLT` or `Definitions/` redirected (DUP, checked), 96 prose comments respelled for the scan (rule SCAN), one hand fix in `vendor_p2m_ports.json`; Open statements and the Hasse closure (it redeclares constants of `Vendor/FLT`) are not vendored. Platform names and namespaces as upstream; its 26 headline nodes are `RH.P2M.<platform name>` (`scripts/pipeline/nodes_p2m.py`). Scanned like `Solutions/` |
| `Definitions/Def_<name>.lean` | defs, structures, instances, trivial simp lemmas; frozen once a statement uses them |
| `Certificates/Cert_<name>.lean` | data from `compute/`, checked by `decide`/`rfl`; never `native_decide` |
| `Refutations/` | `theorem <id>.refutation : ¬ <statement>`; a disproof is a first-class outcome |
| `ForMathlib/` | general lemmas in Mathlib's layout, upstream candidates |
| `P2M/Util.lean` | FLT's tactics (`p2m_exact_reverting`, `#p2m_type_eq`, namespace plumbing), verbatim |
| `FinalCheck.lean` | `#guard_msgs` on `#print axioms RH.riemann_hypothesis`; explicit target until it passes, then default |
| `intake/` | material copied in as-is to be read and rebuilt; not built; shrinks as the ledger fills |
| `dag/nodes.yaml`, `dag/transfer.yaml` | node registry (no status) and the transfer ledger |
| `compute/sage/`, `compute/receipts/`, `compute/INDEX.md` | generators, append-only dated receipts, generated index |
| `blueprint/` | LeanArchitect + leanblueprint: the human-readable DAG with `\leanok` from Lean |
| `LIVE_PROOF.md` | the map; §8 the register of negatives |
| `literature/`, `paper/` | references (`papers/<key>.{pdf,md}`, `refs.bib`); the write-up with dated frozen versions |
| `docs/` | this file, `TRUST.md`, `SWARM.md` |
| `scripts/` | the two Prove2me extraction scripts; `forbidden-scan`, `mk_roots`, `blueprint`, `receipts-index`; `hooks/` |
| `.claude/settings.json`, `.mcp.json` | hooks that enforce the rules on Claude; lean-lsp MCP |
| `.github/` | CODEOWNERS; workflows |

## The flow (where work stops)
Since 2026-11-10 (Tom: "why do we freeze things in the first place"): routes are built and wired in `intake/` first (each
chain tested in Lean, each route's open input named in `dag/STATE.md`); a route is frozen in one pass when it is assembled and
Tom says so. Freezing is the record, not the work (`CLAUDE.md`, "Wiring first, freezing last"). Branches are no longer used
(2026-11-06); the gates below are the freezing steps on `main`.
```
exp/<name>       Sage run → receipt folder → verdict; negative ⇒ LIVE_PROOF §8 the same day → PR (data only)
replan/<topic>   STATEMENTS ONLY: Thm_ stub + nodes.yaml entry + @[blueprint] + blind read-back
                 GATE A: Tom compares read-back to intent and merges. Statement frozen.
node/<id>        ONE SOLUTION: S_<id>.lean generated from the source; the stub's closing line; build, scan,
                 #p2m_type_eq; FinalCheck lists remaining sorryAx       GATE B: PR, auditor review, Tom merges, tag sealed/<id>
platform         when Tom says: private mission on Prove2me; statements then solutions, leaves first; verdicts into LIVE_PROOF
root             FinalCheck passes → default target → comparator on a Linux box          GATE C
```
Main holds only: the pin and tooling, confirmed statements, merged solutions, receipts, documents. Never a solution
with `sorry`, never an unconfirmed statement, never an unreceipted number, never a hand-written status.

## Moving material in
Nothing is vendored. Sources (`new-physics/brandt_bridge`, the OpenAI-side Bridge modules, the thesis Lean) are read
in place or copied into `intake/` to be read; the pipeline's Stage 1/2 run against the built source; the generated
file is rebuilt clean on the pin; `dag/transfer.yaml` records source path, commit, declaration, destination and stage.
Receipts and the thesis chapter are cited by path and commit, not copied. `LIVE_PROOF.md` moves once and then grows here.

## Branches and commits
Trunk-based. `main` protected by hooks (and by GitHub rules when available); every change on a short branch:
`infra/`, `exp/`, `replan/` (statement changes only, never mixed with proofs), `node/<id>` (one solution), `bump/`
(the pin). Commit prefixes `infra:`, `node(<id>):`, `replan:`, `exp:`, `bump:`. A proved node gets an annotated tag
`sealed/<id>`; a frozen paper version gets `paper/v<N>`.
