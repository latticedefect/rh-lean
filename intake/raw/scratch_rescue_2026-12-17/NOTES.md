# scratch_rescue 2026-12-17: the last scratch files out of `.lake/`

Tom: "WHY THE FUCK is scratch ignore I told you everything should just be in THERE". The `.lake/*_scratch` folders were
git-ignored build folders (`.lake/` is in `.gitignore`), and sessions on 2026-12-12 and 2026-12-13 left Lean and logs
there that were in no commit. This pass moves every source and text file out of them into this folder, so the repository
holds them.

## What was there (`INVENTORY.tsv`, one row per file)

157 source or text files in `.lake/{alpoge,oai_port,openai_erh,phase_independence,rh_tie_out,twin_gold_fqt,von_koch,
glued_genus,shtuka_rungs}_scratch/`. The other scratch folders (`grh_port_scratch`, `rho_delta_scratch`) held only build
products (`.olean`, `.ilean`, `.ir`, `.c`).

- **Moved here: 118**, kept in their folder layout (`<scratch folder>/<path>`):
  - 83 build or check outputs (`.log`, `.out`);
  - 12 checks: axiom prints (`Axioms.lean`, `AxiomsAll.lean`, `*PoleAxioms.lean`, `widen_axioms.lean`) and environment
    inspections (`Check*.lean`, `dbg_open.lean`, `I_VacuousDoors.lean`);
  - 2 drafts of `Vendor/Dec13/TieOut.lean` (`TieOut.full.lean`, `TieOut.filed347.lean`), each differing from it in about
    1000 lines;
  - `UnderTry.lean`: OpenAI's Theorem 1.1 inputs stated as four open nodes (`sorry`), carried to `CriticalLine`;
  - `RootGRH.lean`: a draft of the GRH root statement (`sorry`). The root is `Theorems/Thm_RH_generalized_riemann_hypothesis.lean`;
  - 17 older copies of `Theorems/` files (before the blueprint attribute and the `Architect` import);
  - 1 file of OpenAI's ERH source as fetched (`Transcendence/Tensor/Flat/Defs.lean`). `Ports/OpenaiErh` holds the ported
    copy, which differs by two `-- PORT:` lines;
  - 1 empty file (`six.lean`).
- **Not moved: 39** files byte-identical to their copies under `Ports/OpenaiErh/`, so their content is already committed.
  They were deleted with the scratch folders below.

None of the 20 moved Lean files is a result missing from the tree: they are checks, drafts of tree files, older copies of
`Theorems/` statements, or statements with `sorry`. So they sit here as intake, not in the built tree.

## The rest (Tom: "FUCKING COMMIT GET RID OF THE GITINGORED SCRATCH AND PUSH")

- **`work_unit64`, `work_unit65`, `work_unit66`, `work_unit68`** (the pipeline's working directories) are committed, and the
  `/work_*/` line is gone from `.gitignore`. Only their `.olean` files stay out (`*.olean` is ignored everywhere).
- **The `.lake/*_scratch` folders are deleted.** Every source or text file in them is either in this folder or
  byte-identical to a committed file (`INVENTORY.tsv`); the rest were build products.
- **`.lake/ym_gap`** is a clone of `latticedefect/ym_gap`, clean and pushed to its own remote. **`.lake/` itself** stays
  ignored: it is Lake's build directory (`build/`, `packages/`).
