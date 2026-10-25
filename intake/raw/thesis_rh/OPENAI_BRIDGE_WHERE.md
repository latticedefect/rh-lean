# Where the OpenAI bridge work is (2026-10-24; brought current 2026-10-25)

The RH work since 2026-10-19 lives in `new-physics/openai-math/` (branch `thesis-bridge`, local only; the folder is
excluded from this repository through `.git/info/exclude`). Start at `openai-math/LIVE_PROOF.md`:
- §0: where the work is, the terminal theorem, the counts;
- §1–§3: OpenAI's proof, the sockets, every Bridge theorem with its open input;
- §5: supporting results; §6: how to work there (wiring report, rules);
- §7: the inventory of the thesis's bits, OpenAI's slot, the finding, the synthesis, the Sage of 2026-10-20..23, the
  work of 2026-10-16..20, where everything sits after the merge of 2026-10-24 (§7.7), the assembled chain (§7.9), the
  Lean checklist (§7.10), the night of 2026-10-24 in full (§7.12), the index by object (§7.13), the connections (§7.14);
- §8: the register of negatives, scratch tests, conditional certificates and corrections, by date.

**In this repository:**
- `BRIDGE_RECORD_2026-10-21_to_25.md` (this folder): verbatim copy of LIVE_PROOF §7.9–§7.14 and §8 as of 2026-10-25.
- `new-physics/brandt_bridge/`: the Mathlib-only Lean twin (no OpenAI imports; `lake build` from that folder). The Brandt
  forward route to `L(η)` is complete there (`ForwardZeros.brandt_rows_zeroFree_iff`, `HermiteBiehler`); the night's files
  are being ported into it on 2026-10-25 (see the commit log of `brandt_bridge/`).
- `OPENAI_QUASI_RH_GAP_2026-10-19.md`: notes 4a–4u (2026-10-19..20), §5–§6.

**Terminal theorem (OpenAI tree):** `KappaRH.riemannHypothesis_of_kappaOne : (P : PreTower) → (∀ k, KappaOne P k) →
RiemannHypothesis`, standard axioms. It stands on OpenAI's *definitions* of the target (`LFunction η₀ = ζ·L(χ₋₃)`,
`regularizedL`) and not on their 7/8 theorem, probe or contract (LIVE_PROOF §7.12.16). The ζ-tower port to the clean tree
replaces `LFunction η₀` by Mathlib's `riemannZeta · DirichletCharacter.LFunction χ₋₃`.

The Sage results and scratchpads of the side sessions are copied under `openai-math/research/`. The chapter
evaluations of 2026-10-17..18 are `new-physics/chapter*_evaluation.md` with `new-physics/checks/`.
