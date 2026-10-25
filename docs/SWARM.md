# Roles and rules for agents

Agents do not exist in this repository yet; these are the rules any agent will run under when Tom decides to define
them. Until then every agent launch is an explicit, per-case yes from Tom.

## Roles
| Role | Model | May edit | Must not |
|---|---|---|---|
| Planner | Opus | `dag/`, `replan/` branches (statements, registry, blueprint annotations), documents | write solutions; merge |
| Prover | Sonnet | one `Solutions/S_<id>.lean` on its own `node/<id>` branch, and that statement's closing line | touch any other node, a frozen file, or the pin; type a proof by hand (solutions are generated) |
| Auditor | Opus, fresh context | nothing | see the informal statement or intent before writing a read-back; it sees only the Lean |
| Refuter | Sonnet | `Refutations/<id>.lean` on its own branch | — |

Never Fable. Every agent call names its model.

## Rules that bind every role
- Do only what was asked, in the smallest form that is still that thing; then stop and report.
- When a step fails or needs a prerequisite: stop, state the failure in one line, list the options, wait.
- No installs, uninstalls or configuration on the machine. No file outside the repository. No `cd` out of it.
- One node per branch; one PR per concern; statement changes never mixed with proofs.
- A build result is reported as the build printed it. "Done" means: builds, scan clean, lock ok, `#p2m_type_eq` ok,
  FinalCheck's axiom list shown.
- A negative result is written to `LIVE_PROOF.md` §8 and its receipt folder the same day.
- Nothing is pulled from outside (a repo, a patch, a script) without having been read end to end.

## Gates
Gate A (statement): blind read-back matches intent; Tom merges. Gate B (solution): PR with build, scan, lock,
type-equality, cited-imports-only; auditor review; Tom merges; `sealed/<id>` tag. Gate C (root): FinalCheck passes;
comparator on Linux.
