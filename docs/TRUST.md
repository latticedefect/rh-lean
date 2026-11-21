# Trust

What is trusted, what checks what, and what no tool can check.

## Trusted
- The Lean 4 kernel (v4.33.1) and, for the final check, a second independent kernel.
- Mathlib at the pinned commit `0df444a`: its definitions of `riemannZeta`, `RiemannHypothesis`, Dirichlet characters
  and L-functions are the meaning of our statements. The comparator confirms the root's constants are stock Mathlib.
- The three standard axioms `propext`, `Classical.choice`, `Quot.sound`.

## Checked mechanically
| Claim | Check |
|---|---|
| the root is Mathlib's `RiemannHypothesis` | `FinalCheck.lean`: `#guard_msgs` on `#print axioms`; comparator `Challenge.lean` states it with Mathlib only, with GRH for Dirichlet `L` (alpo.ge's three statements, no tree root yet) |
| a solution proves exactly its statement | `p2m_exact_reverting` closes the statement from the solution (binder for binder); `#p2m_type_eq` in CI |
| no `sorry`, `axiom`, `native_decide`, `unsafe`, `extern`, `implemented_by`, `partial def`, `#eval`, `debug.skipKernelTC` | `scripts/forbidden-scan.sh` after every `.lean` write and in CI; `#print axioms` on the root |
| statements and definitions unchanged since confirmed | `statements.lock` + `scripts/lock-check.sh` after every shell command and in CI |
| no writes outside the repository, committed statements changed only at their closing line, no pushes to main, no machine changes by the agent | `.claude/settings.json` hooks; CODEOWNERS |
| what each node depends on | the import list of its solution; LeanArchitect's inferred `\uses`; the Stage 1 declaration graph |
| the status of every node | `FinalCheck`'s `sorryAx` list, blueprint `\leanok`, declaration graph; never a stored field |
| a computed fact | `Certificates/` by `decide`/`rfl`, with its receipt folder named in the header |

## Not checkable by any tool
- That a statement means what its name and prose say. This is the auditor's blind read-back and Tom's confirmation
  (Gate A). Where prose and Lean differ, the Lean is what was proved.
- That a receipt's question was the right question. The proposal block is written before the run so this can be judged.

## Not trusted
- Agent reports of success. Only the build is believed.
- Prose status anywhere, including `LIVE_PROOF.md`.
- Sage output, until a certificate checks it in the kernel.
- Tools pulled in without being read (hence `verification/nanoda` was removed until its patches are read).
