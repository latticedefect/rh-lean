# Proof scope and release evidence

Use the project's current build toolchain and permitted axiom policy. Preserve
default proof limits. No `sorry`/`admit`, unproved custom axioms, `native_decide`
or equivalent native shortcuts. Do not change the intended statement just to
make a build pass without recording the mathematical scope change.

## Claim levels

| Label | Required meaning |
| --- | --- |
| `lean_verified` | Intended-object statement proved; reproducible successful build for the identified sources; named transitive axiom audits; independent non-author semantic review. |
| `lean_conditional` | Lean proves the implication, but a substantive mathematical supplier remains unproved. Name it exactly. |
| `lean_candidate` | Packet status for Lean work awaiting complete release validation or independent review; not a completed proof claim. |
| `paper_argument` | Mathematical argument whose full intended scope is not yet verified in Lean. |
| `exact_external` | Exact calculation/certificate outside the Lean proof chain, with provenance and reproducible inputs. |
| `numerical_discovery` | Floating-point, sampled, statistical or empirical guidance. |
| `open` | No completed proof of the specified claim. |

A scoped exact theorem may be fully verified while its connection to the larger
object remains open. Preserve that useful result without promoting its parent.
Only canonical STATE records promotion to `lean_verified`; the task helper does
not accept that evidence level and cannot certify a theorem.
Do not demote intact legacy evidence merely because its manifest format predates
the current one; inspect its source/declaration and saved audit correspondence.

## Before calling a result complete

- Match the statement to the actual source definitions, including physical
  coordinates, complete shells/families, measures, normalizations, all integer
  frequencies/prime powers, taper, floors and relevant height quantifiers.
- List substantive imported hypotheses and their proved suppliers. Finite
  block interpolation does not prove the actual operator embedding; a checksum
  lemma does not certify the enumeration or source polynomial behind it.
- Run the appropriate reproducible build for changed sources and affected
  dependencies. Preserve exact command, toolchain/version, exit status, logs
  and source hashes. A release needs a fresh combined validation; ordinary
  iteration need not repeatedly rebuild unchanged historical releases.
- Audit the named public declarations and actual endpoints transitively, using
  the project's `#print axioms`/audit machinery. Inspect permitted axioms and
  coverage; scanning for forbidden strings is supplementary only.
- Have a non-author inspect semantics and evidence. Freeze reviewed hashes.
  Reassess changes after review; do not carry a PASS over altered sources
  without checking their impact.
- Root integrates; coordinator records the exact level, missing inputs and
  next task. Root updates the minimal current dependency graph, retaining
  transfer, signed control and exact RH implication as distinct obligations.
- Verify prior input/release preservation and account for authorized additions.
  Do not mutate `branch/` or a frozen release to repair a current attempt.
- Save final task packets and snapshot, reconcile agent/job handles, and report
  what remains live. State a completed full RH proof only when the actual
  Mathlib endpoint and every substantive dependency are discharged.

## Infrastructure drift test

Before a helper, audit framework, large enumeration or additional abstraction,
answer: which concrete theorem/decision does this enable, what is the smallest
adequate artifact, and what work resumes once it succeeds? If those answers
are absent, return to the current discovery screen. Clean helper counts and
positive norms are not a substitute for the missing arithmetic idea.
