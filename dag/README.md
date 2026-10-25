# dag/ — the node registry

`nodes.yaml` registers every node of the proof DAG: the metadata a human needs to find, judge and cite a node. It is
the natural-language side of a statement in `Theorems/`; the Lean statement is authoritative.

## Rules
- **No status field, ever.** Open, reduced, proved or refuted is computed from the compiled Lean (the FinalCheck axiom
  check, the blueprint's `\leanok`, the declaration graph). A status written here could drift or be self-reported.
- One entry per `Theorems/Thm_<id>.lean`, same `id` as the file's slug. An entry is added in the same commit as its
  statement, on a `replan/` branch, and is frozen with it (`statements.lock` covers the statement; this entry carries
  only prose and may be corrected).
- `tier` is one of: `Theorem` (a proved or provable mathematical statement), `Computation` (a finite check backed by a
  certificate in `Certificates/`), `Identification` (an equality of two objects from different sources, to be proved),
  `Conjecture` (open mathematics), `Imported` (a classical result not in Mathlib, kept visible as a leaf until proved).
- `statement` is one paragraph, KaTeX allowed, every variable explained; written so a reader outside the subfield can
  judge whether the Lean says the same thing. `source` cites the paper, page and theorem number, or the Mathlib
  declaration. `receipts` lists `compute/receipts/` folders that bear on the node.

## Entry schema
```yaml
- id: <slug, as in Theorems/Thm_<slug>.lean>
  name: <fully-dotted Lean name>
  tier: Theorem | Computation | Identification | Conjecture | Imported
  statement: >-
    <one paragraph>
  source: <citation or Mathlib declaration>
  receipts: []            # compute/receipts/<date>_<name>/ folders
  blueprint: <LaTeX label used in @[blueprint]>
```
