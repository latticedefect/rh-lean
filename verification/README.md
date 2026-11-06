# verification/ — the final rungs of the validation ladder

Both checks are for the day the root `RH.riemann_hypothesis` is proved; until then `Solution.lean` does not build and
these folders are the contract. Scripts and patches are from anthropics/fermats-last-theorem (Apache-2.0,
`LICENSE.flt-tools`), with only the theorem names changed. Linux only (bash, git, python3, GNU coreutils; nanoda also
needs `patch`, `cargo`). Not runnable on this Mac as written.

- `comparator/`: `Challenge.lean` states `RiemannHypothesis` with Mathlib only (`sorry` by design);
  `Solution.lean` proves the same statement from the tree. `run.sh` fetches leanprover/comparator and lean4export at
  the toolchain's tag, replays the whole proof, Mathlib included, through the Lean kernel, and checks the statement and
  every constant it mentions are identical to the challenge. Verdict: last line of `.verify-work/wrapper/comparator.log`.
- `nanoda/`: an independent kernel in Rust re-checks the exported environment. `patches/` are FLT's four performance
  and instrumentation patches; none touches a typing rule.

Daily, on this machine: `lake build FinalCheck` (axiom check under `#guard_msgs`) and `lean4checker` over our own
modules; those are rungs two and three. These two folders are rung four.
