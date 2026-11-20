# stepanov_windows — the alpo.ge tree's size bound, lifted and wired to our `Gz` door (2026-11-20)

Tom: "like you are supposed to understand what they did and wire it in my path", "no sealing / just commit and continue to
drive". `StepanovWindows.lean` (`RH.StepanovWindows`, imports the sealed `Vendor.Whole.Nov20.GzDoor`; standard axioms;
compiled with `lake env lean`; not sealed).

* Lifted as written (namespace only) from their `Formalism/SizeWindowBrackets/ChainSlopeWindows/LipschitzWeightAndMinimum.lean`
  (`SZ.rp`, `nT_bound`, `T1`–`T4`, lines 17–115; `proposition_size_bound`, lines 507–592) and
  `Formalism/SizeWindowBrackets/GrowthBoundGivesRiemannHypothesis.lean` (`SizeWindows`). Mathlib-only real algebra, read end
  to end.
* `size_bound` (their `GrowthSizeBound`): the size windows plus
  `nT · m · b · (nT2/n)/2 · (Gx − 4x^{1/2+ε}) ≤ Err + 2 nT m b/x` give `Gx ≤ x^{1/2+(C+3)ε}`.
* **`riemannHypothesis_of_stepanov_windows`**: such data at every large `x`, for every small `ε`, give `RiemannHypothesis`,
  through `RH.GzDoor.riemannHypothesis_of_Gz_bound` with `σ = 1`. This is their `GrowthBoundGivesRiemannHypothesis` on our
  side.

## What feeds it in their tree (read, `GrowthBoundGivesRiemannHypothesis.lean`, 183 lines)
`GrowthInequalityForm`: under `AskMainBalance` and `HostFacts D`, and `GrowthInequalityHypotheses`, the inequality above
holds with `nT = |TT|`, `nT2 = |T2|`, `n = |H|` (a finite abelian group `H`). Its parts:
* `topExcess` = mean over `u0 ∈ H` of `Σ_{t∈TT} Σ_{j<m} (ASK(a_t, t, w_{u0,j}) − Re MAIN(a_t, w_{u0,j}))`, bounded by `Err`;
* `ThickPartTranslateMean`: the character average over the thick part is `(δ₂ b/2) · Gsig(A/b)`, with
  `Gsig = GPsi(1) + GPsi(ψ) − GPsi(χ) − GPsi(χψ)` (four characters of `E0 × H`);
* `ValuesAtX`: `‖GPsi(ψ, x)‖ ≤ x^{1/2+ε}` at the three nontrivial ones — a square-root bound at those characters, an input.
So `Gz` is the trivial-character term of a four-term sign combination whose total is the `ASK − MAIN` excess.

Like every door here, the hypothesis is RH-strength (a `Gz` power bound gives data satisfying it); the content is in
`ASK`, `MAIN`, `HostFacts`, `AskMainBalance`, not yet read.
