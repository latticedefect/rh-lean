# debruijn/: the OpenAI repo's de Bruijn–Newman work, ported, and tied to the sealed Pólya heat flow (2026-11-01)

Tom: "de Bruijn–Newman is correct but you should look at the OpenAI repo, I think they did some de Bruijn".
Intake only. Nothing committed; `lake build` not run. Both files compile alone with `lake env lean` (about 2 s each), 0 errors,
0 warnings; every `#print axioms` is `[propext, Classical.choice, Quot.sound]`.

## Hits (OpenAI repo, `OAI/` in both trees; searched DeBruijn, Newman, LambdaDN, heat flow, H_t, Polya kernel, realRooted, Laguerre, Xi, Hermite–Biehler)
The whole of OpenAI's de Bruijn work is ONE file. The two trees are byte-identical for it.

`OAI/Bridge/DeBruijnLadder.lean` (65 lines; Oct 20), imports only `OAI.NumberTheory.DirichletL.Detector.FinalAssemblyUnconditional`:
| name | statement | sorry / axiom | rh-lean already has it? |
|---|---|---|---|
| `IsNontrivialZero` | `ζ s = 0 ∧ 0 < Re s < 1` | none | yes: `RH.Thesis.IsNontrivialZero` (identical) |
| `zeta_one_sub_eq_zero` | nontrivial ρ ⇒ `ζ(1-ρ) = 0` | none (Mathlib only) | no |
| `near_line_of_zero_free` | `ζ ≠ 0` on `Re s > θ` ⇒ every nontrivial zero has `|Re ρ − ½| ≤ θ − ½` | none (Mathlib only) | no |
| `zeros_near_line` | `|Re ρ − ½| ≤ 3/8` | **depends on the trunk's `zeta_nonzero` (7/8 zero-free)**; that chain's closure includes `Detector/DetectorInverseMarkedField.lean`, a known `sorry`, via `FinalAssemblyUnconditional` | no |
| `ladder` | `(θ-½)²/2` at θ = 7/8, 5/6, 3/4, 1/2 is 9/128, 1/18, 1/32, 0 | none | no |
The three consumers (`HilbertPolya`, `CMTower`, `HalfFill`) only call `near_line_of_zero_free`.
Everything else that matched in `OAI/` is unrelated: the `Haar*Heat*` / `RCDHeat` files (heat semigroups on groups / metric measure
spaces), `DefocusingNLS/.../Laguerre*` (Laguerre polynomials for NLS), `BiholderTransport/.../Jensen*` (Jensen's inequality),
`LeeYangProof` ("Newman 1974" = the Lee–Yang / Asano citation). No `H_t`, no `e^{t u²}`, no Pólya kernel, no `RealRooted`, no
Λ, no Newman monotonicity, no de Bruijn `t ≥ t₀` bound. The ladder's docstring says the real content ("`Λ ≤ Δ²/2`") lives in the
thesis's `RHClose.LambdaWeld.lambda_le_of_zeros_near_line` (Lean 4.28 tree), which OpenAI's file only feeds; it is NOT in the OpenAI tree.
The repo `.md` files (LIVE_PROOF, CONTENTS, WHERE) say the same (LIVE_PROOF rows 38-39, `DeBruijnLadder`, `LambdaWeld`).
Statement-level checks: de Bruijn–Newman, Λ, Laguerre–Pólya are not in Mathlib at the pin (nothing to reuse).

## Ported (`DeBruijnLadder.lean`, namespace `RH.Bridge.DeBruijn`, credit in header)
Verbatim: `IsNontrivialZero`, `zeta_one_sub_eq_zero`, `near_line_of_zero_free`, `ladder`. NOT verbatim: `zeros_near_line` →
`zeros_near_line_of_sevenEighths (hzf : ∀ s, 7/8 < s.re → ζ s ≠ 0)` (the sorry-carrying trunk import is dropped and its one input
becomes a hypothesis). Imports: `Mathlib.NumberTheory.LSeries.RiemannZeta` + two tactic modules.

## Connected to the sealed flow (`Connect.lean`; imports the sealed Polya/Xi theorems only)
* `H_zero_eq_zero_iff : H 0 z = 0 ↔ RH.Thesis.IsNontrivialZero (1/2 + I z)` (from sealed `H_zero`, `xiLine_eq_xi`, `xi_zero_iff`).
* `near_line_of_zero_free'` : the ladder lemma re-run on the sealed `IsNontrivialZero` (defeq to the ported one).
* `stripAt_zero_of_zero_free` : ζ ≠ 0 on `Re s > θ` ⇒ every zero of `H 0` has `|Im z| ≤ θ − ½`; `stripAt_zero_of_sevenEighths`: `≤ 3/8`.
* `StripAt t δ`, `realRooted_iff_stripAt_zero : RealRooted t ↔ StripAt t 0`, `stripAt_zero_of_zero_free'`.
* `realRooted_zero_iff_rh : RealRooted 0 ↔ RiemannHypothesis` (⇒ is sealed `rh_of_realRooted_near_zero` at `t = 0`; ⇐ new, short).
  So the flow's `t = 0` slice is exactly RH; the strip results are the ladder θ ↦ δ = θ − ½ → 0 on that slice.
* `DeBruijnTransfer δ : Prop := StripAt 0 δ → ∀ t ≥ δ²/2, RealRooted t`, a NAMED HYPOTHESIS (de Bruijn 1950 in this file's
  normalisation; hand rescale of the classical `t_cl ≥ b²/2` with `t_cl = 4t`, `b = 2δ`, since `Φ = Φ_CNV(u/2)`; δ = ½ gives the
  thesis's `t ≥ 1/8`). Conditional results (no new proof content, only plumbing): `realRooted_of_zero_free_of_transfer`,
  `realRooted_of_sevenEighths_of_transfer` (given the 7/8 zero-free hypothesis and `DeBruijnTransfer (3/8)`: `H t` real-rooted for `t ≥ 9/128`).

## What is left
* Not available short: any proved real-rootedness of `H t` for `t ≥ t₀` (de Bruijn's bound; in rh-lean it needs the thesis's
  `DeBruijnStrip.deBruijnLargeTime_sharp` / `LambdaWeld.lambda_le_of_zeros_near_line`, whose closure carries `scaffold_*` axioms, so it is
  `DeBruijnTransfer`, a hypothesis here), Newman monotonicity (`RealRooted t₀ ⇒ RealRooted t` for `t ≥ t₀`, thesis `NewmanMonotone`/
  `NewmanGeneral`, not ported), zero motion in `t`. A clean re-proof of the transfer at the pin (argument-principle / Hurwitz + the heat
  equation for `H_t`) is the real next item; the sealed `H_differentiable`, `H_jointContinuous` and `H_zero` are the inputs it would use.
* The 7/8 zero-free input itself still comes from the OpenAI trunk and its `sorry`; the ladder values below 7/8 (5/6, 3/4) are `Ceiling.lean`'s
  conditional ceilings, not unconditional.
* Ledger: nothing here is in `dag/transfer.yaml`; it is intake. `Jensen.lean`/`LogConcave.lean` (jensen/) are the Turán side
  (necessary conditions for `Λ ≤ 0`); no overlap with these files.
