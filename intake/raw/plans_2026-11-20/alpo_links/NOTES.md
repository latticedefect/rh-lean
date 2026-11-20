# alpo_links — the alpo.ge Lean tree's proof path against ours (2026-11-20, read only)

Tom: "look at our proof paths and route and compare the missing link". Source: `https://alpo.ge/remark.pdf` (4 pages, a claim
of RH and GRH formalized in Lean "without assumptions") and its Lean tree `lean.tar.gz.part01..14` (downloaded by Tom into
`.lake/alpo/`, gitignored; extracted to `.lake/alpo/x/lean/`; never built or run here). Tom: "it compiles but I don't want to
run it" — not verified here.

## Audit (static)
175,187 files, 751,497 theorems; toolchain `v4.33.1`, Mathlib `0df444a` (ours exactly); lakefile TOML. No `axiom`, `sorry`,
`sorryAx`, `native_decide`, `unsafe`, `extern`, `implemented_by`, `#eval`, `skipKernelTC`; nothing redefines
`RiemannHypothesis`. Build-time code: five `run_cmd` (tactic-suggestion deny list), `cpt_copy_thms` (re-adds renamed copies
through `addDecl`, kernel-checked), three tactic `elab`s, 22 tactic macros; no file, process or network access ("`IO.`" is a
namespace of theirs).

## Their path (top layers, read)
- `Main.riemannHypothesis : RiemannHypothesis := rhOfAll` ← `Formalism.VW.rh_of_every` ← `UpperTheory.EveryCharacter`
  (GRH for every Dirichlet `L` on `Re s > ½`) ← `everyCharacter_of_row galoisLocalGlobalStrong_recParameter`.
- `every_character_of_literature_of_vWin (O : OpenLiteratureStatements) (hV : VWin)`; `O` is filled with proved terms.
- `VWin = ∀ ψ : PChar, VWinAt ψ 401`; `VWinAt`: for each window `x ∈ [Y, Y²]` and page `e` with `2^e ≈ x^{2+8ε}`, auxiliary
  primes `q ≡ 3 (8)`, `d ≡ 7 (16)` (`WinPair`, every small odd prime divides `d + 1`), and every number field `E` cut out of a
  cyclotomic field with `2^{e+2} | N` (`IsChiField`): `VVle E ⌊x^Ct⌋ √(exp(x^ε))` — the Galois-cohomology (Ш) lengths of the
  Tate twists `1 ≤ e < t` are finite and `Σ_{l∈S} log l · Σ_e shaLen ≤ √(exp(x^ε))`. The tower in `e` is the 2-power cyclotomic
  (Iwasawa) tower; the file imports `ExplicitFormulaErrorOfHostConditions`: an explicit formula whose error is bounded by
  these lengths.
- `galoisLocalGlobalStrong_recParameter = galoisRepresentations_of_thetaLift tLiftK`; `TLiftK`: theta lifts over a CM field
  `E` with base its maximal real subfield, Hermitian dimension `n` to skew-Hermitian dimension `d` (unitary dual pairs).
- Remark's timeline item 2: `D^p ≡ 0` on a CM curve for `p` inert in `K` (the Stepanov multiplicity at a supersingular
  reduction); item 8: iterated theta lifts `U(X₀) → … → U(X_m)` win multiplicity `m ~ √X`.

## Against ours
| ours | theirs | link |
|---|---|---|
| live path: `weilForm` at every level (`widen_core_ge_three`) | no level-by-level positivity; zero-free right of ½ per character | both from the explicit formula |
| Brandt tower: definite quaternion algebra over ℚ at level `p`; `sector_split` used `p ≡ 2 (3)`, CM disc −108 | CM curve with `p` inert in `K` (`D^p ≡ 0`) | `p` inert in `ℚ(√−3)` is our `p ≡ 2 (3)`; the supersingular reductions of a CM curve at `p` are the Brandt module at `p` (Deuring) |
| icosians: definite quaternion algebra over `ℚ(√5)` | `TLiftK`: unitary groups over CM `E` / real `F` | `ℚ(√5)` is the real subfield of `ℚ(ζ₅)`; a definite quaternion algebra containing `E` is `U(2)` of `E/F` (up to isogeny): our objects are the rank-2 case of their tower |
| Brandt latch: spectra of one tower at growing level; fails by equidistribution (`born_floor_sage`, spread 279) | multiplicity raised along a chain of lifts of growing rank | they grow the rank (`m ~ √X`), not the level |
| Stepanov chase (`plans_2026-11-03/stepanov_chase`): over ℚ "not a count" (`LIVE_PROOF.md`) | the count is the Ш lengths of Tate twists over the 2-power cyclotomic tower, finite and bounded | the missing count |

## The missing link, in one line
Our routes reach the explicit formula and the definite quaternion side (Brandt at `p ≡ 2 (3)`, icosians over `ℚ(√5)`), but
never build a Stepanov auxiliary with multiplicity, and have no nonnegative count over ℚ. Theirs supplies both: multiplicity
from the CM curve's `D^p ≡ 0` at inert `p` (our Brandt primes) lifted along definite unitary theta lifts of growing rank, and
the count from Galois-cohomology lengths over the 2-power cyclotomic tower (absent from our record: "Iwasawa" 0 hits,
"theta lift" 1 hit).

## Not read
Below these layers: `ExplicitFormulaErrorOfHostConditions`, the Ш bounds' proofs, `TLiftK`'s proof, `PublishedInputs` (475
files), the Stepanov determinant itself. Nothing here is built or run.
