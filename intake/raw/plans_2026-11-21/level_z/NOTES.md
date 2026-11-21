# level_z (2026-11-21): the integer Stepanov system in N4's auxiliary slot

Tom: "Build the Z skeleton" (after `alpo_skeleton/N4_MECHANICS.md` §6–7: the slot of N4 is an integer `Z` with divisibility,
count and size; "and we know what the determinant is from stepanov", "the ihara determinate is zeta so see if you can use the
stepanov").

`LevelZ.lean` (namespace `RH.LevelZ`), built on the compiled alpo skeleton by `build.sh` (4 s; it runs
`alpo_skeleton/build.sh` first if `Skeleton.olean` is missing). Output `LevelZ.out`: one `declaration uses sorry`
(`system_on_windows`) and nothing else.

## What it states and proves
- `IntSystem ψ x m`: an integer Stepanov system at the cyclic level of `ψ`, point `x`, multiplicity `m`: `A : Matrix (Fin rows)
  (Fin cols) ℤ`, `0 < rows < cols`; `Z : (Fin cols → ℤ) → ℤ`; primes `S`, exponents `mult`, `count : m · levelCount ψ x ≤
  Σ_{p∈S} mult p · log p`.
- The three obligations, as `Prop`s of a system:
  - (a) `Collapse`: `∀ t, A t = 0 → ∀ p ∈ S, p^{mult p} ∣ Z t`;
  - (b) `Nonzero`: `∀ t ≠ 0, A t = 0 → Z t ≠ 0`;
  - (c) `Size E`: `∀ t ≠ 0, A t = 0 → ‖t‖ ≤ siegelBound → log |Z t| ≤ m · levelMain ψ x + E`, with
    `siegelBound = (cols · max 1 ‖A‖)^{rows/(cols − rows)}` (sup norm of the entries).
- Proved (standard axioms, printed in `LevelZ.out`):
  - `IntSystem.exists_siegel`: Mathlib's Siegel lemma for the system;
  - `IntSystem.levelAuxM`: (a)–(c) give `LevelAuxM ψ x m E`;
  - `windowBound_of_systems`, `everyCharacter_of_systems`, `riemannHypothesis_of_systems`: systems with (a)–(c) at excess
    `m x^{1/2+ε}` on windows give the bound on windows (through `windowBound_of_levelAux`), `EveryCharacter` (through the
    proved windowed Landau step `formB_strip_cyc`) and Mathlib's `RiemannHypothesis`;
  - `ofAux`, `ofAux_collapse`, `ofAux_nonzero`, `ofAux_size`: an auxiliary integer `Z₀` is the system `t₀ − t₁ = 0`,
    `Z t = t₀ Z₀`, at excess `E + log 2` (Siegel's bound is `2` there). So a system is no stronger than an auxiliary
    integer: the content is in a construction of `A` and `Z` for which (a)–(c) are proved, not in the shape.
- Node (`sorry`): `system_on_windows ψ ε hε : HasWindows {x | SystemAt ψ ε x} (3/2)`; `everyCharacter_levelZ` is
  `EveryCharacter` from it (`sorryAx` only through the node).

## What a construction has to supply (the node, field by field)
- (a) from a reason, at every counted prime `p ≤ x` at once: the record's over-`ℤ` collapse is
  `RH.StepanovChase.adams_collapse_mod_p` (`hasseDeriv b (X^{p^n}) ≡ 0 mod p`, `0 < b < p^n`) with `adams_lifts_frobenius`
  (`ψ^p = expand p` lifts Frobenius mod every `p`); the analogue over `𝔽_q` is the sealed Stepanov system
  (`Vendor/Nov01/StepanovSystem.lean`: `stepanov_system_has_solution`, the auxiliary vanishing to order `ℓ` at every point);
- (b) the integer form of `stepanov_constructed_nonzero`;
- (c) a degree or height bound for `Z t` in terms of `‖t‖`, `rows`, `cols` and the entries of `A`, so that Siegel's bound
  gives `m · levelMain + m x^{1/2+ε}` with `m ≈ √x` (`MultWindow`);
- the trivial systems fail (c): the factorial (`m = 1`) misses by `γx` (`RH.GzAuxiliary.Gz_le_factorial`), the rounding auxiliary
  (`exists_aux_rounding_once`) has its size only through the count, the CM-point integers miss by more
  (`gz_auxiliary/scratch/cm_integers.out`).
