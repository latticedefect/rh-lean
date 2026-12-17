# sources/ — outside files read for the holonomy field and the all-places note

Fetched 2026-12-12 at Tom's word ("Statement layers"), as sparse shallow clones into a session scratchpad. Only the files
below were read end to end and copied here, unchanged, with their paths. `SHA256SUMS` lists them. Nothing here is
compiled: both sources pin newer toolchains than ours (Lean v4.33.1, Mathlib `0df444a`). Both are Apache-2.0; each
licence is copied beside its files.

## lsernau/grh-lean @ 72fead102f663d5c7a407964a13dc0cf9d977207, folder `grh-compact/`

Lean v4.35.0, Mathlib `56a00585`. Its `NOTICE`: "a rewriting of Levent Alpöge's Lean proof", Copyright 2026 Anthropic, PBC.

- `Challenge.lean`: the five theorems (RH and four Dirichlet `L` statements) with `sorry`, for Comparator.
- `src/Lib/GaloisRep/Main/LocalEmbedding.lean`: `GalRep ℓ E m := Gal(Ω/E) →* GL m (PadicAlgCl ℓ)` (continuity not in the
  definition), `IsGoodAt` (unramified or crystalline at a place), `PolyKillsAt`, `SphericalClause`.
- `src/Lib/GaloisRep/Main/AttachedDefs.lean`: `Attached P ρ` (continuous, trace-nondegenerate, and at most Frobenii the
  characteristic polynomial of `ρ` within every `η` of the Hecke polynomial `P_w`), `SphericalCompat` (every eigenform on
  the standard definite unitary space has an attached representation, unramified or crystalline at spherical places).

Read in the scratchpad and not copied: `src/Lib/GaloisRep/Main/AvatarCompatibility.lean` (head and theorem names only:
`sphericalCompat_of_split`, `sphericalCompat_of_odd`; source Chenevier–Harris 2013 Thm 3.2.3) and the theorem
`SphericalAllRanks.lean:18` (`SphericalCompat E n (card n) w` for all ranks). Later the same day (Tom: "grab it") all of `grh-compact/src` (794 files) was fetched into the
scratchpad. The 80-file cone of `Lib.ClassField.Chebotarev.FrobeniusFilter` is copied into `../grh_port/src/` (scanned,
not read; see `../grh_port/NOTES.md`).

## openai/math @ 0a7d702ba75db81ba09de7600adeefcd637588c1

Lean v4.34.1, Mathlib `d13f23b7`.

- `lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Main.lean`: `dedekindZeta_criticalLine` (every number field), and
  `riemannHypothesis`, Hecke and Artin corollaries, from `critical_line_of_comparison primeTarget hasDigitPrimes
  arithmeticBound gainLowerBound`.
- `…/Activation/Statement.lean`: `ArithmeticBound` (under prime excess, the gain per lane of any admissible configuration is
  eventually bounded above).
- `…/Comparison/Gain.lean`: `Admissible`, `gain`, `UnboundedGain`, `GainLowerBound` (the construction side: arbitrarily
  large gain).
- `…/Resonance/Secant/Cone.lean`, `Spec.lean`: `coneIntegral` over the upper cone `{P : 0 < P₀ < P₁}` of their price
  plane, `MirrorBudget`, `PulseSaturation`.

Read in a session scratchpad: the paper `preprints/The-extended-Riemann-hypothesis-for-Dedekind-zeta-functions-December-11-2026/build/main.tex`
(copied on 2026-12-17 to `openai-erh/preprint/main.tex`, sha256 `7231eac3…`, with `paper.pdf`, its README and the
repository's Apache-2.0 `LICENSE`),
lines 211–297 (the integer model) and 9530–9560 (Proposition `t:jointcone`, joint saturation in the upper cone); the
import lines of the 631 files of `ExtendedRiemannHypothesis/` (they import 30-odd modules of
`OAI.NumberTheory.Transcendence`, a folder of 11,724 files, 97 MB, not fetched).
