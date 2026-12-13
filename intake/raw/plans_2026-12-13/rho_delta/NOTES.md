# rho_delta — Deligne's `ρ_Δ` through grh-compact (2026-12-13)

Tom, relayed by the glued-genus session: "Yes, build it", "does open AI rh have the galois as well maybe shorter or the
more compact levent one", "glued genus is going to compact, fresh session agent". The goal was to close the node
`DeligneDelta ℓ` (`../rank16_holonomy/Rank16Defs.lean`) with the Galois representations of grh-compact, so that
`GlobalHolonomy (rank16 nbrOdd)` would rest on the genus's own neighbour count `CountCL` alone
(`../../plans_2026-12-12/glued_genus/Rank16Count.lean`, `globalHolonomy_rank16_of_count`).

## Result

**Not closed, and grh-compact cannot close it.** Every theorem in grh-compact that attaches Galois representations
(`sphericalCompat_std`, `sphericalCompat_of_split`, `sphericalCompat_of_odd`, `avatarCompatAt_of_stablyUnram`) assumes
`StablyUnram E`: the CM field `E` contains a primitive 5040th root of unity (`Lib/Adelic/Adeles/CoprimeValuation.lean:231`;
`WeilData E` extends it, `Lib/General/NumberTheory/UpsilonValues.lean:30`). Two consequences:
- A Frobenius element inside `Gal(ℚ̄/E)` lies over 2, 3, 5, 7 or over a prime `p ≡ 1 (mod 5040)`
  (`frob_of_fixes_root5040`). The representations attached over `E` see `Δ` only at those primes. Their other local data
  (Hecke polynomials at split places of higher degree) are at `Frob_p^f`, with `f` a multiple of the order of `p` mod 5040.
- So they see `ρ_Δ` only through its restriction to `Gal(ℚ̄/ℚ(ζ₅₀₄₀))`, and `ρ_Δ ⊗ χ` has the same restriction for every
  Dirichlet character `χ` mod 5040. In Lean, for `χ₋₃` (the sign of `ℚ(√-3) ⊂ ℚ(ζ₃) ⊂ ℚ(ζ₅₀₄₀)`): `ρ ⊗ χ₋₃` equals `ρ` on
  every `Gal(ℚ̄/ℚ(ζ_N))` with `3 ∣ N`, and has trace `-τ(p)` where `ρ` has `τ(p)`, at every `p ≡ 2 (mod 3)`
  (`deligneDelta_twist`).

No descent from fields of this kind fixes the twist: the intersection of all of them contains `ℚ(ζ₅₀₄₀)`. So route (b)
yields at best `ρ_Δ` up to a Dirichlet twist mod 5040. The traces `τ(p)` at `p ≢ 1 (mod 5040)` that `DeligneDelta` asks for
need an input outside grh-compact. The classical route (Harris–Taylor, BLGGT patching) uses CM fields in which any given
`p` splits, such as the imaginary quadratic fields. grh-compact's `StablyUnram` excludes those fields.

Route (a), the genus itself on a unitary group over `ℚ(√-3)`, fails before that. `ℚ(√-3)` has no 5040th roots of unity.
Also, `D16⁺` carries no `ℤ[ω]`-structure (`signedPerm_sq_add_add_one_ne_zero`), so the rank-16 genus is not a genus of
Hermitian `ℤ[ω]`-lattices (`E8 ⊕ E8` is one; `D16⁺` is not).

The answer to "the genus produces its own Galois side" (route a) or "the genus plus a transfer of `Δ`" (route b) is
neither, through grh-compact. With `ρ_Δ` cited (`DeligneDelta`), the rank-16 holonomy stays "the genus plus a cited
representation", as `glued_genus/NOTES.md` has it.

## Step 1: the cone of `sphericalCompat_std`

- Source: lsernau/grh-lean @ `72fead102f663d5c7a407964a13dc0cf9d977207`, folder `grh-compact/` (Lean v4.35.0, Mathlib
  `56a00585`), Apache-2.0, "Copyright 2026 Anthropic, PBC", "a rewriting of Levent Alpöge's Lean proof" (its `NOTICE`).
  `LICENSE`, `NOTICE` and `ATTRIBUTION.md` are copied into `grh_port/`.
- The cone of the module `Lib.GaloisRep.Main.SphericalAllRanks` (where `sphericalCompat_std` is, line 16), computed from
  import lines: **503 modules, 4.44 MB, 69,377 lines**, of grh-compact's 794 files. The only outside import is `Mathlib`.
- 80 of the 503 are `glued_genus/grh_port` (the Chebotarev cone, already ported). They are reused from their oleans in
  `.lake/grh_port_scratch/`, symlinked into `.lake/rho_delta_scratch/` (Lean finds the package `Lib` under one search-path
  entry only). The other **423** files are copied unchanged into `grh_port/src/` (4.5 MB). `grh_port/MANIFEST.sha256`
  lists them as copied, before the repairs.
- Escape hatches, scanned in all 503 files: no `sorry`, `axiom`, `native_decide`, `implemented_by`, `extern`, `unsafe`,
  `opaque`, `#eval`, `run_cmd`, `run_elab`, `run_meta`, `initialize`, `elab`, `macro`, `syntax`, `skipKernelTC`,
  `partial def` or `import Lean`. The only hits are core's theorem `axiomOfChoice` (`Adelic/Hecke/HeckeBasic.lean`,
  `Shimura/ThetaModuli/UniversalFamily.lean`) and the words "axioms" and "axiomatised" in two comments. As with the
  glued-genus port, the files were scanned, not read end to end.
- Build (`grh_port/build.py`, restartable, into `.lake/rho_delta_scratch/`). The first pass ran at 6 jobs:
  **113/423 built, 10 failed, 288 blocked**. Then the machine ran out of memory, with other sessions' builds running at
  the same time (Tom: "OOM you just restarted"). The pass was not resumed (see "Stopped here"). `build.py` now defaults
  to 2 jobs.
- The 10 first-pass failures (drift from Mathlib `56a00585` to our `0df444a`):

  | module | cause | repaired |
  |---|---|---|
  | `Adelic/Adeles/LocalComponents`, `DiscreteSeries/Bruhat/FloorGroups`, `General/Algebra/FittingDuality`, `General/LinearAlgebra/SmoothMatrices` | `IsConcreteLE.le_iff` / `not_le_iff_exists`, a later Mathlib class; `SetLike.le_def` / `SetLike.not_le_iff_exists` at our pin | yes, in all 17 files that use it |
  | `Adelic/Hecke/ClassMean` | `DoubleCoset.mk_out_eq_mul` is `∃ h k, h ∈ H ∧ k ∈ K ∧ _` at our pin | yes |
  | `General/Algebra/ZerosCostDegree` | `MvPowerSeries.pderiv i` is a bundled `Derivation` at our pin; `F.pderiv i` becomes `pderiv i F` | yes |
  | `Shimura/ThetaNormality/NormalGeneration` | `Valuation.map` and `isEquiv_map_self_of_strictMono` take `(f : Γ₀ →*₀ Γ'₀) (hf : Monotone f)` at our pin, not an order hom; membership of `Valuation.leSubmodule` is not unfolded by its `simpa` | no |
  | `PadicHodge/WachKisin/HodgeFrame` | `PowerSeries.order_zero_of_isUnit` is `order_zero_of_unit` at our pin | no |
  | `General/LinearAlgebra/BlockDiagonalDet` | continuous functional calculus and spectrum lemmas (`norm_mem_spectrum_of_nonneg`, `CFC.inv_nonneg_of_nonneg`) | no |
  | `Cohomology/Etale/BijectiveComparisons` | an anonymous constructor `⟨y⟩` that our `Functor.Elements` (a `Σ`-type) reads as `Sigma.mk` with one field | no |

- **`-- PORT:` lines: 20 in 19 files** (17 for `IsConcreteLE`, 1 each for the other three causes). No statement or data
  changed: `ZerosCostDegree`'s lemma `jet_mul_X` is respelled `pderiv i F` for the same function. They were made after the
  first pass and **no build has tested them yet**.
- `#print axioms sphericalCompat_std`: **not run**. The cone is not built.

## What is proved (`AdmissibleFields.lean`, 13 theorems, all `[propext, Classical.choice, Quot.sound]`)

Compiled by `build.sh` against the glued genus's modules (`IndexTwo`, `Cyclotomic16` and their imports in
`.lake/glued_genus_scratch/`). It does not import the port. `AdmissibleFields.out` holds the axiom lines.

| theorem | statement |
|---|---|
| `signedPerm_apply`, `signedPerm_sq_apply` | entries of the signed permutation matrix `J` (column `j` is `s j • e_{π j}`) and of `J²` |
| `signedPerm_sq_add_add_one_ne_zero` | for `n > 0` and signs `±1`, `J² + J + 1 ≠ 0`; with `Aut D16⁺` acting by signed permutations (cited: it preserves the roots `±eᵢ ± eⱼ`, and the record's `|Aut D16⁺| = 2¹⁵·16!`), `D16⁺` has no `ℤ[ω]`-structure |
| `frob_fixes_primitiveRoot_iff` | a Frobenius element at `p ∤ N` fixes a primitive `N`-th root of unity iff `p ≡ 1 (mod N)` (from `E8Holonomy.frob_rootOfUnity`) |
| `frob_of_fixes_root5040` | a Frobenius element at `p` fixing a primitive 5040th root of unity has `p ∈ {2,3,5,7}` or `p ≡ 1 (mod 5040)` |
| `signChar`, `signChar_of_mem`, `signChar_of_not_mem`, `continuous_signChar` | the sign of `Gal(ℚ̄/ℚ)/Gal(ℚ̄/ℚ(√-D))` as a continuous character into `ℚ̄_ℓˣ` (from `IndexTwo.index_galE`, `isOpen_galE`) |
| `scalarGL_comm`, `twist_apply` | `ρ ⊗ χ` as a homomorphism into `GL_n(ℚ̄_ℓ)`, with matrix `χ(σ) • ρ(σ)` |
| `sqrtNeg_three_eq` | `√-3 = ±(2η + 1)` for `η² + η + 1 = 0` |
| `twist_eq_on_fixer` | `ρ ⊗ χ₋₃ = ρ` at every `σ` fixing a primitive `N`-th root of unity, `3 ∣ N`, `N > 0` |
| `trace_twist_frob` | `tr (ρ ⊗ χ₋₃)(σ) = -tr ρ(σ)` at every Frobenius element at `p ≡ 2 (mod 3)` |
| `deligneDelta_twist` | from `DeligneDelta ℓ`: a second continuous `ρ'`, equal to `ρ` on every `Gal(ℚ̄/ℚ(ζ_N))` with `3 ∣ N`, with traces `-τ(p)` at every Frobenius element over `p ≡ 2 (mod 3)`, `p ∉ S` |

No door here concludes `DeligneDelta` or `GlobalHolonomy`. The file is a limit result about which inputs can reach
them: `dag/backlog.tsv` says `no route`.

## Stopped here, and the options

The brief expected `DeligneDelta` modulo one transfer node. Through grh-compact it is modulo a transfer node, a solvable
descent of degree at least 1152 (index-3 steps included, which `IndexTwo`/`SignChoice` do not cover), and an input at the
primes `p ≢ 1 (mod 5040)` that no admissible `E` sees. That last input is `DeligneDelta` at those primes. Finishing the
port would give `sphericalCompat_std` on our pin, but would not change this. So the session stopped rather than spend
the hours of builds the port still needs. Options:
1. **Finish the port anyway** (at 2 jobs, alone): `sphericalCompat_std` on our pin, for other uses. It still gives `ρ_Δ`
   only up to a twist mod 5040.
2. **A source without `StablyUnram`:** attached representations over every CM field, or every imaginary quadratic field.
   Alpöge's `Row0b` (its cone is 66,168 modules, `plans_2026-11-21/alpo_topshape/NOTES.md`; not in this checkout) is the
   one named in the record. With it, `UnitaryTransfer`'s `QuadraticDescent` and the glued genus's index-2 pieces apply.
3. **`ρ_Δ` by weight reduction:** OpenAI's `Weighted.assemblyStep` (weight `k` from `[DelTwo]` and four theories,
   `glued_genus/NOTES.md`) over the FLT tree's weight-2 side.
4. **Name the twist as the node:** `DeligneDelta` = (grh-compact + transfer + solvable descent) + "the traces at
   `p ≢ 1 (mod 5040)`". This is honest, but the last node is `DeligneDelta` restricted to those primes, so it reduces little.

## Files

| file | role |
|---|---|
| `AdmissibleFields.lean`, `.out` | the 13 theorems above |
| `build.sh` | compiles `AdmissibleFields.lean`; says how to run the port |
| `grh_port/src/` | the 423 copied modules (20 `-- PORT:` lines) |
| `grh_port/MANIFEST.sha256`, `LICENSE`, `NOTICE`, `ATTRIBUTION.md` | provenance |
| `grh_port/build.py`, `build_status.txt`, `build_times.tsv`, `build_failures.log` | the port's build and its first pass |
