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

In the tree at `Vendor/Whole/Dec13/RhoDelta/AdmissibleFields.lean` (module `Vendor.Whole.Dec13.RhoDelta.AdmissibleFields`),
built by `lake build` on unit 64's modules (`Vendor.Dec12.IndexTwo`, `Vendor.Dec13.Cyclotomic16` and the statements
`index_galE`, `isOpen_galE`, `sqrtNeg_sq`, `frob_rootOfUnity` in `Theorems/`). It does not import the port. The
`#print axioms` lines at its end print the axiom lines in the build; `AdmissibleFields.out` holds those of the earlier
intake compile.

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
| `AdmissibleFields.out` | the 13 theorems' axiom lines from the intake compile; the Lean is in the tree, `Vendor/Whole/Dec13/RhoDelta/AdmissibleFields.lean` |
| (in the tree) `Vendor/Whole/Dec13/RhoDelta/Fabric.lean` | the fabric, 20 theorems (section "`Fabric.lean`, in the tree") |
| `Axioms.lean`, `axioms.out` | the axioms of `AdmissibleFields` and `Fabric` (33 theorems) |
| `AxiomsPort.lean`, `axioms_port.out` | the axioms of grh-compact's four attaching theorems, from the tree's GrhCompact build |
| (in the tree) `Ports/GrhCompact/` | the cone of `sphericalCompat_std`: 504 modules, 118 `-- PORT:` lines, with `LICENSE`, `NOTICE`, `ATTRIBUTION.md` |
| `grh_port/MANIFEST.sha256` | the copied files' hashes, before the repairs |
| `grh_port/build_status.txt`, `build_times.tsv`, `build_failures.log` | the first pass (its `build.py` is retired); the tree's runs are in `../../plans_2026-12-12/openai_erh/port/sph_status.txt`, `sph_failures.log` |

## Handoff (2026-12-13)

Tom, relayed by the Lattice Collab session: "move the rho-delta list to another session". This section is the state at
the handoff. It replaces the "Step 1", "Stopped here" and "Files" sections above where they differ: `grh_port/src/` is
empty now. Its files are in the tree.

### The cone of `sphericalCompat_std`, in the tree

- **Where.** `Ports/GrhCompact/Lib/**`: 504 files (e97c24673). These are the 80 of the glued genus's Chebotarev cone, the
  423 copied here, and `Lib/PortShim.lean`. `lakefile.lean` has the `lean_lib GrhCompact` (srcDir `Ports/GrhCompact`,
  modules `Lib.*`, grh-compact's options). It is built only when a target names it. Oleans go to `.lake/build/lib/lean/Lib/`.
  The 80 glued-genus rows of `scripts/intake_modules.tsv` point at `Ports/GrhCompact`.
- **Port rules.** Tom: "never clip"; "every time not at our pin has been false".
  - Their text stays verbatim.
  - A name missing at our pin is searched by its statement with the Lean MCP (`lean_run_code` with `exact?`/`simp?`,
    `lean_local_search`; run `lean_file_outline` on a tree file first so the project is set). Their Mathlib 56a00585 is
    read with `gh api "repos/leanprover-community/mathlib4/contents/<path>?ref=56a00585"`. Every miss so far has been a
    rename or a reversal.
  - A missing name is stated in `Lib/PortShim.lean` as theirs. A lemma their files only switch off (`simp [-X]`) goes into
    the shim without `@[simp]`, so our simp set is unchanged.
  - A signature change gets the smallest fix at the call site, tagged `-- PORT: <reason>`.
  - Now: **107 `-- PORT:` lines in 66 files**, the shim included.
- **Builds.**
  - Second full run: **474/504 built, 5 failed, 25 blocked.**
  - The five failures (`Lefschetz`, `MovingKernel`, `BallModel`, `LogTheta`, `SiegelSets`) are repaired and committed
    (e63f436d4). Each one compiles alone against the tree. The repairs:
    - `Pi.lift_comp_π` → `Pi.lift_π`, here and in `UniversalPoints`.
    - `MovingKernel` restored to their text, through the shim's `Functor.Elements.mk`.
    - `BallModel`: `if_pos` in place of their core `ite_eq_left`.
    - The shim states `MvPowerSeries.inv_pow` and `Finset.prod_lt_prod_of_nonempty₀` (ours: `Finset.prod_lt_prod_of_nonempty`).
  - **Third run, at the handoff:** 370/504 built, 0 failed, 0 blocked. It continues past the 25 that those five blocked.
    It is a background process of the rho-delta session, `lake_cone.py … sph`. Its progress is in
    `../../plans_2026-12-12/openai_erh/port/sph_status.txt`, and each failing batch's lake output is appended to
    `sph_failures.log` there.
- **Command** (repository root; restartable, because a module whose `.olean` is newer than its source and its deps counts
  as built):
  `/usr/bin/python3 -I intake/raw/plans_2026-12-12/openai_erh/port/lake_cone.py Ports/GrhCompact sph 4 Lib.GaloisRep.Main.SphericalAllRanks`
  - It walks the cone in import order. Each `lake build` call names at most 4 modules whose dependencies are already
    built, which is CLAUDE.md's bound of 4 unbuilt modules.
  - **Memory.** The machine ran out of memory once, from a 6-job build running beside another session's 15-job build.
    Keep to the batch of 4. Check `memory_pressure` before starting, and do not start beside another session's big build.
- **To compile one module alone after a repair** (repository root):
  `lake env lean --tstack=400000 -DautoImplicit=false -DrelaxedAutoImplicit=false -DmaxSynthPendingDepth=3 -Dpp.unicode.fun=true -DmaxHeartbeats=4000000 --root=Ports/GrhCompact Ports/GrhCompact/Lib/<path>.lean`
  - It prints nothing when the module compiles.
  - If the module imports `Lib.PortShim`, run `lake build Lib.PortShim` after any shim change.
- **Next steps.**
  1. When the run reports `504/504`, write `Axioms.lean` here: `import Lib.GaloisRep.Main.SphericalAllRanks` and
     `#print axioms sphericalCompat_std`, with the namespace as in their file, line 16. Run it with `lake env lean`, write
     the output to `axioms.out`, and commit.
  2. Correct this folder's row in `dag/STATE.md` (line 376: it still says 113/423 and 20 untested PORT lines) and the two
     rows in `dag/backlog.tsv` (949, 950).
  3. Retire `build.sh` and `grh_port/build.py`: both build in `.lake/*_scratch`, which CLAUDE.md now forbids.
- **Not changed:** the mathematical result above. The representations of `sphericalCompat_std` need `ζ₅₀₄₀ ∈ E`.
  Finishing the port does not close `DeligneDelta`.

### What moves to `Vendor/Whole/Dec13/RhoDelta/`

`AdmissibleFields.lean`, by `git mv`. Only its two import lines change:
- `import IndexTwo` becomes `import Vendor.Dec12.IndexTwo`, plus the Theorems modules for the names it uses that unit 64
  renamed `_vendored` in Vendor: `Theorems.Thm_RH_GluedGenus_index_galE`, `…_isOpen_galE`, `…_sqrtNeg_sq` and
  `…_frob_rootOfUnity`.
- `import Cyclotomic16` becomes `import Vendor.Dec13.Cyclotomic16`.
- `galE` and `sqrtNeg` are in `Definitions.Def_U64_UnitaryTransfer`, and `DeligneDelta` and `tau` in
  `Definitions.Def_U64_Rank16Defs`. The Vendor modules import these.
- The names are listed in the glued-genus session's `unit64_module_map.md` (side-session notes).

**Moved** after unit 64's commit (0f170d508), with the import lines above and nothing else changed, by `mv` (the file was
committed only in intake). Built with `lake build Vendor.Whole.Dec13.RhoDelta.AdmissibleFields` (one unbuilt module in its
closure). It has a row in `scripts/intake_modules.tsv`, and `dag/backlog.tsv` row 949 points at it.

`RH.RhoDelta` already has its area in `scripts/viewer.py`. The `#print axioms` lines at the end of the file are part of it
(`Vendor/Dec12/E8Holonomy.lean` has them too).

### `Fabric.lean`, in the tree

`Vendor/Whole/Dec13/RhoDelta/Fabric.lean` (module `Vendor.Whole.Dec13.RhoDelta.Fabric`, `namespace RH.RhoDelta`), 20
theorems, all `[propext, Classical.choice, Quot.sound]` (its `#print axioms` lines, in the build of
`lake build Vendor.Whole.Dec13.RhoDelta.Fabric`). Tom's picture: each prime is a tiny black hole, and the Galois
representation is the fabric weaving them. It reuses the record's Kerr dictionary and defines none of it
(`RH.KerrComplexTime.rp`, `rm`, `D`, `kp`; `RH.Bootstrap.Kerr.rung_horizons`; `RH.TouchStep.touch`;
`RH.ErgoTemp.ergo_outside_iff_ramanujan`, `surface_gravity_extremal`; `RH.HeckeTouch.photon_eigen`, `photon_at_touch`,
`cusp_sq_le`; `RH.KerrOfRH.kerrPicture`).

**The black hole at `p`.** A gluing eigenvalue `λ` at a prime with ward number `q` is the Kerr hole of mass `λ/4` and spin
`√q/2`.
- `horizons_sum`, `hole_disc_sq`, `hole_frobenius`: its doubled horizons sum to `λ`; when `λ² ≥ 4q` they are the roots of
  `X² − λX + q`, the Frobenius pair.
- `horizons_meet_iff`: its horizons meet (`r₊ = r₋`) exactly when `λ² ≤ 4q`. This is "its touch is Ramanujan".
- `hole_frobenius_meet`: there the Frobenius pair is `α, ᾱ` with `Re α = 2r₊` and `|α| = √q`, twice the spin.
- `hole_cold_of_meet`: there `κ₊ = 0`.
- `horizons_meet_iff_ergo`: the same condition as the record's reading of `λ` on the prime's hole (mass `(q + 1)/4`):
  its ergosurface at polar cosine `λ/(2√q)` lies at or outside the outer horizon.
- `photon_hole`: the photon `λ = q + 1` is the prime's hole, horizons `q/2` and `½`, doubled `q` and `1`, apart.
- `genus_hole`: on any glued genus with ward `q > 1` and reciprocity at `p`, the photon has eigenvalue `4M`, its doubled
  horizons are `1, q`, `q + 1 = 2√q cosh(touch(q + 1))`; and under the half-step family's Ramanujan bound every photon-free
  eigenvalue's horizons meet.
- `rank16_holes`: the rank-16 genus's 1800 at 2 on `q = 32894` has horizons apart (the genus's own yardstick); `τ(2)` and
  `τ(3)` on `q = p¹¹` have them met.

**The Kerr picture on the holes** (Tom: "wire the kerr picture into the fabric"). `RH.KerrOfRH.kerrPicture` is now
unconditional (`#print axioms`: `[propext, Classical.choice, Quot.sound]`, from the root through OpenAI's ERH port).
- `zero_holes_met`: for every nontrivial zero `s` of `ζ` and every base `p > 1`, `λ = p^s + p^{1−s}` is real, its hole
  (spin `√p/2`) has horizons met, `X² − λX + p = (X − p^s)(X − p^{1−s})`, and `‖p^s‖ = ‖p^{1−s}‖ = √p`. The zeros are
  holes at the touch with their Frobenius pair on the spin circle.
- `photon_lam`: `p⁰ + p¹ = p + 1`: the photon is the same family at `s = 0`, horizons apart.

**The fabric.**
- `WovenAt ρ a p`: every Frobenius element at `p` has trace `a p`. `Fabric G`: every eigen-system woven by one continuous
  `ℓ`-adic representation at every prime outside a finite set.
- `fabric_iff_globalHolonomy`: `Fabric G ↔ GlobalHolonomy G` by `Iff.rfl`. `Fabric` is `GlobalHolonomy` with
  `HasGaloisRep` unfolded; the iff is definitional.
- `fabric_rank8`: rank 8 is woven (`globalHolonomy_rank8`). `photon16_woven`: the rank-16 photon is woven with no
  hypothesis (`hasGaloisRep_N16` on `cyclotomicAt`).

**Rank 16: over `ℚ(ζ₅₀₄₀)`, the tear, the mend.**
- `WovenAt5040 ρ S`: woven to `τ(p)` at every prime `p ≡ 1 (mod 5040)` outside `S`. `wovenAt5040_iff`: the same as
  every Frobenius element fixing a primitive 5040th root of unity, over a prime outside `S ∪ {2, 3, 5, 7}`, having trace
  `τ(p)`. 2, 3, 5, 7 enter because they divide 5040, not because a Frobenius element sees them; a representation sees them through inertia, and the twist mod 5040 is read off there (`RH.ShellDoor`, `../../plans_2026-12-14/shell_door/NOTES.md`). That such a `ρ` exists
  (grh-compact plus a `Δ → U(2)` transfer) is not proved.
- `tear`: if `ρ` is continuous and `WovenAt5040 ρ S`, then `ρ ⊗ χ₋₃` is continuous and `WovenAt5040` too, and has trace
  `−tr ρ(σ)` at every Frobenius element over `p ≡ 2 (mod 3)`.
- `Mend ρ S`: woven to `τ(p)` at every prime `p ≢ 1 (mod 5040)` outside `S`. `deligneDelta_iff_mend`:
  `DeligneDelta ℓ ↔ ∃ ρ S, continuous ∧ WovenAt5040 ρ S ∧ Mend ρ S`.
- `fabric_rank16`: `WardBalanced16`, `CountCL`, a continuous `ρ` with `WovenAt5040` and `Mend` give
  `Fabric (rank16 nbrOdd)` (through `globalHolonomy_rank16_of_count`).
- **The node is `Mend`, and it is `DeligneDelta` at the primes `p ≢ 1 (mod 5040)`** (option 4 above): naming it reduces
  little. The other inputs of `fabric_rank16` are the genus's count (`CountCL`, cited) and a `ρ` woven over `ℚ(ζ₅₀₄₀)`.

`grh_port/portfix.py` (from a session scratchpad, 2026-12-17): the text-replace tool that tags each repaired line
`-- PORT: <reason>`, used about 60 times on the `sphericalCompat_std` cone.
