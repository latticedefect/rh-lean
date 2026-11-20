# block4_kernel — the level-4 block `Block4` in the kernel, and `widen_core` at `n = 3` (status first)

**Status.** Done in intake. `KernelBlock4/Block4Kernel.lean`: `block4_kernel : RH.LevelFour.Band.Block4` and
`widen_core_three` (`weilForm 3 ≥ 0` on pole-free windows of level 4, the case `n = 3` of
`RH.Stitch.TransferStep.widen_core_ge_three`), no hypothesis, axioms `[propext, Classical.choice, Quot.sound]`. Sealed whole with `BandFour` (`Vendor.Whole.Nov19.KernelBlock4.*`, 93 modules,
976 theorems, 14.5 min with `LEAN_NUM_THREADS=4`, which caps lake's workers).
Build: `build.sh` (one module after another) and `build_par.sh` (independent modules in parallel processes, 4 wide), into
`.lake/block4_scratch`, on top of the built `Vendor.Nov08.Lvl3*`; the 62 kernel-check modules take 10 min 4 wide (2214 s CPU; the
longest `CertMinorant` 116 s, the heaviest row chunk 70 s).

## The chain (modules of `KernelBlock4/`, namespace `RH.LevelFour.KernelBlock`)
- `Block4Kernel.block4_kernel` = `Glue.hK_of_block` applied to
  - `Minorant.ell_le`: `ℓ ≤ collapsedMultiplier 4 τ − farFloor 4 130` on `(0, 130]` for `ℓ = evalList minorantGlob minorantPieces`
    (`MinorantData`, written by `write_minorant4_lean.py` from `gen_minorant4.py`'s `minorant4.json`);
  - `Moments.integrableOn_evalList` (with `CertMinorant.good`);
  - `FarFloor.farFloor_onethirty_ge`: `0.08768139331384 ≤ farFloor 4 130`;
  - `CertReal.block_psd_minorant`: `0 ≤ dᵀBd` for every `d : Fin 150 → ℝ`, `B = blockB ℓ (halfWidth 4) μ_lo 10⁻⁴⁰`, from
    `Cert.block_psd_of_data`, the tables `CertData` (+ `CertRows0` … `CertRows14`, written by `certificate4.py --lean`), the kernel
    checks `CertTestG`, `CertTest{A,Y,E,D}0` … `14` (assembled in `CertTest`) and `CertMinorant` (`momentsQ … 639 = mu`,
    `supQ … = sup`, `GoodPieces`).
- `Block4Kernel.widen_core_three` = `RH.LevelFour.Band.widen_core_three_of_block block4_kernel`
  (`plans_2026-11-18/band_level_four/BandFour.lean`).
- Ingredients ported from the level-3 modules (`Vendor.Nov08.Lvl3*`): `Defs` (`nJ = 150`), `Glue`, `HalfWidth`
  (`a = halfWidth 4 = log 2` on the `2⁻⁴²⁰` grid), `Expand`, `XExpand` (cutoff 130), `Poly` (pieces in `τ/130`), `Moments`
  (cutoff 130), `Cert` (`J = 150`, `T = 130`, Taylor order `N = 320`, `639` moments, `P = 2³⁸⁴`). `Series`, `MatrixBlock`, `Ball`
  are the level-3 modules as built.

## Numbers
- Minorant (`gen_minorant4.out`): `P = 384`, `D = 300`, `N1 = 200`, `K = 24`, `N = 8000`, `MC = 30`, 11 pieces; sampled defect
  `(m − μ) − ℓ` in `[2.4·10⁻¹⁸, 1.7·10⁻¹⁵]`. `Minorant` compiles in 45 s (11 `headCheck`s and the 302-coefficient `globCheck` by
  `decide +kernel`).
- Certificate (`certificate4_N320_PW384.json`, 13 s in Sage): `λ_min(Ã − ρ) = 3.25·10⁻¹³` (float64 estimate), entry radius
  `R = 2.8·10⁻¹⁸`, `ρ = 150R = 4.2·10⁻¹⁶`, `min D̃ = 2.1·10⁻³`, diagonal-dominance slack `1.6·10⁻¹³`; τ-part radius `xR = 1.5·10⁻³⁹`
  (`KA²·rh`, `KA = 1.5·10³⁷`), Taylor remainder `ε = 1.9·10⁻¹⁵⁹`, `sup = 6.4·10⁷⁷` (the crude `supQ`, harmless here).
  The entry radius is set by `1/π` to 20 digits (`Real.pi_gt_d20`, `pi_lt_d20`).
- Data: `CertRows*` 14 MB of Lean, `CertData` 3.4 MB; the row modules compile in 2 min, 8 at a time (each ~50 s).

## Measured on the way
- Memory of the kernel checks: ten rows in one `decide +kernel` declaration peak at 21.8 GB resident (chunk A14 alone, 75 s);
  ten such processes at once ran the 48 GB machine out of memory (swap 45 GB) on 2026-11-20. One declaration per row: 9.0 GB
  (mostly the shared, mapped Mathlib), 70 s for the same chunk. `build_one.sh` waits to start while less than 30% of memory is
  free; the checks run 4 wide.
- The default heartbeat limit stops the elaboration of the `Y` lists (320 integers of ~900 bits); the generated modules set
  `maxHeartbeats 0` (level 3's `CertTest` did the same).
- `gen_minorant4.py`'s defect check needs 260 digits (global coefficients to `2⁶³⁹`); `N = 2000` gave a uniform `1.56·10⁻¹³`.
- `entries4.py` (mpmath, row-parallel) lost precision in its workers; superseded by `block4_arb.py` (Sage arb) and then by the
  exact tables of `certificate4.py`.
