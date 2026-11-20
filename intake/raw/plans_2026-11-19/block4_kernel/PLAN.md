# block4_kernel — closing `widen_core` at n = 3 in the kernel (plan and status)

Tom, 2026-11-19: "Yes, close n = 3" (the next-step box), then "okay whole machine is yours full power all avalible memory and cores
go". The live path's one open statement is `RH.Stitch.TransferStep.widen_core_ge_three` (every `n ≥ 3`). At `n = 3` the intake
`plans_2026-11-18/band_level_four/BandFour.lean` (`RH.LevelFour.Band`, 32 theorems, standard axioms) reduces it to one block,
`Block4`: `10⁻⁴⁰ ‖p‖² ≤ quadForm 4 130 (halfWidth 4) p` on `polySpace (halfWidth 4) 150` (`widen_core_three_of_block`). The receipt
`2026-11-18_band_level_four_t130` certifies `Block4` in arb (`λ_cert = 3.29·10⁻¹³`), not in the kernel. This folder ports the
level-3 kernel certificate (`plans_2026-11-08/level_three/kernel_block/`, `pfLevel_three_kernel`, 70 × 70, `x = 7/2`, `T = 70`) to
`x = 4`, `T = 130`, `J = 150`, half-width `a = log 2`, teeth `n = 2, 3, 4`.

## Phases
- **A. Minorant** `ℓ ≤ m − μ` on `(0, 130]` (`gen_minorant4.py`, a parameterized copy of the level-3 `gen_minorant.py`, report only):
  **done, feasible.** With `P = 384`, `D = 300`, `N1 = 200`, `K = 24`, `N = 8000`, `MC = 30`, `LBITS = 96`, 11 pieces: sampled defect on
  6022 points in `[2.4·10⁻¹⁸, 1.7·10⁻¹⁵]` (target `≲ 10⁻¹⁴` against `λ_cert = 3.3·10⁻¹³`); `N = 2000` gives a uniform `1.56·10⁻¹³` (the
  tail cut at `u = 65²`); the defect check needs 260 digits (global coefficients to `2^639`). Output `gen_minorant4.out`.
- **B. Block certificate in Python:** `entries.py` / `certificate.py` at `J = 150`, `T = 130`, `a = log 2`, `μ = k(130) − 2S`
  (`S = 1.4710`, `μ = 0.08768`): exact minorant moments `∫₀^130 τ^{2s} ℓ`, the entries' enclosures, the rounded `L̃ D̃ L̃ᵀ` and the
  diagonal-dominance slack; feasible if the certified `λ_min` stays above `10⁻⁴⁰` with the entry radius well below `3·10⁻¹³/150`.
- **C. Lean modules** at the new constants (`KernelBlock/`: `HalfWidth` for `log 2`, `FarFloor` at `T = 130` with three teeth,
  `Minorant`/`MinorantData` from A, `Moments`, `XExpand` at the higher Taylor order, `Cert`/`CertData`/`CertTest`/`CertReal` at 150);
  kernel checks timed module by module (level 3: `CertTest` 244 s, `CertData` 81 s at 70).
- **D. Glue:** `Block4` from the certificate; `widen_core_three_of_block` then gives `widen_core` at `n = 3` with no hypothesis.

## Not done by this folder
`widen_core_ge_three` at `n ≥ 4`: the block grows like `e^{4√x}` (`band_level_four/NOTES.md`); one certificate per level, never the
step.
