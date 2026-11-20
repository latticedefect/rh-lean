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
- **B. Block in Sage, from the minorant's exact data** (`block4_arb.py`; Tom: "use sage please instead of handrolling"):
  **done, feasible.** Moments `∫₀^130 τ^{2s}ℓ` (`s < 639`) exact in `QQ` from `minorant4.json` (written by `gen_minorant4.py`); the
  block `B̂ = D^{−1/2}(2a mmᵀ + (μ − 10⁻⁴⁰)G′ + (a/π)X)D^{−1/2}`, `X = (KA)H(KA)ᵀ`, in arb balls (`ComplexBallField(1400)`
  matrices), the Legendre series truncated at `NSER = 320` with its tail (`≤ 2.4·10⁻²⁴³`) added as a radius,
  `μ = k(130) − 2S = 0.0876813933138…` from arb's digamma. At `J = 150` (51 s): **all 150 LDL pivots positive in balls** (smallest
  0.00211), entry radius `9·10⁻⁷⁷`, `λ_min(B̂) ∈ [3.13·10⁻¹³, 3.41·10⁻¹³]` by inertia on the midpoint (receipt arb `λ_cert = 3.29·10⁻¹³`).
  Output `block4_arb_J150.json`, `block4_arb.out`. (`entries4.py`, the mpmath copy of `entries.py`, is superseded: its
  row-parallel product lost precision in the workers, `X₀₀` 7.8·10⁵⁶ against −26.4549 serial and by quadrature.)
- **C. Lean modules** (`KernelBlock4/`, namespace `RH.LevelFour.KernelBlock`, built by `build.sh` into `.lake/block4_scratch` on
  top of the built `Vendor.Nov08.Lvl3*`; the generic `MatrixBlock`, `Series`, `Ball`, `Poly` imported as built). Ported and compiled
  (no errors, no warnings): `Defs` (`nJ = 150`, `blockX` on `[0, 130]`), `Glue` (`hK_of_block` at `x = 4`, `T = 130`, `J = 150`),
  `FarFloor` (`farFloor_onethirty_ge : 0.08768139331384 ≤ farFloor 4 130`, the head `n < 8000` of `Σ termK n 130` by
  `decide +kernel`, the tail at `u = 65²`, slack `7.6·10⁻¹⁵` against `μ`, `farfloor4_constants.py`), `HalfWidth`
  (`a = halfWidth 4 = log 2 ∈ [aLo, aHi]` on the `2⁻⁴²⁰` grid, `halfwidth4_constants.py`), `Expand`, `XExpand` (cutoff 130),
  `Poly` (pieces in `τ/130`), `MinorantData` (written by `write_minorant4_lean.py` from `minorant4.json`: 302 global coefficients,
  11 pieces of 30, the teeth's constants on `2⁻⁹⁶`), `Minorant` (**`ell_le : ∀ τ ∈ (0, 130], ell τ ≤ collapsedMultiplier 4 τ −
  farFloor 4 130`**, standard axioms; the 11 `headCheck`s and the 302-coefficient `globCheck` by `decide +kernel`, the whole module
  45 s). `Moments`, `Cert`, the tables (`certificate4.py`: `CertData`, `CertRows0` … `14`), the kernel checks (`CertTestG`, `CertTest{A,Y,E,D}0` … `14`, one declaration per row, `CertMinorant`), `CertTest`, `CertReal`: **done** (`NOTES.md`).
- **D. Glue:** **done.** `Block4Kernel.block4_kernel : Block4` and `widen_core_three` (`widen_core_three_of_block block4_kernel`),
  standard axioms. Sealed whole with `BandFour` (`Vendor.Whole.Nov19.KernelBlock4.*`).

## Not done by this folder
`widen_core_ge_three` at `n ≥ 4`: the block grows like `e^{4√x}` (`band_level_four/NOTES.md`); one certificate per level, never the
step.
