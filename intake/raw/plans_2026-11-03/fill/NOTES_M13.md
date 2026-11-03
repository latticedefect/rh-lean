# NOTES_M13: de Bruijn's strip theorem and the zero-free glue (2026-11-03)

Intake only; `lake build` not run. `FillM13.lean` (same folder) checked with lean-lsp: 0 errors, 0 warnings; every declaration
depends on `[propext, Classical.choice, Quot.sound]` only (`chain_ends_at_rh` via `lean_verify`). No sorry/axiom.
Imports: sealed Pólya (`H_zero`, `xiLine_eq_xi`, `rh_of_realRooted_near_zero`), `xi_zero_iff`, and the sealed P2M node
`RH.P2M.DeBruijnNewman.debruijn_newman_constant_nonneg` (`Λ ≥ 0`).

## Normalisation (derived, checked)
Thesis `H t z = ∫_{u>0} e^{t u²} Φ(u) cos(zu) du`, `Φ(u) = Φ_CNV(u/2)`, `H 0 = Ξ/4`, `Ξ(z) = ξ(½ + iz)`; a zero `z` of `H 0` is
`ρ = ½ + iz`, so `|Im z| = |Re ρ − ½|`. `∂_t H = −∂_z² H`. For a real polynomial the zero ODE is `dz_k/dt = 2 Σ_{j≠k} 1/(z_k − z_j)`; the
conjugate partner of the top zero `x+iy` alone gives `d(y²)/dt ≤ −2`, so the strip `|Im z| ≤ δ` contracts as `δ² − 2t` and the
real-rooted time is `δ²/2`. The sealed `Φ` is the P2M/Rodgers–Tao `Φ_CNV` dilated: **`H t z = 2 · H_CNV(4t, 2z)`**
(`H_eq_two_mul_cnv`, proved), so `Λ_thesis = Λ_CNV/4` (`lambdaT_eq`, proved) and the classical `t_cl ≥ b²/2` becomes `t ≥ δ²/2`
with `b = 2δ`. **`DeBruijnLadder`'s `(θ−½)²/2` (9/128, 1/18, 1/32, 0) is the thesis normalisation**; in the P2M/classical
normalisation the same bounds are `2(θ−½)²` (7/8: 9/32; θ = 1: 1/2, de Bruijn's classical `Λ ≤ 1/2`). Both `Connect.lean`'s
`DeBruijnTransfer δ` constant and the ladder agree with this derivation.

## What is proved (all in `FillM13.lean`, namespace `RH.Plans.FillM13`)
* Part 0: `phi_two_mul`, `H_eq_two_mul_cnv`, `realRooted_iff_hasOnlyRealZeros (RealRooted t ↔ HasOnlyRealZeros (4t))`,
  `nonneg_of_realRooted` (`Λ ≥ 0` in the thesis normalisation, from the sealed P2M theorem), `LambdaT := sInf {t | RealRooted t}`,
  `lambdaT_eq`, `lambdaT_nonneg`.
* Part 1: `StripAt`, `realRooted_iff_stripAt_zero`; named Props `DeBruijnStrip` and `DeBruijnContraction`;
  `deBruijnStrip_of_contraction`; from `DeBruijnStrip`: Newman monotonicity (`realRooted_mono`, the `δ = 0` case),
  `deBruijnTransfer_of_strip` (the old `DeBruijnTransfer δ`), `realRooted_ray`.
* Part 2 (glue): `H_zero_eq_zero_iff`, `near_line_of_zero_free`, `stripAt_zero_of_zero_free` (unconditional; `ζ ≠ 0` on `Re s > θ` ⇒
  `StripAt 0 (θ − ½)`); `realRooted_of_zero_free` (with `DeBruijnStrip`, `θ ≥ ½`: `RealRooted t` for `t ≥ (θ−½)²/2`);
  `lambdaT_le_of_zero_free : 0 ≤ Λ ≤ (θ−½)²/2`; `lambda_cnv_le_of_zero_free : Λ_CNV ≤ 2(θ−½)²`; `lambdaT_le_eighth`
  (Mathlib's `ζ ≠ 0` for `Re s > 1` plus `DeBruijnStrip`: `Λ_thesis ≤ 1/8`, i.e. `Λ_CNV ≤ 1/2`); `lambdaT_le_of_sevenEighths` (`9/128`).
* Bootstrap: `stripAt_of_zero_free` (`DeBruijnContraction`: `StripAt t √((θ−½)² − 2t)` for all `t ≥ 0`), `stripRadius_zero`
  (radius at `t = 0` is `θ − ½`, no gain), `stripRadius_pos_iff`, `stripRadius_eq_zero`, `stripRadius_add` (iterating the step is the
  same as one step: nothing new), `realRooted_of_zero_free_of_contraction`.
* Part 3: `realRooted_zero_iff_rh`, `rh_of_lambdaT_le_zero` (`Λ ≤ 0` with a real-rooted time ⇒ RH; unconditional, no
  `DeBruijnStrip`), `lambdaT_eq_zero_of_rh`, `chain_ends_at_rh`.

## What is NOT proved: de Bruijn's theorem itself (named Props)
```
DeBruijnStrip       : ∀ t₀ δ, 0 ≤ δ → StripAt t₀ δ → ∀ t, t₀ + δ²/2 ≤ t → RealRooted t
DeBruijnContraction : ∀ t₀ δ, 0 ≤ δ → StripAt t₀ δ → ∀ t ≥ t₀, StripAt t √(δ² − 2(t − t₀))      (⇒ DeBruijnStrip, proved)
```
Both are true theorems (de Bruijn, *The roots of trigonometric integrals*, Duke 1950, Thm 13; Csordas–Norfolk–Varga 1986; the
contraction form is the Polymath15 statement `√(max(y₀² − 2(t−t₀), 0))`, same evolution equation). They are not formalisable
here in a reasonable time: the proof needs

1. **Hadamard factorisation** of the real entire function `F = H t₀` (even, order 1, genus ≤ 1): `F(z) = F(0) Π (1 − z²/a_k²)` in the
   even case with `a_k` the (complex) zeros, in a form that survives truncation. Mathlib at the pin has no Hadamard theorem.
2. **The finite model.** For a real polynomial `P` with zeros in `|Im| ≤ b`, `e^{−s∂²}P` has zeros in `|Im| ≤ √(b² − 2s)`.
   Proof: the zero ODE above, and the sign of `Im 1/(z_k − z_j)` for the top zero (`Im(z_k − z_j) ≥ 0` for every `j`, and the
   conjugate partner contributes `−1/y`). Needs simple zeros and a differentiable-max argument (or a Laguerre–Pólya inequality
   `F'² − F F'' ≥ 0` on the real line plus a Hermite–Biehler step).
3. **Passage to the limit.** The entire `H t₀` is a locally uniform limit of polynomials with the same strip (truncated Hadamard
   product), `e^{−s∂²}` is continuous in the locally-uniform topology on this class (the Gaussian-kernel representation
   `e^{−s∂²}F(z) = (4πs)^{−1/2} ∫ F(z + iy) e^{−y²/4s} dy`), and Hurwitz's theorem transfers zero location.
   The sealed `tendstoLocallyUniformly_H` and `H_differentiable` are the only inputs available; the heat identity
   `H (t+s) = e^{−s∂²} H t` itself is not in the repo.
4. Not in Mathlib at the pin: Laguerre–Pólya class, Hurwitz's theorem for sequences of entire functions with zeros in a strip
   (the repo has a Hurwitz file used for `riemannHypothesis_of_zeroFree_limit`, but only for non-vanishing on open sets), the
   Hadamard product.

The thesis's own `DeBruijnStrip.deBruijnLargeTime_sharp` / `NewmanGeneral` closure carries `scaffold_*` axioms, so it cannot be imported.

## Where the chain ends (honest)
* The zero-free half-plane `Re s > θ` gives, with `DeBruijnStrip`, `Λ_thesis ∈ [0, (θ−½)²/2]`. With Mathlib's `θ = 1`: `Λ ≤ 1/8`.
  With OpenAI's `θ = 7/8` (marked proved, local axiom check incomplete): `Λ ≤ 9/128`. Rodgers–Tao `Λ ≥ 0` is the sealed P2M node.
* The upper bound is `0` iff `θ = ½` (`chain_ends_at_rh`), and `Λ ≤ 0` is RH: `realRooted_zero_iff_rh`, `rh_of_lambdaT_le_zero`.
  RH ⇒ `Λ = 0` (`lambdaT_eq_zero_of_rh`). So the chain is a quantitative bound on Λ, not a route to the leaf.
* The bootstrap runs **forward** in `t` only. The strip contraction at `t = 0` has radius `θ − ½` (`stripRadius_zero`), and
  iterating it is the same as one step (`stripRadius_add`): there is no argument from "real-rooted for `t ≥ 9/128`" back to
  `t → 0`. That is the open item the stitch map names (STITCHES.md M13, step 4) and it is equivalent to RH (it would give `Λ ≤ 0`).
* Newman monotonicity (`realRooted_mono`) is a corollary of `DeBruijnStrip` (`δ = 0`), and is also not proved here.

## For the ledger / stitch map
M13 is split: **filled** = the glue, the normalisation, `Λ ≥ 0` in the thesis normalisation, the end-of-chain facts;
**still a named hypothesis** = `DeBruijnStrip` (or the stronger `DeBruijnContraction`). Nothing here is in `dag/transfer.yaml`.
`Connect.lean`'s `DeBruijnTransfer δ` is `deBruijnTransfer_of_strip` (a consequence of `DeBruijnStrip` at `t₀ = 0`).
