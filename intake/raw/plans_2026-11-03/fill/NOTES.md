# Fill M3 and M7 (2026-11-03)

Tom: "Fill it, let's go". Lean: `FillM3M7.lean` next to this file (intake, not built; checked with lean-lsp only, no `lake build`).
Namespace `RH.Plans.FillM3M7`. No `sorry`, no new axiom, no named missing Prop: every theorem prints
`propext, Classical.choice, Quot.sound` under `lean_verify` (checked: `weilDistribution_conv_window`, `heckeSelfAdjointW_of_windows`,
`weilBilin_heckeW_symm`, `weilForm_heckeW_le_of_RH`, `companionUnitary_iff_pf`, `companionUnitary_iff_mathlibRH`,
`companion_hypotheses_discharged`). Nothing here is a status; Lean is the only status. No RH is claimed.

## M3: the ConnesRZ glue D1 (proved, whole, not just term by term)

`weilDistribution_conv_window : 0 < x → IsWindow x g → ConnesRZ.weilDistribution (conv (ofR g) (starInv (ofR g))) = (weilForm x g : ℂ)`
(`ofR g = fun t => (g t : ℂ)`). Exactly the MANIFEST §4 hand derivation, same normalisation, no constants to correct. Terms:

| term | ConnesRZ | ours | lemma |
|---|---|---|---|
| pole | `ĥ(0) + ĥ(1)`, `h = g ⋆ g*` | `2 M₀(g)²` | `convSq_pole0`, `convSq_pole1` (via `mellinHat_conv`, `pole_one_eq` = evenness) |
| prime | `Σ'_n Λ(n)n^{-1/2}(h(log n)+h(−log n))` | `2 · primeComb x g` | `primeTsum_conv` (`conv_eq_autocorr`, `conv_even`, `autocorr_eq_zero_of_gt`: `A_g = 0` past `log x`, so the cut at `n ≤ x` is exact; `Λ 0 = 0`) |
| arch | `(1/2π)∫_ℝ ĥ(1/2+ir)(Re ψ(¼+ir/2) − log π)` | `(1/π)∫_{(0,∞)} ĝ² k` | `archTerm_ofR` (`ĥ(1/2+ir) = cosTransform`), `convSq_cos` (`ĥ = ĝ²`), `arch_halfline` (`integral_comp_abs`, `k` even by the sealed `archKernel_mono`) |

The general tool is `mellinHat_conv` (convolution theorem for ConnesRZ's twisted transform, from Mathlib `integral_convolution`),
for any continuous compactly supported complex `f, k`. The "hardest term" is not a blocker: the digamma evenness that the arch
reduction needs is the sealed `RH.BerryKeating.Heisenberg.archKernel_mono` (`|t| ≤ |u| → k t ≤ k u`, so `k(−t) = k t`); no
`ArchIntegrable` is needed for D1 (it is only needed for the linearity below, and it is supplied by the sealed
`RH.FreeItems.cosTransform_decay` / `integrable_of_bounds`).

Corollary chain, all proved:
* `Phi` (= ConnesRZ's Weil distribution of an even real test function, as a real number; `weilDistribution_ofR`), `Phi_add`,
  `Phi_smul` (linearity on smooth compactly supported functions; `archOK`, `summable_prime`).
* `Phi_conv_window : Phi (g ⋆ g) = weilForm x g` (D1 in real form), `Phi_conv_nonneg_of_RH : RiemannHypothesis → 0 ≤ Phi (f ⋆ f)`
  for every smooth compactly supported REAL `f`, from the sealed `ConnesRZFrontier.weilPositive_iff_mathlib_RH` (the
  `weil_positivity_of_RH` direction), `conv_shift` (translation invariance of `f ⋆ f`), `conv_smul`, `conv_parallelogram`.
* `weilForm_heckeW_le_of_RH : RiemannHypothesis → IsWindow y v → IsWindow y (heckeW p v) → W(T_p v) ≤ 4 p W(v)`. Proof:
  `a = τ_L v`, `b = τ_{−L} v` (`L = log p`), `T_p v = √p (a+b)`, `a⋆a = b⋆b = v⋆v`, parallelogram, positivity at the ODD test
  function `a − b`, D1 on `v` and `T_p v`. This is stronger than `RamanujanBound`: no photon-free hypothesis and `p` need not be prime
  (the photon term is absorbed because ConnesRZ positivity is the full form).
* `ramanujanBound_of_rh : RiemannHypothesis → RamanujanBound`, `ramanujanBound_of_pf : PFP → RamanujanBound` (hub).

## M7: Hecke self-adjointness of the Weil form (proved)

`weilBilin_heckeW_symm : IsWindow y f → IsWindow y' h → 0 < p → weilBilin x (heckeW p f) h = weilBilin x f (heckeW p h)`
(the window analogue of `T_selfAdj`; windows of any two levels, no polar form needed). Term by term:
* pole: `M₀(T_p g) = (p+1) M₀(g)` on both sides (sealed `poleMoment_heckeW`);
* arch: `cosTransform (heckeW p f) τ = 2√p cos(τ log p) f̂(τ)` (`cosTransform_heckeW`; Fourier multiplier), so `archBilin` is symmetric
  (`archBilin_heckeW_symm`);
* prime: `A_{T_p f, h}(t) = √p (A_{f,h}(t−log p) + A_{f,h}(t+log p)) = A_{f, T_p h}(t)` pointwise (`crossAutocorr_heckeW_left/right/symm`;
  translation invariance of the autocorrelation), so `primeBilin` is symmetric.

`weilForm_lin2` is the polar form of `W` on windows of one level (from the sealed `weilForm_combo_all`, any coefficients), `weilBilin_comm`
its symmetry. Then `heckeSelfAdjointW_of_windows : 0 < p → u, v, T_p u, T_p v windows of level y → HeckeSelfAdjointW y p u v`
and `companionQ_invariant_of_windows : Q(F_p(u,v)) = p Q(u,v)`.

## What this does to the Companion route

`companion_hypotheses_discharged`: `PFP → WeilTriangle` (Stitches' `weilTriangle_of_pf`, copied), `RiemannHypothesis → RamanujanBound`
(M3), `HeckeSelfAdjointW` on windows (M7). Hence
* `companionUnitary_of_pf : PFP → CompanionUnitary` (no extra hypothesis),
* **`companionUnitary_iff_pf : CompanionUnitary ↔ PFP`**, and `companionUnitary_iff_mathlibRH : CompanionUnitary ↔ RiemannHypothesis`.

Of `companionUnitary_of`'s three hypotheses (`hPF`, `hR : RamanujanBound`, `hT : WeilTriangle`): `hT` and `hR` are now consequences of `hPF`
(through the hub, `PFP ⇒ RH`, then M3), so what remains is **`hPF` = photon-free positivity itself**. Nothing else is open on this
path: the Ramanujan bound is the odd-sector positivity of `companion/NOTES.md` §3 item 2, and ConnesRZ positivity at the odd function
`τ_L v − τ_{−L} v` supplies it; the "extra odd-sector content" is not extra RH-strength input, it is RH again. The companion route is
therefore a faithful restatement of PFP (equivalent, no smaller); `companionQ_invariant` is the isometry statement it adds.

## Conventions and caveats

* Copies (intake files are not modules): `CompanionQ`, `CompanionUnitary`, `RamanujanBound`, `WeilTriangle`, `HeckeSelfAdjointW`,
  `companionQ_invariant`, `weilForm_smul` (and its pole/cos/autocorr/primeComb lemmas), `cs_of_quad`, `weilTriangle_of_pf`,
  `companionUnitary_of_pf_ramanujan`, `companionUnitary_imp_photonFree`. When `Companion.lean` / `Stitches.lean` are promoted, import them.
* Used sealed/vendored: `weilForm_combo_all`, `weilForm_eq_weilBilin`, `poleMoment_heckeW`, `window_hasCompactSupport`, `archKernel_mono`,
  `RH.FreeItems.{cosTransform_decay, integrable_of_bounds, isTest_conv}`, `RH.WeilParity.{conv_continuous,
  conv_hasCompactSupport}`, `RH.ArchEnclosure.continuous_archKernel`, `ConnesRZFrontier.weilPositive_iff_mathlib_RH`, hub
  `leaf_iff_photonFree`/`leaf_iff_mathlibRH`, and from `Vendor.Nov01.ConnectWeil` the vendored `crossAutocorr_comm`, `archKernel_abs_le`.
  Imports need those modules built (they are, per Stitches.lean's identical imports).
* D1 is stated for `0 < x` (for `x ≤ 1` the window is `0`).
* Not touched: `triangle_family/`, `ladder_ring/`, `FillM8.lean`.
