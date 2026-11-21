# hodge_kernel — the Weil form as the pole-free form with the kernel of ξ removed (2026-11-21)

Tom, on our Connes–van Suijlekom route: "Can we look at the connes van method and fix it", "not paper our proofs", "you
should be connecting and solving not redoing it.. or looking for an error that should be corrected", "you can use seal or
intake peices", "why didn't you just wired it and test before giving ot an agent", "make skelton with sorries and let he
agent fill it", "stop telling the agent to only look in sealed we have a bunch of stuff in intake".

Where the route stands in the record (`dag/STATE.md`, the Connes–van Suijlekom row; `plans_2026-11-18/overlap_gap/STITCH.md`):
ground states exist at every level, the kernel `Φ` of `ξ` (`xiKernel`) is a null vector of the whole-line form
(`kernelNull`), and the doors to RH and to `widen_core_ge_three` are sealed; the one open input is `[OPEN OVERLAP-Φ]`, the
ground states keep an overlap with the kernel.

Built with `sh intake/raw/plans_2026-11-21/hodge_kernel/build.sh` (repository root, about 7 s): no error, **no `sorry`**;
`HodgeKernel.out` prints the axioms of 37 theorems, every one `[propext, Classical.choice, Quot.sound]`. The file imports
sealed modules only (`Vendor/Whole/...`, `Theorems/...`, `Definitions/...`); no intake module is compiled.

## The connection, in `HodgeKernel.lean` (namespace `RH.HodgeKernel`)

`H0 g h = B_∞(g, h) − 2 M₀(g) M₀(h)`, the whole-line form without its pole term. Status is from `HodgeKernel.out`.

| statement | what it says | status, and what it applies (S = sealed, I = intake) |
|---|---|---|
| `poleMoment_xiKernel` (N1) | `M₀(Φ) = ξ(0) = ½` | proved: S `kernelTransform` at `z = −½`, `ξ(0) = ½` from S `Definitions/Def_RH_Thesis_Xi` by `simp` (the same one-line proof as I `RH.ConnectLeeYang.xi_zero`, `XiHub`), Mathlib `integral_complex_ofReal`. Numerically 0.49999999999998695 (`scratch/kernel_moments.out`) |
| `poleMoment_eq_neg_H0`, `photonFree_iff_orth`, `weilBInf_eq_H0_add`, `weilForm_eq_H0` | `M₀(h) = −H₀(Φ, h)` on windows; photon-free = `H₀`-orthogonal to `Φ`; `weilForm x g = H₀(g, g) + 2 H₀(Φ, g)²` | proved (S `kernelNull`, N1) |
| `weilForm_eq_weilBInf` (N2) | on a window of level `x`, `weilForm x g = B_∞(g, g)` | proved (S `weilBInf_eq_weilB`, `weilB_self`) |
| `cosTransform_xiKernel_decay` | `|Φ̂(τ)| ≤ M e^{−π|τ|/8}` | proved: S `RH.Hardy.norm_fourier_PhiC_le` at `y₂ = π/8`, S `RH.Hardy.PhiHat_eq_Bx` |
| `weilBInf_kernel_self` | `B_∞(Φ, Φ) = 0` | proved: `B_∞(Φ, Φ_X) = 0` (S `kernelNull`, S `xiCut_isWindow`) and `B_∞(Φ, Φ_X) → B_∞(Φ, Φ)` by dominated convergence (S `poleMoment_xiCut_tendsto`, `cosTransform_xiCut_tendsto`, `abs_cosTransform_xiCut_le`, `integral_xiCut_mul_tendsto`, `crossAutocorr_swap`, `xiKernel_abs_le_dexp`, `xiKernel_abs_integrable`; the decay of `Φ̂` above for `Φ̂ k ∈ L¹(0,∞)`) |
| `H0_kernel_self` (N3) | `H₀(Φ, Φ) = −½` | proved from `weilBInf_kernel_self` and N1; **the statement did not change** (the `tsum` and the integral in `weilBInf Φ Φ` converge) |
| `HodgeIndex`, `hodgeIndex_iff_stability`, `riemannHypothesis_of_stability` (N4), door `riemannHypothesis_of_hodgeIndex` | Weil positivity at every level is `H₀(g, g) H₀(Φ, Φ) ≤ H₀(Φ, g)²` on windows; it gives `RiemannHypothesis` | proved (S `stability_iff_rh`, S `riemann_hypothesis_of_zeta_ne_zero`); the door has standard axioms |
| `bottom_mul_overlap`, `bottom_mul_cut_overlap` | `m ∫ θ h = H₀(h, θ) + 2 M₀(h) M₀(θ)`; `m ∫ θ Φ_X = B_∞(Φ_X, θ)` | proved (S `groundState_pairing`, `xiCut_isWindow`) |
| `xiKernel_pos`, `sqOver_isWindow`, `rel_null` (N5) | `Φ > 0`; `g²/Φ` is a window of the level of `g`; `B_∞(g²/Φ, Φ) = 0` | proved: S `RH.Hammer.JensenClosed.RH.Jensen.Phi_pos` with S `xiKernel_eq_two_mul_Phi_abs`; S `xiKernel_contDiff`, `xiKernel_even`, `kernelNull`, `weilBInf_comm` |
| `crossAutocorr_rel` (N6) | `C_{g²/Φ,Φ}(t) + C_{Φ,g²/Φ}(t) − 2C_{g,g}(t) = relJump g t` | proved: the identity is pointwise in `u` (no change of variable is needed); integrability from compact support |
| `weilBInf_split_rel` (N8) | `B_∞(g, g) − B_∞(g²/Φ, Φ) = relPole + relArch + relPrime` | proved: N1, N6; `ĥ F̂ k ∈ L¹(0,∞)` from S `window_cos_arch_integrable`; the comb of a window finite (S `comb_term_eq_zero`), the comb of `Φ` against a window summable with terms `≤ 2K/n²` (S `abs_crossAutocorr_le`, `crossAutocorr_swap`) |
| `relArch_nonneg` (N7) | `relArch g ≥ 0` | proved: polarisation `ŝΦ̂ = ¼((ŝ+Φ̂)² − (ŝ−Φ̂)²)`, `s = g²/Φ`, and S `RH.Connections.SethWindow.arch_eq_levy_of` (Lévy form for any even integrable function with the spectral hypotheses, `Vendor/Whole/Other/SethWindow.lean`) applied to `g`, `s + Φ`, `s − Φ`, with S `autocorr_eq_spectral_even`, `pairing_term_of`, S `RH.Thesis.CC.integrable_cosTransform_sq`, S `RH.ConnectWeil.archWin_all`, S `LevyEnergy.archKernel_series`, `termK_nonneg`. The `k(0)` parts cancel (`∫ sΦ = ∫ g²`); the Lévy terms combine to `∫₀^∞ e^{−(2n+½)u} relJump g u du ≥ 0`. The Lévy series of `s ± Φ` is shown summable here (`ArchData.summable`; I `RH.ConnesVSQuad.summable_levyTerm` is for windows only) |
| `weilForm_eq_rel`, `RelPositive`, `relPositive_iff_stability`, door `riemannHypothesis_of_relPositive` | `weilForm x g = 2M₀(g)² − ∫ g² e^{−u/2}/Φ + relArch g + relPrime g`; RH is: the jump energies of `g/Φ` with weights `Φ(u)Φ(v)` plus the photon are at least `∫ g² e^{−u/2}/Φ` | proved; the door has standard axioms |

No definition or statement of the skeleton changed. Added helper statements: `comb_term_le`, `kernel_cos_arch_integrable`,
`xiKernel_abs_le_exp3`, `abs_crossAutocorr_le_kernel`, `crossAutocorr_xiCut_kernel_tendsto`, `comb_kernel_summable`,
`arch_integrable_of_bdd`, `integrable_exp_neg_abs`, `integrable_cosTransform_xiKernel_sq`, `ArchData` (a `Prop`
structure: even, integrable, continuous, bounded, `f̂² ∈ L¹`, `f̂² k ∈ L¹(0,∞)`) and its lemmas, `relJump_nonneg`.

Searched before filling (both graphs, several names): N1 I `RH.Door1.poleMoment_xiKernel_ne_zero` (`FarGhost`, only `≠ 0`),
I `RH.ConnectLeeYang.xi_zero`; N3 S `KernelLimit`, `KernelCut`, `KernelTail`, I `overlap_gap` (`∫Φ² = 0.319752`),
S `RH.Hardy.*` (the decay of `Φ̂` came from there); N5 S `Phi_pos`, S `FillDeBruijn.Phi_nonneg` (nonnegativity only);
N7 S `SethWindow.arch_eq_levy_of` (used), S `OddSectorTwo.archPair_polar`, I `ArchLevy`, I `MagicMap.levyTerm_split`
(window statements, not used).

## Against `RH.Hodge` (`Definitions/Def_RH_Tower_Hodge.lean`, `Theorems/Thm_RH_Hodge_*.lean`)

The record's finite form: windows `φ : ι → ℝ → ℝ`, `A₀ = gram x φ = (1/π) archBilin − 2 primeBilin` (no pole term),
`c = poleVec φ` (`cᵢ = M₀(φᵢ)`), `negForm A₀ = −⟨·, A₀ ·⟩`, `HodgeHyp B H : ∀ D, B D H = 0 → B D D ≤ 0`, and an ample
class `x₀` given by hypothesis: `A₀ x₀ = c` (`hx`), `c · x₀ < 0` (`hR`).

Proved in `HodgeKernel.lean` (last section):

* `gram_eq_H0`: for windows of a level `y ≤ x`, `gram x φ i j = H₀(φᵢ, φⱼ)` (the two cross-correlations of even
  functions agree, `crossAutocorr_comm_of_even`).
* `gram_mulVec_eq_poleVec_iff`: `hx` holds iff `Σⱼ x₀ⱼ H₀(φᵢ, φⱼ) + H₀(Φ, φᵢ) = 0` for every `i`: `Σ x₀ⱼ φⱼ + Φ` is
  `H₀`-orthogonal to the family, so `x₀` is the `H₀`-projection of `−Φ` on the span (sign: `x₀ ↔ −Φ`).
* `poleVec_dotProduct_eq`: `c · x₀ = −Σⱼ x₀ⱼ H₀(Φ, φⱼ)`; for `x₀ = −Φ` exactly this would be `−M₀(Φ) = −½ < 0`, and
  `negForm(x₀, x₀) = −H₀(Φ, Φ) = ½ > 0` (`H0_kernel_self`) is the conclusion of `RH.Hodge.photon_is_ample_class`.
* `weil_hodgeHyp_iff_index_le_one_of_kernel`: the record's `weil_hodgeHyp_iff_index_le_one` with `hx`, `hR` replaced by
  the orthogonality to `Φ + Σ x₀ⱼ φⱼ` and `Σⱼ x₀ⱼ H₀(Φ, φⱼ) > 0`; it uses the record's `HodgeHyp`, `negForm`, `gram`.
* The cuts: `Φ` is not a window, so no finite family of windows contains it, and `hx` holds exactly only for families
  whose span contains the projection. For `x₀ = −Φ_X` (a family containing the cut): the residual of `hx` is
  `H₀(φᵢ, Φ − Φ_X)`, which tends to 0 (`H0_xiCut_tendsto`: `H₀(Φ_X, h) → −M₀(h)`), and `c · x₀ = −M₀(Φ_X) → −½`
  (`poleMoment_xiCut_tendsto_half`). Exact equality at a finite cut is not claimed.
* `kernelHodgeHyp_iff_photonFree`: `HodgeHyp(−H₀, Φ)` read on windows (no window `H₀`-orthogonal to `Φ` has negative
  `H₀`-square) is photon-free Weil positivity.

Restatements (the pairs), whole-line on windows with the explicit vector `−Φ` in place of a hypothesis:
`hodgeIndex_iff_stability` ~ the hypothesis of `RH.Hodge.hodgeHyp_of_inequality` (`B = −H₀`, `H = Φ`, `B H H = ½`);
`kernelHodgeHyp_iff_photonFree`, `photonFree_iff_orth` ~ `RH.Hodge.photonFree_iff_hodgeHyp`, `pfSpan_iff_hodgeHyp`,
`pfMat_iff_hodgeHyp`; `H0_kernel_self` with `poleMoment_xiKernel` ~ `photon_is_ample_class` (its two hypotheses with
values); `weilForm_eq_H0` ~ the record's `weilForm_combo_all` (`2(c·v)² + v·A₀v`). The record's `HodgeHyp` is not
restated for `H₀`: it needs a `BilinForm` on a vector space, and `H₀` is defined on functions whose integrals converge.
New here: the kernel as the explicit vector with `M₀(Φ) = ½`, `B_∞(Φ, Φ) = 0`, `H₀(Φ, Φ) = −½`; `gram_eq_H0` and the
projection reading of `x₀`; the form relative to the kernel (`rel_null`, `crossAutocorr_rel`, `weilBInf_split_rel`,
`relArch_nonneg`, `RelPositive` and its door).

## Against the Brandt side (`RH.HornWick`)

`ShedIsWeil L` (`Definitions/Def_RH_Triangle_HornWick.lean`): for every window `g` with `M₀(g) = 0` there are a level
`k` and `D` with `Σ D = 0` and `weilForm x g = −hodgeQ D`, `hodgeQ D = (Σ D)² − D·Lap D`. Its doors: S `rh_of_shedIsWeil`,
S `RH.WiringPass.riemannHypothesis_of_shed_levels` (with `PhotonShedLadder`). Proved: `shedIsWeil_iff_H0`: `ShedIsWeil L`
iff every window with `H₀(Φ, g) = 0` has `H₀(g, g) = −hodgeQ D` for a shed `D`. So the kernel of `ξ` stands where the
level has its mass vector `m` (`m_dot_B`: `m` is the `B`-eigenvector, `hodgeQ` positive on it, and `Σ D = 0` the
orthogonal complement). `HodgeIndex`, `poleMoment_eq_neg_H0` and `weilForm_eq_H0` do **not** supply `ShedIsWeil` or
`PhotonShedLadder`: those are realisations of the Weil form by Brandt data, and the index statement is Weil positivity
itself; what this file gives the Brandt side is the target in pole-free form (`H₀` on `Φ^⊥`, `−hodgeQ` on `Σ D = 0`).
No composition here closes or drops a hypothesis of `riemannHypothesis_of_shed_levels`.

## What the filled identities give

For a ground state `θ` of level `x` with bottom `m` and a cut `Φ_X` inside the level, `bottom_mul_cut_overlap` gives
`m ∫ θ Φ_X = B_∞(Φ_X, θ) = H₀(Φ_X, θ) + 2 M₀(Φ_X) M₀(θ)`, and `M₀(Φ_X) → ½`. If `B_∞(Φ, θ) = 0` (true when `θ` is a
window, `kernelNull`; a ground state is only an `L²` function vanishing outside the window, so this is not proved
here), then `m ∫ θ Φ_X = B_∞(Φ_X − Φ, θ)`: the bottom is the tail pairing divided by the overlap. So `m → 0` exactly
when the overlap `∫ θ Φ_X` is not small against the tail pairing, which is `[OPEN OVERLAP-Φ]` again; no more concrete
statement was found that implies it. The relative form gives a second reading of RH: `RelPositive`, the jump energies
of `g/Φ` (archimedean, `relArch ≥ 0` proved; primes, `relPrime_nonneg`) plus `2M₀(g)²` are at
least the weighted mass `∫ g² e^{−u/2}/Φ`; both energies are now proved nonnegative, so the open content is the size
comparison, not a sign.

Not established: that `HodgeIndex` or `RelPositive` is easier than Weil positivity (each is equivalent to it); any
Brandt realisation.
