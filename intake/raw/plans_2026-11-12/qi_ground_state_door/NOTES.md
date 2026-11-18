# The ground-state door for ℚ(i)

Asked for by the coordinating session, 2026-11-12: the general-limit ground-state door (`../ground_state_door/`) for the Weil matrix
of `ζ_{ℚ(i)} = ζ · L(·, χ₋₄)` on `[0, log x]`.

`QiGroundStateDoor.lean`, compiled at the pin against the intake modules in `.lake/intake_build/` (`WireConnes`, `DedekindGaussian`
and their imports; `test.sh`; `QiGroundStateDoor.out`: no errors, no warnings, all 40 declarations on
`[propext, Classical.choice, Quot.sound]`). Namespace `RH.ConnesVSQuad.QiGround`. It does not import `GroundStateDoor`: its door is
for `qWeil` only, so the general-limit argument is restated here for any special-form kernel and applied to the ℚ(i) matrix.

## The matrix

`qWeilK x = qWeil x + qChi x`, `L = log x`, entries `k_{mn}(y) = (U_m* ∗ U_n)(y) + (U_m* ∗ U_n)(−y)`:

- `qArchChi L = qArch L + (log 4 / 2) δ₀ + qDensity L (1/(2 cosh(y/2)))`: the archimedean pairing of `L(·, χ₋₄)` in the form of
  `compute/sage/dedekind_gaussian/dedekind_gaussian.py` `arch_chi_mats` way (ii) (`k_χ − k = π sech(πτ) + log 4`, sealed in
  `DedekindGaussian.archKernelChi_sub_archKernel`). The `δ₀` part is the matrix `log 4 · 1`.
- `qChi x = qArchChi L + qDirac L (Icc 1 ⌊x⌋) (−Λ(k) χ₋₄(k) k^{−1/2}) (log k)`, `χ₋₄ = DedekindGaussian.chi4`.
- Way (i) = way (ii), in Lean: `qArchChi_eq_levy`: every entry of `qArchChi L` is `archPairChiLevy L k_{mn}`, the shape of `archPair`
  with `k_χ(0) = archKernelChi 0` and the Lévy weight `w_χ(u) = 2e^{−3u/2}/(1 − e^{−2u})`, by `w − w_χ = sech(u/2)`,
  `∫₀ᴸ sech(y/2) = 4 arctan(e^{L/2}) − π`, `∫_L^∞ sech(u/2) = 2π − 4 arctan(e^{L/2})` and `k_χ(0) = k(0) + π + log 4`.

## Statements

| statement | what it says |
|---|---|
| `riemannHypothesis_of_specialQ_ground_states_limit` | any sequence of `SpecialQ` kernels with H1, H2, H3 at `lam k` and the general-limit convergence gives RH (`theorem_6_1_L2`, sealed Hurwitz door) |
| `lamStarOf`, `lamStar_eq_lamStarOf`, `H1_of_lower` | the bottom of the Rayleigh quotients of a kernel; `lamStar x = lamStarOf (qWeil x)` by `rfl`; a lower bound `c` gives `c ≤ lamStarOf q` and H1 at `lamStarOf q` |
| `specialQ_qArchChi`, `specialQ_qChi`, **`specialQ_qWeilK`** | Prop. 4.1: `SpecialQ (qWeilK x) (ψ′) (ψ)` with `ψ = psiWeilK x`, `a = ψ′` literally |
| `qForm_qArchChi`, `qForm_qChi`, `sech_phiV_ge`, `primesChi_phiV_ge`, `qChi_lower`, **`qWeilK_lower`** | `v·Q^K_N v ≥ lamWeilK x · v·v`, `lamWeilK = lamWeil + lamChi`, `lamChi x = k(0) + ∫_{log x}^∞ w + log 4 − log x − 2S_x` (crude) |
| `lamStarK`, `lamWeilK_le_lamStarK`, **`H1_weilK`** | H1 for `qWeilK x` at `lamStarK x = lamStarOf (qWeilK x)` |
| **`theorem_6_1_weilK`** | under H2, H3 at `lamStarK x`, `ξ` even, `ξ` the Fourier coefficients of `g ∈ L²(0, 1]`: every zero of `ftOn01 g` is real |
| **`riemannHypothesis_of_weilK_ground_states_limit`** | the door (below) |
| `riemannHypothesis_of_weilK_ground_states_limit_dedekind` | the same with `L` vanishing at the zeros of `ζ(s) · L(s, χ₋₄)` (`DedekindGaussian.chiC`) |
| `qFormChi_eq_pairing`, `qFormK_eq_pairing` | with `f = Σ v_k U_k`, `Φ(y) = Re((f*∗f)(y) + (f*∗f)(−y))`: `v·Q^K_N v = ∫₀ᴸ 2cosh(y/2)Φ + 2 archPair L Φ + log 4 ∫|f|² + ∫₀ᴸ Φ/(2cosh(y/2)) + Σ_{n≤x} (−Λ(n)(1 + χ₋₄(n)) n^{−1/2}) Φ(log n)` |
| `levyW_sub_levyWChi`, `integral_sech`, `integral_sech_Ioi`, `archKernelChi_zero`, `archPairChiLevy_eq`, **`qArchChi_eq_levy`** | way (i) = way (ii) (above) |

Axiom line of each (`QiGroundStateDoor.out`): `[propext, Classical.choice, Quot.sound]`.

## `SpecialQ`

Proved, no obstruction: `SpecialQ` (sealed `RH.ConnesVS.SpecialQ`) has four fields (`diag`, `off`, `a_even`, `b_odd`) and no
sign or positivity condition. The extra parts are a `δ₀` with any real coefficient (`specialQ_delta`, `specialQ_smul`), an
interval-integrable density (`specialQ_density`), and a Dirac combination with any real weights at points in `[0, L]`
(`specialQ_dirac`; `log k ∈ [0, log x]` for `k ≤ ⌊x⌋`). Signs enter only H1, through `|Φ(y)| ≤ Φ(0)`, `0 < 1/(2cosh) ≤ 1/2`,
`|χ₋₄| ≤ 1`.

## The door's hypotheses (`riemannHypothesis_of_weilK_ground_states_limit`)

`x k > 1`; `δ k > 0`; `g k ∈ L²(0, 1]` with real Fourier coefficients `ξ k`, `ξ k` even; H2: `(lamStarK (x k) + δ k) v·v ≤ v·Q^K_N v`
for every `N` and `v ⊥ ξ k`; H3: for every `ε > 0` an even unit `u` with `Σ (u_j − ξ k j)² < ε²` and `u·Q^K_N u < lamStarK (x k) + ε`;
`c k` differentiable and zero-free on `Re s > ½`, `σ k ≠ 0`; `L` analytic on `Re s > ½`, `L 2 ≠ 0`, `L s = 0` at every zero of `ζ`
with `Re s > ½`, `s ≠ 1`; and `c k s · ftOn01 (g k) (σ k · (−i(s − ½))) → L` locally uniformly on `Re s > ½`. H1 is discharged (`H1_weilK`), `SpecialQ` too.

## What remains

- H2 and H3 for `qWeilK` at a sequence of levels. Numerically: `compute/receipts/2026-11-12_door_ground_states` part D, rung 2 (the
  ℚ(i) form with its pole term, in that run's own finite basis, `x = 2 … 20`): ground state even, relative gap at least 2.27 at every
  computed level. Not in Lean.
- The convergence `hconv` to a limit that vanishes at every zero of `ζ` on `Re s > ½`, an off-line one included: the RH content.
- Not needed by the door, needed to call `qWeilK` the Weil matrix of `ζ_{ℚ(i)}` in the normalisation of `DedekindGaussian.weilFormK`:
  on windows, `(1/π)∫₀^∞ ĝ² k_χ = archPairChiLevy (log x) (2A_g)` (the `χ` analogue of the intake `arch_eq_archPair`). With `arch_eq_archPair`
  for `k` and `archPairChiLevy_eq`, it reduces to the cosine transform `∫₀^∞ sech(u/2) cos(τu) du = π sech(πτ)` and Plancherel `(1/π)∫₀^∞ ĝ² = ‖g‖²` (windows are even) for
  the `log 4` term. Neither is in Lean here. The twisted comb matches `−2 primeCombChi` termwise as `neg_two_primeComb` does for `ζ` (not restated).
- `lamWeilK` is crude (both `−8 sinh(L/2)` and `−4S_x` grow like `√x`); only `lamStarK` enters H2, H3.

Not frozen; not filed by this folder (backlog row and MANIFEST line handed to the coordinator).
