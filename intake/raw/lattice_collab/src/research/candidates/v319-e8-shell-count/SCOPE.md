# V319 Stage 0: scope for the octavian shell count 240·σ₃(n)

Packet: `lattice-graph/research/rh-coordination/plugin-runtime/staging/v319-e8-shell-count-scope.json`.
Status: **scoping only**. No proof is written here. Evidence level: `open`.
Target gate: replace the PAPER/STD citation "octavians of norm n number 240σ₃(n)", used for SF:121-122 shell
positivity and the r_{m,d} counts, with a Lean theorem on the project's own shells.

## 1. Intended object and exact target

The pinned supplier definitions, all from `formal/modern/` in this worktree:

| file | sha256 | role |
|---|---|---|
| `OriginalOctavians24.lean` | `65db7bd884837aad5b502ec7e060af4d9cf5611cdc8e2d19edbe66cb329e8458` | `Generations.octB` (basis ×12), `octG` (Gram), `normZ`, `bilZ`, `oct_gram`, `oct_unimodular` |
| `OctavianTypes.lean` | `e7a8336763fa0068bc611df9171c3d2c963f24c9c3405efaa66165e70e7a0dc2` | `VecZ := Fin 8 → ℤ` |
| `OctavianLattice.lean` | `2a2b692a0803328a05cf1f0fc7a11345dabb4bad5974a3ce86069574cb369fa0` | `latticeVec`, `IsOctavian`, `shell n`, `mem_shell` |
| `LatticeIntegral.lean` | `0d10b568879fcc687f15c08ffad9821f1de69ca2570222a9ae3bbfb1afee6e6d` | `latticeN c` = ½ cᵀ·octG·c |
| `IntegerFrame.lean` | `55be85618a778860862a773f45880932269db0e06f6d120499c3468856344e57` | `integerFrame`, `integerFrame_sum_sq` (ΣD² = 8·latticeN) |
| `FrameImage.lean` | `1cec4935253c011d01c720167e84a3714aecc07f4987273fae4a4299b12751d5` | `V171.FrameAdmissible`, `frameInverse`, `frameAdmissible_iff_exists` |
| `NaturalReturn.lean` | `554f21f8514015c08db3d1ff045bba81437b6fa15f5d9700d36612de3cb9329c` | `ShellIndex n := {k // k ∈ shell n}` (line 124) |
| `ShellFrame.lean` | `fb366095da72dcf122eba329b52d3ca9b63d3112f7465b8031a9592c3628e45b` | `V171.FrameShell`, `shellFrameEquiv`, `frameShell_card` |

Scaling. A coefficient vector `c : VecZ` gives `u = latticeVec c = Σ c_j·octB j` (integers) and the physical
octavian `x = u/12`. `bilZ u u = 2·normZ u` and `oct_gram` (bilZ(octB i, octB j) = 144·octG i j) give
`normZ u = 72·cᵀ·octG·c = 144·latticeN c`, and `N(x) = normZ u / 144 = latticeN c`. `octG` is even
(`oct_even`) and unimodular (`oct_unimodular`, `oct_det`), so the roots are the 240 vectors with latticeN = 1.
`shell n` is the Finset of `k` with `IsOctavian k ∧ normZ k = 144·n` (`mem_shell`), which is exactly the set
of octavians of norm `n`. No new object needs to be defined.

**Target statement** (namespace `DesertOctavian`, `σ = ArithmeticFunction.sigma`, `σ 3 n : ℕ`):

```lean
theorem shell_card_eq_240_sigma3 (n : ℕ) (hn : 1 ≤ n) :
    (shell n).card = 240 * ArithmeticFunction.sigma 3 n

theorem shell_card_zero : (shell 0).card = 1
```

The `n = 0` case is separate because Mathlib's `σ 3 0 = 0`. In generating-function form the claim is
Σₙ |shell n| qⁿ = 1 + 240 Σ_{n≥1} σ₃(n) qⁿ = E₄. The equivalent coefficient form follows from the reviewed
`V171.coefficientShellEquiv`: `Nat.card {c : VecZ // latticeN c = n} = 240 * σ 3 n`.

**Cheap check, NUM-exact discovery only and not a proof.**
`check_shells.py` runs an exact rational Fincke–Pohst enumeration of `latticeN c ≤ 5` using the verbatim
`octG`, `latticeN` and `integerFrame` polynomials. It finds 56,881 vectors, with shell counts
1, 240, 2160, 6720, 17520, 30240 for n = 0..5. These equal 240σ₃(n) for n ≥ 1, matching the docstring claim
in `OriginalOctavians24.lean`. On every enumerated vector it also confirms ΣD² = 8·latticeN for
D = integerFrame c, a single common parity of the D-coordinates, and 4 ∣ ΣD. Separately, the 15 generators of
the D₈⁺-type frame lattice satisfy `FrameAdmissible`.
Log: `evidence/check_shells_n5.log` (sha256 `1fad7febe6a4e8aa87016dc289c7ee9a5f561f483d53e55bda066c0451a8fd5f`).
Script sha256: `98259a8eb1527e130ce1e58cb3bb9c99d5e483186cda1f81015f698f84ed5afb`.

## 2. Route inventory over the pinned Mathlib (8f9d9cff, Lean 4.28.0)

Source was grepped in the clean pinned checkout
`lattice-graph/research/novel-V288-endpoint-mass-2026-11-07/native-setup/20261107-native-v3/workspace/.lake/packages/mathlib`
(`git rev-parse HEAD` = 8f9d9cff…). The names below were then elaborated with `#check` in the offline
audit image `sha256:615d1fbc…`, which has the same Mathlib revision.
Probe: `probe/V319Probe.lean` (sha256 `707e9ab64769c06c87bb504205452750e577f3ef95b03c769688c5774789766d`).
Log: `evidence/probe3.log` (sha256 `da098493186e993f0c3a0a2a27bf40c5bdb0a4b971b305c3846944abd250f0c5`).
The probe exits 0 and every name resolves.
Paths are relative to `Mathlib/`; `MF/` = `NumberTheory/ModularForms/`.

### R1, modular forms

| ingredient | status | declaration, file:line |
|---|---|---|
| θ₃ and its S/T laws | PRESENT | `jacobiTheta` MF/JacobiTheta/OneVariable:29; `jacobiTheta_S_smul` :43 (factor `(-I*τ)^(1/2)`); `jacobiTheta_T_sq_smul` :37 (period 2 only) |
| two-variable θ with its functional equation | PRESENT | `jacobiTheta₂` MF/JacobiTheta/TwoVariable:252; `jacobiTheta₂_functional_equation` :471; `_add_left` :390; `_add_left'` :396; `_add_right` :382 (τ+2); `_neg_left` :405; `hasSum_jacobiTheta₂_term` :262; `norm_jacobiTheta₂_term_le` :83; `hasFDerivAt_jacobiTheta₂` :293 |
| θ₂, θ₄ as named functions; θ(τ+1) = θ₄ shift | MISSING (easy) | define θ₄ = jacobiTheta₂ (1/2) τ and θ₂ = cexp(πiτ/4)·jacobiTheta₂ (τ/2) τ; their S-laws follow from `jacobiTheta₂_functional_equation`; the τ+1 shift is termwise (n² ≡ n mod 2) |
| θ_E8 = ½(θ₂⁸+θ₃⁸+θ₄⁸), or any lattice theta series | MISSING | no lattice theta, no E8 lattice and no multi-dimensional Poisson summation; Poisson is 1-D only: `Real.tsum_eq_tsum_fourier_of_rpow_decay` Analysis/Fourier/PoissonSummation:212, `Complex.tsum_exp_neg_quadratic` Analysis/SpecialFunctions/Gaussian/PoissonSummation:87 |
| tsum of a product over `Fin 8 → ℤ` | MISSING (easy) | binary only: `tsum_mul_tsum_of_summable_norm` Analysis/Normed/Ring/InfiniteSum:68 and `summable_mul_of_summable_norm` :45; induct with `Fin.consEquiv` |
| regroup a lattice sum by norm | PRESENT | `HasSum.tsum_fiberwise` (to_additive of `HasProd.tprod_fiberwise`) Topology/Algebra/InfiniteSum/Constructions:241 |
| ModularForm / CuspForm, product, level-1 cusps | PRESENT | `ModularForm` MF/Basic:99; `CuspForm` :107; `ModularForm.mul` :335; `ModularFormClass.bdd_at_infty` :671; `OnePoint.isBoundedAt_iff_forall_SL2Z` MF/BoundedAtCusp:110; `SpecialLinearGroup.SL2Z_generators` LinearAlgebra/Matrix/FixedDetMatrices:271; `SlashInvariantForm.slash_S_apply` MF/Identities:47 |
| E₄ as a modular form, q-expansion with σ₃ | PRESENT | `ModularForm.E` MF/EisensteinSeries/Basic:47 (`ModularForm Γ(1) k`, 3 ≤ k); `EisensteinSeries.q_expansion_bernoulli` MF/EisensteinSeries/QExpansion:293 (E = 1 − (2k/B_k)·Σ_{n:ℕ+} σ_{k−1}(n)qⁿ); `bernoulli'_four` NumberTheory/Bernoulli:117 with `bernoulli_eq_bernoulli'_of_ne_one` :202, giving B₄ = −1/30 (checked by `example` in the probe), so the coefficient is 240 |
| dim M₄(SL₂ℤ) = 1 or S₄ = 0 | MISSING | only weight ≤ 0: `ModularFormClass.levelOne_neg_weight_eq_zero` MF/LevelOne:83, `levelOne_weight_zero_const` :89, `ModularForm.levelOne_weight_zero_rank_one` :95, `levelOne_neg_weight_rank_zero` :100. No valence formula, no Δ, no finrank in positive weight |
| Δ = η²⁴: η, nonvanishing, link to E₂ | PRESENT | `ModularForm.eta` MF/DedekindEta:63; `eta_ne_zero` :93; `differentiableAt_eta_of_mem_upperHalfPlaneSet` :132; `logDeriv_eta_eq_E2` :150 |
| E₂ transformation | PRESENT | `EisensteinSeries.E2` MF/EisensteinSeries/E2/Defs:60; `D2_S` :101; `G2_S_transform` E2/Transform:188; `E2_slash_action` :224; `riemannZeta_two` NumberTheory/LSeries/HurwitzZetaValues:214 |
| η or Δ S-transformation; Δ as a weight-12 cusp form; Δ/q → 1 | MISSING (hardest) | to build from the four lines above plus `IsOpen.is_const_of_deriv_eq_zero` Analysis/Calculus/MeanValue:764, `Convex.isPreconnected`, `convex_halfSpace_im_gt` Analysis/Complex/Convex:65 |
| Jacobi triple product (θ nonvanishing) | MISSING | none |
| q-expansion uniqueness | PRESENT | `qExpansion_coeff_unique` MF/QExpansion:530 (root namespace: HasSum (c m • 𝕢 h τ ^ m) (f τ) for all τ gives c m = coeff m); `ModularFormClass.hasSum_qExpansion` :164; `qExpansion_eq_zero_iff` :429; `ModularFormClass.exp_decay_sub_atImInfty` :257; `CuspFormClass.exp_decay_atImInfty` :325 |

Missing Lean for R1 is estimated at 2,000–3,700 lines, of which roughly 1,000–1,700 are for Δ/S₄ = 0 alone.

### R2, isometry

Mathlib has only `CartanMatrix.E₈` (Data/Matrix/Cartan:73), with no E8 lattice. **The project already proves
the isometry.** `integerFrame` (IntegerFrame.lean) maps coefficients to D = 2x with ΣD² = 8·latticeN c.
`FrameAdmissible`, `frameInverse` and `integerFrame_frameInverse` (FrameImage.lean) give the inverse on the
image. `V171.shellFrameEquiv n : ShellIndex n ≃ FrameShell n` (ShellFrame.lean) is a bijection on every whole
shell, n = 0 included.

The one missing piece is the explicit D₈⁺ description of `FrameAdmissible`: all D_i share one parity and
4 ∣ ΣD. The Python check found the image to have this form, and the index is 256 on both sides.
`frameAdmissible_double` already covers the even half. The remaining odd half is linear, so `omega` should
close it. Estimated at 120–250 lines.

### R3, elementary or arithmetic routes

- **Jacobi eight-square count r₈(n): MISSING.** Mathlib has only Lagrange existence: `Nat.sum_four_squares`
  NumberTheory/SumFourSquares:199 and `euler_four_squares` :27. With it, E8 = D₈ ∪ (D₈ + ½·1) would give
  |shell n| = r₈(2n) + ½·r₈^{odd}(8n). Every known proof of r₈ needs the triple product or
  modular/elliptic identities, which are also missing. This route is at least as large as R1 and has no
  Mathlib support.
- **Octavian arithmetic** (Conway–Smith style): count norm-p octavians as 240(p³+1) through isotropic vectors
  of E8/pE8, then extend to all n by "unique factorisation modulo metacommutation". This is non-associative,
  has no Mathlib support, and the prime-power and multiplicativity step is research-scale. The project's
  `depth_octonion` (legacy Generations:20188) is a real cosh identity, not a count. Not recommended.

## 3. Recommendation: route R1 (θ_E8 = E₄), with R2 supplied by the project frame

Each unit below is a separate module under this directory. Each is independently buildable and reviewable,
and imports only Mathlib, the pinned suppliers and earlier units.

| unit | content | est. lines |
|---|---|---|
| **U1** | Frame bridge: D₈⁺ form of `FrameAdmissible`; shell card as a frame count; `shell_card_zero` | 120–250 |
| U2 | Define θ₂, θ₃, θ₄ and the frame theta sum. For Im τ > 0, prove HasSum over {D // E8Frame D} of cexp(πiτ·ΣD²/4) = ½(θ₂⁸+θ₃⁸+θ₄⁸). This needs the pi-product of tsums lemma, the parity split D = 2v or 2v+1 (the sign-twisted half-integer factor is 0 by n ↦ −1−n), and 8 ∣ ΣD² on E8Frame | 400–700 |
| U3 | For τ ∈ ℍ: θ₃(−1/τ)⁸ = τ⁴θ₃⁸, θ₂(−1/τ)⁸ = τ⁴θ₄⁸, θ₄(−1/τ)⁸ = τ⁴θ₂⁸ (from `jacobiTheta₂_functional_equation` and `cpow_nat_mul`); θ₃(τ+1) = θ₄(τ), θ₄(τ+1) = θ₃(τ), θ₂(τ+1)⁸ = θ₂(τ)⁸ | 250–450 |
| U4 | `thetaE8 : ModularForm Γ(1) 4`: S and T invariance, extended to SL₂ℤ by closure induction on `SL2Z_generators`; holomorphy via `hasFDerivAt_jacobiTheta₂`; boundedness via `isBoundedAt_iff_forall_SL2Z` plus theta bounds | 350–600 |
| U5 | `delta : CuspForm Γ(1) 12` with Δ = η²⁴, Δ ≠ 0 on ℍ, and \|Δ(τ)\| ≥ c·e^{−2π Im τ} for Im τ ≥ 1. **Hardest lemma:** Δ(−1/τ) = τ¹²Δ(τ), via logDeriv(Δ∘S·τ⁻¹²/Δ) = 0, using `logDeriv_eta_eq_E2`, `E2_slash_action`, `D2_S` and `riemannZeta_two`; constancy on the convex ℍ; evaluation at τ = i | 700–1200 |
| U6 | S₄ = 0: `f : ModularForm Γ(1) 4` with `valueAtInfty f = 0` (equivalently qExpansion coeff 0 = 0) gives f = 0. Build f/Δ as a `ModularForm Γ(1) (-8)` using `exp_decay_sub_atImInfty` and the U5 lower bound, then apply `levelOne_neg_weight_eq_zero` | 300–500 |
| U7 | Assembly: thetaE8 − E 4 has constant term 0, so it vanishes by U6. Regroup U2 with `HasSum.tsum_fiberwise` (finite fibers via U1). Apply `qExpansion_coeff_unique` against `q_expansion_bernoulli` (B₄ = −1/30). This gives `shell_card_eq_240_sigma3` | 300–500 |

Total: **about 2,400–4,200 new Lean lines. This is a weeks-scale formalization**, realistically 2–4 weeks of
formalizer time plus seven independent reviews. U5 and U6 dominate the risk.

Parallelism: U1, U2/U3 and U5 are mutually independent. U4 needs U2 and U3, U6 needs U5, and U7 needs all of
them. An upstream Mathlib η-transformation or S₄ = 0 would remove most of U5 and U6, but there is none at the
pinned revision.

### U1 exact statement

Module `research/candidates/v319-e8-shell-count/V319Frame.lean`. The single import is `ShellFrame`
(formal/modern, sha256 `fb366095…`), which transitively imports `OctavianLattice`, `FrameImage`,
`IntegerFrame` and `LatticeIntegral`. Build it with the V318 dev_compile pattern and `tools/build_proofs.py`
conventions.

```lean
import ShellFrame

namespace DesertOctavian.V319
open scoped BigOperators

/-- Twice the standard E₈ = D₈⁺ coordinates: one common parity and coordinate sum ≡ 0 mod 4. -/
def E8Frame (D : VecZ) : Prop := (∀ i, D i % 2 = D 0 % 2) ∧ (∑ i, D i) % 4 = 0

theorem frameAdmissible_iff_E8Frame (D : VecZ) : V171.FrameAdmissible D ↔ E8Frame D

theorem shell_card_eq_frame_ncard (n : ℕ) :
    (shell n).card = Set.ncard {D : VecZ | E8Frame D ∧ ∑ i, D i ^ 2 = 8 * (n : ℤ)}

theorem shell_card_zero : (shell 0).card = 1

end DesertOctavian.V319
```

Acceptance: no `sorry`, axiom or `native_decide`, and default limits. Every constant must audit to
{propext, Classical.choice, Quot.sound}. The statement stays over the actual `shell`, `FrameAdmissible` and
`normZ`, with no replacement lattice.

## Evidence index

- `check_shells.py`, `evidence/check_shells_n5.log`: exact n ≤ 5 shell counts (discovery).
- `probe/V319Probe.lean`, `evidence/probe3.log`: Mathlib name and type resolution. The compute token is in
  the log. It ran via `rh_collab.py run --task v319-e8-shell-count-scope` in Docker with `--network none`,
  output under `.build/v319-e8-shell-count/probe3/`.
- Earlier probes `.build/v319-e8-shell-count/probe1`, `probe2` exited 1 on namespace guesses for
  `qExpansion_coeff_unique` and `qExpansion_eq_zero_iff`. Both are root-namespace lemmas, corrected in probe3.
