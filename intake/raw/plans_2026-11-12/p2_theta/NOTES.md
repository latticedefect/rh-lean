# P2, the theta chain: the thesis files compiled at the pin (intake, not built by `lake build`)

Plan `dag/plans/2026-11-10_wire_routes.md` item 3: "The P2 files: compiled at the pin, their gaps stated as open inputs, doors
onto the Lee–Yang route." `dag/STATE.md` §4 row "P2, the theta chain (thesis)". Each file was read end to end, copied from the
rh-lean intake copy of the thesis tree, and compiled at **our pin** (Lean v4.33.1 / Mathlib `0df444a3`). Statements are
verbatim. Only imports, namespaces and three proof sites broken by version drift were changed (listed below). `P2Door.lean`
(rh-lean's own) states the five gaps as Lean propositions and wires the doors; see "The five gaps and the doors".

## Sources (read-only, not edited)
`intake/raw/thesis_rh/lean_rh_final/` at rh-lean commit `14f779d0` (2026-10-25, the commit that last touched every file below;
the thesis's Lean v4.28.0 tree). sha256 prefixes of the sources:

| file here | source (`intake/raw/thesis_rh/lean_rh_final/…`) | lines | sha256 (16) |
|---|---|---|---|
| `ZetaThetaBridge.lean` | `RiemannHypothesis/ZetaThetaBridge.lean` | 38 | `d84b74b4992d3c65` |
| `PrimonGasLeeYang.lean` | `RiemannHypothesis/PrimonGasLeeYang.lean` | 79 | `7feed468681ac8ec` |
| `ConnesChainAHurwitz.lean` | `RiemannHypothesis/ConnesChainA.lean`, lines 46, 61–71, 99 only (a cut) | 99 | `02903ea82dcabeb6` |
| `HurwitzZeros.lean` | `RiemannHypothesis/HurwitzZeros.lean` | 212 | `a6a3faebe82faf60` |
| `LeeYangBridge.lean` | `RiemannHypothesis/LeeYangBridge.lean` | 232 | `7d47e029ae6777f6` |
| `LaguerrePolya.lean` | `RHClose/LaguerrePolya.lean` | 106 | `61709ab1570c9592` |
| `ThetaLeeYang.lean` | `RiemannHypothesis/ThetaLeeYang.lean` | 313 | `cc62089741d92548` |
| `ThetaZerosLattice.lean` | `RHClose/ThetaZerosLattice.lean` | 1124 | `0b7b5d31bbb9c343` |
| `Oscillator.lean` | `RiemannHypothesis/Oscillator.lean` | 223 | `b66fa3476d4279a0` |
| `PolyaCasimir.lean` | `RHClose/PolyaCasimir.lean` | 148 | `5f2cda6b3505f1d9` |
| `ThetaKernelTransform.lean` | `RHClose/ThetaKernelTransform.lean` | 245 | `593df3227035c897` |
| `ThetaBridge.lean` | `RHClose/ThetaBridge.lean` | 162 | `5be5ed2040da7644` |

`HurwitzZeros`, `Oscillator` and the `ConnesChainA` cut are not on the plan's list; they are what `LeeYangBridge`/`LaguerrePolya`
and `PolyaCasimir` import. The plan's "the `Polya*` files" beyond `PolyaCasimir` are not ported (see "Not ported").

## Layout and compile
* Flat: module `X` = file `X.lean`, root this folder. `build.sh X` compiles one file into `.lake/intake_build_p2/` (olean, ilean)
  and writes `X.out`; `test.sh X` compiles without an olean (used for `Axioms.lean`, `P2Door.lean`). One Lean process at a time,
  in dependency order: `ConnesChainAHurwitz, ZetaThetaBridge, PrimonGasLeeYang, HurwitzZeros, LeeYangBridge, LaguerrePolya,
  Oscillator, PolyaCasimir, ThetaKernelTransform, ThetaLeeYang, ThetaZerosLattice, ThetaBridge`.
* The namespace map of the sealing pipeline (`scripts/pipeline/vendor.py`, units 24/35): `RiemannHypothesis` → `RH.Thesis`,
  `RHClose` → `RH.Thesis`, `ClassicalRH.LeeYang` → `RH.Ruelle`, applied to every identifier and `namespace`/`open` line (not to
  file paths in docstrings). The thesis's `RiemannHypothesis.PolyaKernel` content used here (`psi`, `psiD1`, `psiD2`,
  `hasDerivAt_psi`, `hasDerivAt_psiD1`, `phi_eq_psiD`, `jacobiTheta_I_mul_eq`, and `ExplicitFormulaWindows.mellinWindow`) is
  the vendored `RH.Thesis.Polya.HZero` of `Vendor/Nov01/Polya.lean` (same statements and bodies, checked side by side), and
  `PolyaKernel.Phi` is the sealed `RH.Thesis.Polya.Phi`; the `open` lines name those namespaces.
* Imports, thesis → here:
  - `RiemannHypothesis.Zeros` → `Definitions.Def_RH_Thesis_Zeros` (sealed `RH.Thesis.IsNontrivialZero`, `RH.Thesis.RiemannHypothesis`).
  - `RiemannHypothesis.Xi` → `Definitions.Def_RH_Thesis_Xi` (ThetaLeeYang), or `Vendor.Nov01.Xi` + `Theorems.Thm_RH_Thesis_Xi_xi_zero_iff`
    + `Theorems.Thm_RH_Thesis_Xi_xi_differentiable` (LeeYangBridge: `xi`, `xi_zero`, `xi_zero_iff`, `xi_differentiable`).
  - `ClassicalRH.LeeYang.Brandt167` → the sealed `Theorems.Thm_RH_Ruelle_{Brandt167_isingZ_diag_eq_sum, Brandt167_isingZ_diag_self_inversive,
    NSpinFull_ruelle_core, Proof_zeros_on_unit_circle}` (the thesis's `ruelle_core` carried a `sorry`; the sealed one is proved).
  - `RiemannHypothesis.ConnesChainA` → `ConnesChainAHurwitz` (the one definition `HurwitzOnLine`; the thesis module's closure has
    `axiom`s and `sorry`s, none used by HurwitzZeros).
  - `RiemannHypothesis.WeilForm` (Oscillator) → WeilForm's own Mathlib imports (`Gamma.Digamma`, `ArithmeticFunction.VonMangoldt`,
    `Measure.Lebesgue.Integral`) + `Definitions.Def_RH_Thesis_Zeros`; Oscillator uses nothing from WeilForm's declarations.
  - `RiemannHypothesis.PolyaKernelSchwartz`, `RiemannHypothesis.PolyaTransform` → `Vendor.Nov01.Polya`.
  - `RHClose.ArchDominance` (ThetaBridge) → `Vendor.Nov01.Polya` + `SpherePacking.ModularForms.DimensionFormulas`
    (`weight_eight_one_dimensional`, which the thesis reached through ArchDominance's closure).
  - thesis modules ported here → their module name here.
* SpherePacking: `ThetaLeeYang`, `ThetaZerosLattice` (through `theta_half_periods`, i.e. θ(0;τ) ≠ 0 from `H₃_ne_zero`) and
  `ThetaBridge` import the Math Inc Sphere-Packing corpus. Its 50 modules needed here are compiled by `build_sp.sh` from the pin
  port `intake/raw/plans_2026-11-02/sphere_packing_mathinc/port` (commit `2a2ac184`, not edited, the same corpus the thesis
  vendors), in the order `sp_order.txt`, with that port's options; result `sp_build.log` (50/50 ok; its last 10 lines, the
  `DimensionFormulas` closure added for ThetaBridge, are from the resumed run `build_sp.sh SpherePacking.ForMathlib.BackportLevelOne`). **Finding:** 9 of the port's
  files do not compile as committed at the pin: the port changed every `open ModularForm` to `open ModularForm hiding E₄ E₆`, and
  in a module that does not import Mathlib's `ModularForm.E₄` that line fails (`Unknown constant ModularForm.E₄`) and leaves the
  namespace unopened. `build_sp.sh` compiles such a module from a copy under `.lake/intake_build_p2/src/` with that line put back
  to `open ModularForm` (nothing to hide there, so the same names are opened). Modules: `ForMathlib.SlashActions`,
  `ModularForms.SlashActionAuxil`, `QExpansionLemmas.LimitsAtInfinity`, `IsCuspForm`, `QExpansionLemmas.QExpansionAlgebra`,
  `DimGenCongLevels.{Basic, AuxLemmas, FiniteDimensional, NormTransfer}`.

## Fixes for the pin (old → new, one per site)
`convert` now leaves instance-path goals open (`Real.instAddCommGroup = Real.normedCommRing.toAddCommGroup`); `convert!` (the form
the Sphere-Packing port uses for the same drift) closes them by unification:
- `PolyaCasimir.lean:83`: `convert h using 1` → `convert! h using 1`
- `PolyaCasimir.lean:93`: `convert h using 1` → `convert! h using 1`
- `ThetaKernelTransform.lean:203`: `convert h1 using 2 with n` → `convert! h1 using 2 with n`

The other ten modules compiled with no proof change.

## Compile results (each `.out` is Lean's output)
| module | result | output |
|---|---|---|
| ConnesChainAHurwitz, ZetaThetaBridge, PrimonGasLeeYang, HurwitzZeros, LeeYangBridge, LaguerrePolya, Oscillator, PolyaCasimir, ThetaKernelTransform, ThetaLeeYang, ThetaBridge | 0 errors | empty |
| ThetaZerosLattice | 0 errors | 12 linter and deprecation warnings (`finset_prod` → `finsetProd`, `Set.mem_setOf_eq`, `push_neg`, `simpa`, two unused names) |

`Axioms.lean` (`test.sh Axioms`, output `Axioms.out`) prints `[propext, Classical.choice, Quot.sound]` for all 28 theorems it
names, among them `ThetaZerosLattice.thetaZerosLattice_holds`, `theta_zeros_re_half_unconditional`, `two_polya_eq_casimir_theta`,
`xi_eq_casimir_symbol_mul_mellinWindow_thetaKernel`, `LeeYangBridge.rh_of_leeYangRepresentation`, `LaguerrePolya.rh_of_realRootedApprox`.
No file here contains `sorry`, `axiom`, `native_decide` or `#eval`.

**`LeeYangRepresentation` is unsatisfiable.** The thesis's own `RHClose/TypedDoorUnsatisfiable.lean` proves
`¬ LeeYangRepresentation` (the uncentered "typed" door: the phase `e^{iθ_k t}` forces `θ_k → 0`, then `Ξ` would be constant on
`ℝ`); the sealed `RH.ConnectRuelle.wZ` is the centered form for that reason (its docstring). So `rh_of_leeYangRepresentation`
compiles with standard axioms but its hypothesis is false; it is not an attack point. That file is not ported here.

## Not ported
The plan's "the `Polya*` files" other than `PolyaCasimir` (23 files in `RHClose/`: `PolyaMixedCutoff`, `PolyaPrimeEnergyLimit`,
`PolyaWeightedIdentity`, `PolyaProbability`, …) are the prime-side energy-limit program (P1, the gap list's G5 side), not the
theta chain. Their thesis import closures (counted from the import lines) run to 28–346 thesis modules (21–98 thousand lines;
`PolyaMixedCutoff` 317, `PolyaProbability` 346, `PolyaMovingPrime` 33) and contain modules with `sorry` (`ExplicitFormula`,
`KnifeConstruction`, `TowerLimitClosed`, `PrimeNumberTheoremAnd.Wiener`, …). Three are Mathlib-only (`PolyaMovingIntegral`,
`PolyaMovingWeight`, `PolyaKernelComparisonObstruction`, 123–201 lines) and are not on the doors' path either; not ported.

## The five gaps and the doors (`P2Door.lean`, `test.sh P2Door`, output `P2Door.out`)

"The five gaps" are G1–G5 of the thesis's `intake/raw/thesis_rh/RH_THEORY_2026-09-03.md` §4 (the plan's "(1 gap)", "(3)" beside
the file names appear to be the inventory's `copies` column, not gaps: none of the ported files contains a `sorry`). G1 and G4 were
proved later in the thesis tree (`PolyaCasimir`, `ThetaKernelTransform`; `ThetaZerosLattice`) and hold here at the pin; G2, G3, G5
are stated as hypotheses. The approximants are the objects of the registered compute run `compute/receipts/2026-11-12_sampled_polya`
(proposal 81a20398; not run when this was written): Pólya's kernel sampled at `u_k = σ(k − N/2)`, `k = 0 … N`.

Objects (namespace `RH.P2Theta`; `Phi` = sealed `RH.Thesis.Polya.Phi`):

```lean
def samplePt (N : ℕ) (σ : ℝ) (k : ℕ) : ℝ := σ * ((k : ℝ) - (N : ℝ) / 2)
def sampledPoly (N : ℕ) (σ : ℝ) (w : ℂ) : ℂ :=
  ∑ k ∈ Finset.range (N + 1), (Phi (samplePt N σ k) : ℂ) * w ^ k
def thetaMix (N : ℕ) (σ : ℝ) (t : ℂ) : ℂ :=
  (σ : ℂ) * ∑ k ∈ Finset.range (N + 1), (Phi (samplePt N σ k) : ℂ) * Complex.exp (I * (samplePt N σ k : ℂ) * t)
```

The five gaps, verbatim:

```lean
def G1 : Prop :=
  (∀ u : ℝ, 0 < RH.Thesis.thetaKernel u) ∧
  (∀ u : ℝ, 2 * Phi u =
    -(1 / 2) * (-(deriv (deriv RH.Thesis.thetaKernel)) u + (1 / 4) * RH.Thesis.thetaKernel u)) ∧
  (∀ ρ : ℂ, 1 < ρ.re →
    RH.Thesis.Xi.xi ρ = ρ * (ρ - 1) / 2 * RH.Thesis.Polya.HZero.mellinWindow RH.Thesis.thetaKernel ρ)

def G2 (N : ℕ → ℕ) (σ : ℕ → ℝ) : Prop :=
  ∀ k (w : ℂ), sampledPoly (N k) (σ k) w = 0 → ‖w‖ = 1

def G2Ferro (N : ℕ → ℕ) (σ : ℕ → ℝ) : Prop :=
  ∀ k, ∃ (J : Fin (N k) → Fin (N k) → ℝ) (β : ℝ) (c : ℂ),
    0 < β ∧ (∀ i j, 0 ≤ J i j) ∧ (∀ i j, J i j = J j i) ∧ c ≠ 0 ∧
      ∀ w : ℂ, sampledPoly (N k) (σ k) w = c * RH.Ruelle.Brandt167.isingZ_diag (N k) J β w

def G3 (N : ℕ → ℕ) (σ : ℕ → ℝ) : Prop :=
  TendstoLocallyUniformly (fun k t => thetaMix (N k) (σ k) t)
    (fun t => (1 / 2 : ℂ) * RH.ConnectLeeYang.xiLine t) atTop

def G4 : Prop := RH.Thesis.ThetaLeeYang.ThetaZerosLattice

def G5 (N : ℕ → ℕ) (σ : ℕ → ℝ) : Prop :=
  ∀ x : ℝ, 1 < x → ∀ g : ℝ → ℝ, RH.Thesis.IsWindow x g →
    Tendsto (fun k => ∑' t : ℂ, ((MeromorphicOn.divisor (thetaMix (N k) (σ k)) Set.univ t : ℤ) : ℝ) *
        ((RH.Thesis.Polya.HZero.mellinWindow g (1 / 2 + t * I)) ^ 2).re)
      atTop (𝓝 (RH.Thesis.weilForm x g))
```

| gap (RH_THEORY §4) | Lean | status in Lean here |
|---|---|---|
| G1 the Casimir identity in the kernel | `G1` | `g1_holds : G1` (the gap list's third name, `xi_zero_iff_thetaKernel_transform_zero`, exists nowhere in the tree; the transform identity holds on `Re ρ > 1`, where `∫ K e^{(ρ−½)w}` converges, since `K(u) ~ e^{−u/2}` as `u → −∞`) |
| G2 which finite mixtures are real-rooted | `G2` (all roots of `Q_{N_k,σ_k}` on `‖w‖ = 1`; = the run's HR), `G2Ferro` (each `Q` is `c·Z_J`, a ferromagnet; = the run's HF) | open; `g2_of_g2Ferro : G2Ferro N σ → G2 N σ` (Lee–Yang: sealed `ruelle_core`, `zeros_on_unit_circle`, `isingZ_diag_self_inversive`) |
| G3 the representation itself | `G3` (`F_{N_k,σ_k} → ½Ξ` locally uniformly) | open |
| G4 the triple-product converse | `G4` | `g4_holds : G4` (`ThetaZerosLattice.thetaZerosLattice_holds`) |
| G5 tail control for the prime-side shadow | `G5` (the approximants' zero sums `Σ_t m_t Re M_g(½+it)²` → `W_x(g)` for every window) | open |

Statements proved in `P2Door.lean` (all print `[propext, Classical.choice, Quot.sound]`, `P2Door.out`):

| theorem | statement (short) |
|---|---|
| `thetaMix_eq` | `F_{N,σ}(t) = σ e^{−iσNt/2} Q_{N,σ}(e^{iσt})` |
| `thetaMix_differentiable` | `F_{N,σ}` entire |
| `thetaMix_zeros_real` | `σ ≠ 0`, roots of `Q_{N,σ}` on the circle ⇒ every zero of `F_{N,σ}` real |
| `phi_eq_casimir`, `sampledPoly_eq_casimir` | `Φ = (K'' − ¼K)/4`; `Q`'s coefficients are the Casimir of the positive kernel `K` at the samples (G1 applied) |
| `phi_eq_thetaChain` | `Φ(u) = 3τ^{5/4}ψ'(τ) + 2τ^{9/4}ψ''(τ)`, `θ(iτ) = 1 + 2ψ(τ)`, `τ = e^{2u}` |
| `thetaChain_leeYang` | for `τ > 0`, every zero of `θ(·; iτ)` has `Re ∈ ½ + ℤ` (G4 applied) |
| `g1_holds`, `g4_holds`, `g2_of_g2Ferro` | above |
| **`riemannHypothesis_of_G2_G3`** | `(∀ k, σ k ≠ 0) → G2 N σ → G3 N σ → RiemannHypothesis`, through sealed `RH.ConnectLeeYang.rh_of_deBruijn_sequence` (`c = ½`) |
| `xiIsLeeYangLimit_of_G2Ferro_G3` | `(∀ k, 0 < σ k) → G2Ferro N σ → G3 N σ → RH.ConnectRuelle.XiIsLeeYangLimit` (`ω = 1`, `c_k = 2σ_k c_k`) |
| **`riemannHypothesis_of_G2Ferro_G3`** | the same `→ RiemannHypothesis`, through sealed `RH.ConnectRuelle.rh_of_xiIsLeeYangLimit` |
| `mellinWindow_sq_re_nonneg` | `g` even, `t` real ⇒ `0 ≤ Re M_g(½ + it)²` |
| `stability_of_G2_G5` | `(∀ k, σ k ≠ 0) → G2 N σ → G5 N σ → RH.Thesis.StabilityHypothesis` |
| **`riemannHypothesis_of_G2_G5`** | the same `→ RiemannHypothesis`, through sealed `RH.Thesis.TheSwing.stability_iff_rh`, `RH.Connections.thesisRH_iff_rh` |
| `xi_line_eq_xiLine` | the ported `RH.Thesis.LeeYangBridge.Xi_line` is the sealed `RH.ConnectLeeYang.xiLine` (`rfl`) |

Axiom lines (`P2Door.out`), each `[propext, Classical.choice, Quot.sound]`: `g1_holds`, `g4_holds`, `thetaChain_leeYang`,
`g2_of_g2Ferro`, `sampledPoly_eq_casimir`, `phi_eq_thetaChain`, `riemannHypothesis_of_G2_G3`, `xiIsLeeYangLimit_of_G2Ferro_G3`,
`riemannHypothesis_of_G2Ferro_G3`, `stability_of_G2_G5`, `riemannHypothesis_of_G2_G5`.

What the Lean does not say (reading, not checked): G3 is a Riemann-sum statement about `∫_ℝ Φ(u) e^{iut} du = ½Ξ(t)` (sealed
`RH.Hardy.PhiHat_eq_xiLine` for real `t`), so it is expected for schedules with `σ_k → 0` and `N_k σ_k → ∞`; it is not proved
here. G2 at such schedules is the open input (the run's HR asks it at `L = σN/2 = 1.5, 1.75`, `N = 192, 256`). `G2Ferro` forces
`a_k = Φ(u_k)/Φ(u_0) ≤ C(N, k)` (weights `≤ 1`), as G2 does (the proposal's "Expected before the run"), so wide windows need large
`N`. G5 needs the far zeros of `F_k` (about `N_kσ_k/2π` per unit length, against `Ξ`'s logarithmic density) to carry vanishing
weight; it depends on the schedule. Nothing here decides which schedule, if any, satisfies G2 ∧ G3.

Not built: the gap list's other G2 family, the `N`-term truncations `Φ_N` and the transforms `∫_{u>0} Φ_N(u) cos(zu) du` (a door
through `rh_of_deBruijn_sequence` would need their differentiability in `z`, a parametric-integral proof like the vendored
`H_differentiable'`).
