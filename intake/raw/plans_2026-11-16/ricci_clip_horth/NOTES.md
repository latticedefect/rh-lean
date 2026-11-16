# The Ricci-flow clip as `horth`, at every cascade level (2026-11-16)

Tom: "Yes, wire it" (the level-167 clip into `horth` of `RH.Plans.DoorWiden.rh_of_brandt_banach`), "can you look at things for
all levels please", "we have all level math did you serach". One file, `RicciHorth.lean`, namespace `RH.RicciHorth`.
Compile: `lake env lean intake/raw/plans_2026-11-16/ricci_clip_horth/RicciHorth.lean` (output `RicciHorth.out`: no errors, no
warnings; every theorem on `[propext, Classical.choice, Quot.sound]`). Intake only: not built, not in the DAG.

## What is proved

| theorem | statement |
|---|---|
| `B_flowIter_H`, **`B_clip_H`** | at any cascade level, for any `B`-self-adjoint `A` with `A H = 0`: the flow `x ↦ x − dt A x` keeps `B(·, H)`, so the clip `x − flowIter N x` has `B(clip, H) = 0`, for every `dt`, `N`, `x` (no gap, no limit) |
| `heckeLap_selfAdj`, `heckeLap_H`, `B_heckeClip_H` | the Hecke Laplacian `(p + 1) − T p` at a prime of the level is such an `A` (from the level's own `T_selfAdj`, `T_H`) |
| `frickeLap_selfAdj`, `frickeLap_H`, `B_frickeClip_H` | so is the Fricke Laplacian `1 − F`, at every level, including one with no Hecke prime |
| **`rh_of_brandt_banach_clip`**, **`rh_of_brandt_banach_heckeClip`** | doors: `rh_of_brandt_banach` applied to `U = clip X`, `horth` discharged; inputs `hbanach` for the clipped vectors and the vectors `X` |
| `esForm_mass`, `sum_heckeClip_eq_zero` | at the level `LevelData.toCascadeLevel` (EsTower, FillM8), `B x m = (∑ x)(∑ m)`; so the Hecke clip has coordinate sum `0` |
| **`heckeClip_gap`** | at every EsTower level with `EichlerCorrespondence`, every Hecke prime `ℓ`: `(ℓ + 1 − 2√ℓ) ∑ cᵢ²/mᵢ ≤ c · lap c` on the clip `c` (the sealed `lap_gap_of_eichler` applied) |
| **`heckeClip_gap_cert`** | at every certified level (`BrandtCert` good at `q`, `RamCert` good): the same with `ℓ = 2`, `(3 − 2√2)`, no assumption (the sealed `BrandtCert.lap_gap_two` applied); instantiated in the file at `q = 23, 167, 293` |
| **`dIter_tendsto`** (with `sum_dIter`, `dIter_decomp`, `wip_BT_le`, `wip_dLap_le`, `wip_dStep_le`, `wip_dIter_le`) | for weights `m > 0` and a nonnegative `B` with row sums `μ` and `mᵢ Bᵢⱼ = mⱼ Bⱼᵢ`, a gap `0 < g ≤ 2μ` of `μ − Bᵀ` on coordinate-sum-zero vectors in `⟨x, y⟩_W = ∑ xᵢ yᵢ/mᵢ` gives: the flow with `dt = g/(4μ²)` converges from every `x` to `(∑ x/∑ m) · m`; one step multiplies `‖·‖²_W` of the sum-zero part by at most `1 − g²/(4μ²)` (Cauchy–Schwarz `‖Bᵀx‖_W ≤ μ ‖x‖_W` from reversibility; no spectral theorem) |
| `wip_dLap_eq_lap`, `flowIter_heckeLap_eq`, `gap_wip` | `⟨x, (μ − Bᵀ) x⟩_W` is EsTower's `x · lap x`; the cascade-level Hecke flow is this matrix flow; `lap_gap_of_eichler` in this form |
| **`heckeFlow_tendsto_photon`**, `heckeClip_tendsto` | at every EsTower level with `EichlerCorrespondence` and every Hecke prime `ℓ`: the Hecke flow with `dt = (ℓ + 1 − 2√ℓ)/(4(ℓ + 1)²)` converges from every `x` to the photon component `(∑ x/∑ m) · m`, and the clip to the photon-free part `x − (∑ x/∑ m) · m` |
| **`heckeFlow_tendsto_photon_cert`** | the same at every certified level (`ℓ = 2`, `dt = (3 − 2√2)/36`), no assumption; instantiated in the file at `q = 23, 167, 293` |
| `wip_BT_symm`, `sum_BT`, **`form_BT_bound`** | `Bᵀ` is `W`-self-adjoint and keeps sum zero; Ramanujan (`|ν| ≤ b` off the photon) gives `|⟨x, Bᵀx⟩_W| ≤ b ‖x‖²_W` on sum-zero `x`, both sides (the sealed `RH.EsTower.lap_gap` applied to `B` and to `−B`) |
| **`wip_BT_sq_le`** | polarization (with `y = Bᵀx / b`): the form bound gives `‖Bᵀx‖²_W ≤ b² ‖x‖²_W` on sum-zero `x` |
| `wip_dStep_le_ram`, `dIter_tendsto_of_step`, **`ramFlow_tendsto`** | a step `dt ≥ 0` contracts the photon-free part by `ρ = |1 − dt μ| + dt b`; if `ρ < 1` the flow converges to the photon component and `‖flowᴺ x − Px‖²_W ≤ ρ^{2N} ‖x − Px‖²_W` |
| `quarterFlow_tendsto`, **`quarterFlow_tendsto_cert`** | row sums 3 and `b = 2√2`, step `1/4` (the flow of receipt `367`): `ρ = (1 + 2√2)/4 < 1`; at every certified level with no assumption, instantiated at `q = 167` |
| **`ramFlow_tendsto_eichler`** | at every EsTower level with `EichlerCorrespondence` and Hecke prime `ℓ`, step `1/(ℓ + 1)` (one step is `x ↦ Bᵀx/(ℓ + 1)`): `ρ = 2√ℓ/(ℓ + 1) < 1` (`ramanujan_of_eichler`) |
| **`euclidClip_not_horth_167`** | `RicciClip`'s level-167 flow `x ↦ x − dt H₁₆₇ x` (Euclidean, photon `1/wᵢ`) sends `2e₀ − e₁` to `0` for every `dt` in its window, while `level167.B (2e₀ − e₁) level167.H = 83` |

## Reading

- The level-167 clip of `Vendor/Nov01/RicciBrandt/RicciClip.lean` (`flow_clips_to_photon_167`) cannot be fed to `horth` as it is:
  its flow is self-adjoint for the Euclidean product, so its photon-free part is `∑ xᵢ/wᵢ = 0`; `level167`'s photon-orthogonal
  part is `∑ xᵢ = 0` (`BH_mass_right`). `euclidClip_not_horth_167` is a vector on which they differ. The thesis made the
  same remark (`thesis_rh/L_AUTOMORPHIC_BRIDGE_2026-09-20.md`, "Photon separation by the metric-corrected flow"; receipt
  `thesis_rh/sage/_out/366_ricci_hopf_photon_projector_167.json`: Euclidean projector entry `9/481` against the
  Eichler-normalized `3/83`, `projectors_differ = True`); the theorem here is that remark checked in Lean.
- The flow that meets `horth` is the level's own Hecke Laplacian, `3 − B₂ᵀ` at 167. By hand, not in Lean: `M167R = 3D − BD =
  D(3 − B₂ᵀ)` (Eichler symmetry `BD = DBᵀ`), so it is `RicciClip`'s operator with the weights `D` divided out; same kernel
  (the photon line), self-adjoint for `B` instead of the Euclidean product. The thesis's normalized generator `3I − S_P`,
  `S_P = D^{−1/2} B₂ D^{1/2}`, is this flow in Eichler-normalized coordinates, and its photon complement is what the thesis
  calls the Hopf-horizontal projector (`POLYA_GAP_AFTER_INVOLUTION_2026-09-20.md`). Receipt
  `367_all_prime_photon_hopf_flow_census.json` checked numerically, at the 166 primes `5 ≤ P < 1000`, that step `1/4`
  converges to the photon projector (row sum 3, reversibility, connectivity). `B_heckeClip_H` is the orthogonality in Lean at
  every level; `heckeFlow_tendsto_photon_cert` is the convergence in Lean at the 58 certified levels, with no assumption
  (`heckeClip_gap_cert` the gap on the clip there). At `q = 167` its limit is the projection that pairs to zero with the
  mass vector, the thesis's Eichler-normalized projector (`3/83`), not `RicciClip`'s Euclidean one (`9/481`).
- Levels in the record: `level167` (`primes = {2}`), every `LevelData.toCascadeLevel` (EsTower; `ℓ₀ ∈ primes`), FillM8's
  `cascadeLevel`/`normLevel` at every certified `q` (`primes = {2}`; `N23`, `N67`, `N107`, `N167`, `N501`, `C167`, `T835`),
  their `rescale`/`scaleForm`, and `trivLevel` (no Hecke prime; the Fricke clip applies). The Hecke clip meets `horth` at every
  one with a Hecke prime. Both certificates are proved good at all 58 primes `11 ≤ q ≤ 293` (`Vendor/Nov03/FillM8.lean`), so the
  gap on the clip holds there with no assumption; at a general EsTower level it rests on `EichlerCorrespondence`, which no frozen
  statement concludes.
- What the clip removes: the photon is the Hecke eigenvector whose `L`-series is `ζ(s)ζ(s − 1)(1 − q^{1−s})` (sealed
  `RH.CascadeBridge.photon_carries_zeta`). The clipped vectors are cusp vectors, whose eigenvector `L`-series are newforms'
  `L(f)`; `dag/STATE.md` records four runs where Grams of Hecke translates gave values of `L`, not its zeros. Those were linear,
  Hecke-compatible maps; the door's `X` is free.

## What is not proved

- `hbanach` for clipped vectors, at any level, for any `X`. With `U` unconstrained, `DoorWiden`'s
  `brandt_banach_hyps_of_widen_core` shows the door's hypotheses equivalent to `widen_core` (on `trivLevel`); the same for the
  clip door is not proved here.
- Receipt `367`'s flow at all 166 primes `5 ≤ P < 1000`: in Lean only at the 58 certified levels `11 ≤ q ≤ 293` (no
  assumption) and at levels given `EichlerCorrespondence`. The rate `(1 + 2√2)/4` is the worst case over spectra allowed by
  Ramanujan; the actual rate at a level is set by its largest cusp eigenvalue, not computed here.

Not read for this: the Ricci thesis text, `RicciFlowMassGap.lean`, `Vendor/Whole/Nov12/TowerLimitResidue.lean` beyond its
statements, `RH.EsTower.Wire` (the intake routes to `EichlerCorrespondence`).

## Sealed (2026-11-16, Tom: "updaet the dag as well")

One pass for the route, `scripts/seal_whole.py seal RicciHorth` (`Vendor/Whole/Nov16/RicciHorth.lean`): the file with its
doors `rh_of_brandt_banach_clip` and `rh_of_brandt_banach_heckeClip` (onto the sealed `RH.Plans.DoorWiden.rh_of_brandt_banach`),
everything it imports already in the build. `lake build Vendor` passes; the axiom check reads 124 whole-file modules, 2,391
theorems, none outside the standard axioms; `statements.lock` regenerated; ledger and backlog rows written. The route's open
input is `hbanach` for the clipped vectors. `plans_2026-11-16/hopf_e8/` is not sealed: no door applies it.
