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
| **`euclidClip_not_horth_167`** | `RicciClip`'s level-167 flow `x ↦ x − dt H₁₆₇ x` (Euclidean, photon `1/wᵢ`) sends `2e₀ − e₁` to `0` for every `dt` in its window, while `level167.B (2e₀ − e₁) level167.H = 83` |

## Reading

- The level-167 clip of `Vendor/Nov01/RicciBrandt/RicciClip.lean` (`flow_clips_to_photon_167`) cannot be fed to `horth` as it is:
  its flow is self-adjoint for the Euclidean product, so its photon-free part is `∑ xᵢ/wᵢ = 0`; `level167`'s photon-orthogonal
  part is `∑ xᵢ = 0` (`BH_mass_right`). `euclidClip_not_horth_167` is a vector on which they differ.
- The flow that meets `horth` is the level's own Hecke Laplacian, `3 − B₂ᵀ` at 167. By hand, not in Lean: `M167R = 3D − BD =
  D(3 − B₂ᵀ)` (Eichler symmetry `BD = DBᵀ`), so it is `RicciClip`'s operator with the weights `D` divided out; same kernel
  (the photon line), self-adjoint for `B` instead of the Euclidean product.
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
- The limit at every level: that the Hecke flow converges to the `B`-orthogonal photon projection, with rate the gap. It needs
  the gap above, the upper bound `ℓ + 1 + 2√ℓ` (Ramanujan, `ramanujan_of_eichler` / `BrandtCert.ramanujan_abs`), and
  `RicciClip`'s eigenbasis argument in the `W`-weighted product. `horth` does not need it.

Not read for this: the Ricci thesis text, `RicciFlowMassGap.lean`, `Vendor/Whole/Nov12/TowerLimitResidue.lean` beyond its
statements, `RH.EsTower.Wire` (the intake routes to `EichlerCorrespondence`).
