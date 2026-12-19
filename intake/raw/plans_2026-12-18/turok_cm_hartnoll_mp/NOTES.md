# turok_cm_hartnoll_mp: what joins Turok, the CM corners, Hartnoll and Myers–Perry in the Lean (2026-12-18)

Tom, 2026-12-18: "can you look at the neils turok and CM corner and hartnold and meyers perry work and our rh-lean we've
made some connections".

A reading of what is already in the tree, read off the Lean, and the Myers–Perry paper Tom put in `docs/`
(`docs/1702.01755v2.pdf`, untracked, left where it is). Then, on Tom's "that's fine proof it and prove the black holes",
the joins and the black holes proved as one module (next section). No receipt.

## The Lean

In the tree, not here: `Vendor/Whole/Dec18/TurokCmHartnollMp/HeckeHoles.lean`, module
`Vendor.Whole.Dec18.TurokCmHartnollMp.HeckeHoles`, namespace `RH.HeckeHoles`, in `Vendor.lean`. It imports
`RH.CMCorners` (and through it `RH.FabricEntropy`), `RH.HorizonFreeEnergy` and `RH.KerrComplexTime`. Pin: rh-lean's
(Lean v4.33.1, Mathlib `0df444a`). Built with `lake build Vendor.Whole.Dec18.TurokCmHartnollMp.HeckeHoles`; `Axioms.lean`
here prints the axioms of its 23 theorems into `axioms.out`: every one is `[propext, Classical.choice, Quot.sound]`, no
`sorry`. The quick test that was in `scratch/turok_attractor.lean` is now §5 of the module and the scratch file is gone.

| Theorem | Statement |
|---|---|
| `quad_no_root_iff`, `quad_two_roots_iff`, `quad_double_root_iff` | `x² − λx + q` has no real root, two distinct real roots, one double root exactly as `λ² < 4q`, `> 4q`, `= 4q` |
| `kerrDelta_hole`, `kerrDelta_hole_eq_zero_iff` | `kerrDelta M a r = r² − 2Mr + a²`; at `M = λ/4`, `a = √q/2` it is `((2r)² − λ(2r) + q)/4`: `r` is a horizon iff `2r` is a Frobenius root |
| `hole_no_horizon_iff`, `hole_two_horizons_iff`, `hole_extremal_iff` | **the trichotomy**: the hole of `λ` has no real horizon, two, or one double (`Δ = (r − r₀)²`) exactly as `λ² < 4q`, `> 4q`, `= 4q` |
| `kerrDelta_rp_rm_hole` | the record's `RH.KerrComplexTime.rp`, `rm` of the hole are zeros of `kerrDelta` when `4q ≤ λ²` |
| `tempered_overExtremal` | `λ = 2√q cos θ`, `sin θ ≠ 0`, `q > 0`: `λ² < 4q`, so no real horizon |
| `tempered_horizon` | `θ ∈ [0, π]`: `r = √q e^{iθ}/2` solves the horizon equation of `λ = 2√q cos θ`, and `‖r‖ = √q/2 = a` (from `attractor_polar`, `complex_horizon`) |
| `edge_extremal`, `photon_hole` | at `λ = 2√q`, `Δ = (r − √q/2)²`; at `λ = q + 1` the horizons are `q/2`, `1/2`, extremal iff `q = 1` |
| `mp4_horizon_iff` | `D = 4`: `r² + a² − μr = kerrDelta (μ/2) a r`; for `μ > 0` a positive root iff `4a² ≤ μ²` |
| `mp5one_horizon_iff` | `D = 5`, one spin: `r² + a² − μ` has a positive root iff `a² < μ` |
| `mpHigh_exists_unique` | **`D = n + 5 ≥ 6`, one spin, `μ > 0`, every `a`: exactly one `r > 0` with `r² + a² − μ/rⁿ = 0`** (existence by the intermediate value theorem; uniqueness is `myersPerry_at_most_one_horizon`) |
| `mp5_tempered_iff` | `D = 5`, two spins: `mp5` has no real root iff `(μ − a² − b²)² < 4(ab)²` iff `(abs a − abs b)² < μ < (abs a + abs b)²` |
| `turokX_attractor_unit` | `A² ≤ 4`: `turokX (attractor A 1) = A + 2` |
| `turok_j_zero_corner` | `turokX (attractor 1 1) = 3`, `jTurok 3 = 0`, half the attractor solves the horizon equation of `M = ¼`, `a = ½`, and `M² < a²` |
| `turok_j1728_corner` | `turokX (attractor 0 1) = 2`, `jTurok 2 = 128`, `jTurok (turokX (−1)) = 1728` |
| `eichler_term_overExtremal` | `s² < 4n`: half the attractor of `(s, n)` solves the horizon equation of `M = s/4`, `a = √n/2`, and `M² < a²` |
| `gas_below_small_hole` | `d > 2`, `q = degree d`, `λ > 0`, `4q ≤ λ²`, `ρ ≥ 0`: the gas of `(frobA, frobB)` is summable iff `ρ < 1/frobAlpha`, `hecke d (1/frobAlpha) = λ`, and `1/frobAlpha ≤ 1/√q` (joins `FabricEntropy.frobA` to `HorizonFreeEnergy.frobAlpha` through `frobA_eq_temps`) |
| `igata_past_ring_onset` | `μ > 0`, `a³ ≥ (15√(2√10 − 5)/4)μ` ⟹ `a³ > 1.572³ μ` |

The record's six-dimensional orbit entries (`LIVE_PROOF.md`, `mp_orbital_235` and `_v2`; `dag/STATE.md`, the orbit
line) now carry the ultraspinning caveat, corrected in place.

The Chapter 4 reading (thesis_final, the Hartnoll and Turok work, against the Lean) is `CH4_READING.md`.

## Proved after the reading (Tom: "Prove it all", "wire this all up it should all fit")

Five more modules in `Vendor/Whole/Dec18/TurokCmHartnollMp/`, all in `Vendor.lean`, each built as its own target;
`Axioms.lean` here prints the axioms of all six modules' 94 theorems into `axioms.out`: all standard, no `sorry`.

| Module | What it proves |
|---|---|
| `Vesica` (`RH.Vesica`, 17) | `vesica_iff`: `m² − m + 1 = 0 ↔ ‖m‖ = 1 ∧ ‖m − 1‖ = 1`; `σHalf_circle`, `σHalf_σUnit`, `rot_cube`, `rot_fixed_iff`: the wall reflections compose to `τ ↦ 1 − 1/τ`, of order 3, fixed exactly at the roots of `τ² − τ + 1`; Hartnoll–Yang's `β₁, β₂, β₃` (their eq. 3 up to `s = e^τ/√2`): `β₁_eq_β₂_iff` (`x = ½`), `β₂_eq_β₃_iff` (`x² + y² = 1`), `β₁_eq_zero_iff` (`x = 0`), `isotropic_iff` (`(½, √3/2)`), `reflect_half` (`β₁ ↔ β₂`), `reflect_unit` (`β₂ ↔ β₃`); `attractor_isotropic`; `jLegendre_anharmonic`, `anharmonic_fixed`, `orbit_1728`, `fixed_j_zero` |
| `BrandtCells` (`RH.BrandtCells`, 17) | `cm_cells`, `cm_fingerprints` (cells 0, 11, 12, 14 by loops and mass, `tr B = 4`); `ward`, `mass_left`; `golden_action`, `golden_support`, `golden_eigen`, `goldVec_cm` (the golden pair lives on 4, 6, 7, 8 and vanishes on every CM cell); `frob_cm`; `Hlap_one`, `certL_spec`, `ker_Hsq` (the perfect square `H² = (3 − B)²` has only the constants as kernel, by an integer certificate `L H² = 542322 (83 − 1 massᵀ)`); `golden_frobenius_disc`, `norm_two_iff`, `frobenius_roots`, `cell12_loops` (the `D = −7` cell) |
| `IcosianCorners` (`RH.IcosianCorners`, 8) | `census` (orders 1, 2, 3, 5 mod ±1 on 2, 30, 40, 48 units), `orders_235`, `pow_exact`, `R_imul`, `R_ipow`, `real_orders` (the same in Mathlib's quaternions), `galois_counts` |
| `LegendreLambda` (`RH.LegendreLambda`, 24; proofs filled by an Opus agent from my statements, checked here) | `th2, th3, th4, lam` from `jacobiTheta₂`; `th*_axis`; `jacobi_axis` (the tree's `jacobi_theta_identity`); `jacobi` (Jacobi's identity on ℍ, identity theorem); `th*_add_one`, `th3_inv`, `th2_inv`; `th3_ne_zero`, `th4_ne_zero` (`Im τ ≥ ½`); `lam_inv`, `lam_add_one`; `lam_I` (`λ(i) = ½`), `lam_τ₀` (`λ(e^{iπ/3})² − λ + 1 = 0`), `turok_corner_I`, `turok_corner_τ₀` |
| `CornerSeam` (`RH.CornerSeam`, 5) | the wiring: `corner_j0`, `corner_j1728` (each corner in one statement: λ and Turok's `x`, the vesica, Hartnoll–Yang's isotropy or walls, the CM attractor as twice the complex horizon of an over-extremal hole, `ST` or `S`, the Brandt cell 11 or 0 where the golden sector vanishes); `golden_seam` (the golden pair over-extremal at `q = 2`, zero on the CM cells, discriminant `−7`, `tr(3 − A)² = 27`); `photon_seam` (Ward, `ker H²`, the photon's real horizons); `orders_235` |

**Up the doubling ladder** (Tom: "lets use the lean proof and remember dimesions will change we see intergers to
-gausian intergers, to quat, to octavians"). `LadderSeam` (`RH.LadderSeam`, 9 theorems) works inside the record's 240
unit octavians `Ω` (`RH.Connect.Octavians`, doubled coordinates):
- **The rungs.** `ℤ` is the support `x₀` (dimension 1, 2 units), `ℤ[i]` is `{x₀, x₁}` (dimension 2, 4 units), Hurwitz is
  `x₀` plus the Fano line `{x₁, x₆, x₇}` (dimension 4, 24 units), and the octavians are all of `Ω` (dimension 8,
  240 units). Each rung is inside the next (`ladder_counts`).
- **`unit_quadratic`.** All 240 units satisfy `U² = 2Re(U)·U − 1`, and `2Re U ∈ {±2, 0, ±1}` (`real_parts`).
- **The corner classes.**
  - `i_corners`: `Re U = 0` exactly when `U² = −1`.
  - `rho_corners`: `Re U = ½` exactly when `U² = U − 1`, Turok's `m² − m + 1 = 0`; `Re U = −½` exactly when
    `U² = −U − 1`.
- **`order_of_real_part`.** The order modulo `±1`, read from the actual powers, is 1, 2, 3 for `Re U = ±1, 0, ±½`.
- **`ladder_census`.** The corner copies per rung, as (real units, `i`-type, `ρ`-type):
  - `ℤ`: `(2, 0, 0)`;
  - `ℤ[i]`: `(2, 2, 0)`;
  - Hurwitz: `(2, 6, 16)`;
  - octavians: `(2, 126, 112)`.

  The `i`-corner appears from dimension 2 and the `j = 0` corner from dimension 4.
- **`unit_hole`.** Each non-real unit, with `λ = 2Re U`, is an over-extremal hole at `q = 1`, and the CM attractor of
  `(λ, 1)` solves the same quadratic.
- **`ladder_seam`.** All of the above in one statement, with the seam's corners: the attractors `i` and `τ₀`,
  `λ(i) = ½`, and Turok's `x = 3`.

The side branches with other corner orders are `ℤ[ω]`, all order 3, and the icosians, which add order 5
(`RH.IcosianCorners`).

**Turok's sheet swap** (Tom: "heck/frobius should be the sheet swap turok look at his papers"): `TUROK_READING.md`
(Boyle–Turok's two-sheeted universe read in full, every equation placed) and `SheetSwap` (`RH.SheetSwap`, 21
theorems): the swap is the Frobenius pair on his modulus, a `T₂` edge on his time torus, and the Frobenius swap
on the Brandt cells, odd exactly on the golden plane. `SupersingularJ` (`RH.SupersingularJ`, 13 theorems) makes the
two cited joins theorems: the fifteen supersingular `j`-invariants in `𝔽₁₆₇²`, `Φ₂` splitting by the rows of `B`
(`B = T₂`), and `j ↦ j¹⁶⁷` as the swap (`frobenius_seam`).

**A modular element is a hole** (Tom: "prove the modular element is a hole"). `ModularHole` (`RH.ModularHole`,
14 theorems) shows that every `g` of determinant 1 is the hole `M = tr(g)/4`, `a = ½`:
- `charpoly_hole`, `eigen_iff_horizon`: its eigenvalues are twice the horizons.
- `elliptic_iff`, `parabolic_iff`, `hyperbolic_iff`: elliptic, `|tr| = 2`, hyperbolic are over-extremal, extremal,
  sub-extremal.
- `fixed_point_attractor`: an elliptic element's eigenvalue at its fixed point `z₀` is the CM attractor.
- `S_hole`, `ST_hole`, `T_hole`, `golden_hole`: `S` gives the corner `i`, `ST` the corner `ρ` with eigenvalue
  `τ₀`, `T` the extremal hole, and the golden element the horizons `φ²/2`, `φ⁻²/2`.
- `cayley_hamilton`, `integral_elliptic`: `g² = tr(g)·g − 1`, the ladder's unit equation; integral elliptic
  elements have order 4 or 6.
- `modular_hole`: all of the above in one statement.

**The rung dimensions and the Myers–Perry holes** (Tom: "wire the rung dimensions to the Myers–Perry holes").
`RungHoles` (`RH.RungHoles`, 13 theorems):
- `rung_planes`: the rungs `D = 1, 2, 4, 8` spin in `0, 0, 1, 3` planes.
- `hurwitz_unit_kerr`, `hurwitz_real_extremal`: on the Hurwitz rung (`D = 4`) every non-real unit is an
  over-extremal Kerr hole `μ = Re U`, `a = ½`, and `±1` are extremal.
- `mp8_one_spin`: on the octavian rung (`D = 8`) one spin has exactly one horizon for every spin.
- `mp8_extremal`, `mp8_over`, `mp8_ext`, `mp8_sub`: the three-plane equal-spin cell has the trichotomy at
  `a = √5 r₀`, `μ = 216 r₀⁵`; its horizon function there is `(r − r₀)²` times a positive quartic.
- `rung_holes`: all of the above in one statement.

The units' quadratic `X² − λX + 1` is the `D = 4` horizon function. The `D = 8` cell's is cubic in `r²`, so the
octavian units are not `D = 8` holes the way the Hurwitz units are `D = 4` ones.

**Global holonomy as a family of holes** (Tom: "Build the join"). `GlobalHoles` (`RH.GlobalHoles`, 10 theorems):
- `frob_e8_diagonal`: at a Frobenius at `p ≠ ℓ` the rank-8 representation (`diagCyc ℓ e8Exps`, the tree's proof
  of `GlobalHolonomy rank8`) is `diag(p^e)`, `e ∈ {0, …, 6, 3}`.
- `pairing_dual`, `pairing_product`: the involution `e ↦ 6 − e` pairs the eigenvalues, each pair multiplying to
  `p⁶`.
- `pair_horizons`, `spin_eq`: the four pairs are holes at `q = p⁶`, spin `p³/2`, horizons `p^k/2` and `p^{6−k}/2`.
- `e8Neighbours_eq_pairs`: the global trace `e8Neighbours p` is their sum.
- `pair_sub_extremal`, `centre_extremal`: `k = 0, 1, 2` are sub-extremal, and the photon centre `k = 3` is
  extremal (`2p³ = 2√q`).
- `global_holes`: all of it together with `GlobalHolonomy rank8` and `rotationPlanes 8 = 3`.

Rank 8 carries only the photon, so it has no over-extremal hole.

**Ranks 16, 24, 32** (Tom: "stop giving me that crap it stops are 8, we have 16, 24, and 32"; the earlier "open at
rank 16" here was wrong, said without checking the tree). `LadderHoles` (`RH.LadderHoles`, 14 theorems):
- The photon at every rank has its Galois representation with no hypothesis (`RH.ShtukaFamily.hasGaloisRep_photon`).
- `frob_photon_diagonal`: its Frobenius is `diag(p^e)`.
- `pairing_ranks`: the involution pairs the slots at ranks 16, 24, 32.
- `photonCount_pairs`: the photon count is the sum of the pair traces.
- `pair_sub`, `centre_extremal`, `centres_planes`: the off-centre pairs are sub-extremal and the centre is extremal,
  at `rotationPlanes n` = 7, 11, 15.
- Rank 16's full global holonomy is the tree's `globalHolonomy_rank16`, from the nodes `CLSpectrum` (Chenevier–Lannes)
  and `DeligneDelta`.
- `tau_hole_iff`: the `τ`-holes `τ(p)·pⁱ` at `q = p^{11+2i}` are over-extremal iff `τ(p)² ≤ 4p¹¹`.
- `sq_ne_four_pow_eleven`: they are never extremal.
- `tau_small`, `tau_holes_small`: they are over-extremal at `p = 2, 3, 5, 7, 11`.
- `ladder_holes`: all of the above in one statement.

Rank 24's holonomy beyond the photon is `RH.ShtukaThree.globalHolonomy_iff`. It holds iff each of the 24 eigen-systems
has a Galois representation; this module covers only the photon there.

**Rank 24 beyond the photon** (Tom: "prove the rank 24 holes beyond the photon"). `Rank24Holes`
(`RH.Rank24Holes`, 17 theorems) covers the six non-photon eigen-systems that the tree has as explicit modes
(`RH.Rank24Ladder`):
- `deltaMode_holes`, `sym2Mode_holes`, `ikeda8/6/4/2_holes`: each mode's trace is a sum of hole traces. The modes
  are `Δ₁₁[12]`, `Sym² Δ₁₁ ⊕ [21]`, and those of the cusp forms of weight 16, 18, 20, 22.
- `cusp_hole_iff`, `sq_ne_four_pow_odd`: a cusp hole `a·pⁱ` at `q = p^{w−1+2i}` is over-extremal iff
  `a² ≤ 4p^{w−1}` (Ramanujan for that form), and never extremal.
- `sym2_hole_iff`, `sym2_tau_extremal_iff`: the `Sym²` hole is over-extremal iff `0 < τ(p)² < 4p¹¹`, and
  extremal exactly when `τ(p) = 0`.
- `modes_at_two`, `modes_in_spectrum`: at `p = 2` the six traces are eigenvalues of the genus's 2-neighbour
  matrix, at slots 23, 1, 12, 10, 4, 2.
- `ramanujan_at_two`, `cusp_holes_two`, `sym2_hole_two`: at `p = 2` every cusp hole and the `Sym²` hole are
  over-extremal.
- `rank24_holes`: all of the above in one statement.

The modes at odd `p` are eigenvalues of the genus only under `NiemeierOdd` and Chenevier–Lannes' parameters (cited).
The Galois representations of the weight-16 to 22 forms are Deligne's (cited); there is no node for them in the tree.

**The other 17** (Tom: "prove the other 17 rank 24 holes", then "Do both"). Chenevier–Lannes (arXiv:1409.7616) was
read for this. Theorem E and Table C.5 give the 24 standard parameters with Nebe–Venkov's `λᵢ`. Corollary IX.1.14 gives
the Siegel forms' `τ_{j,k}(2) = 0, −1680, 1344, −240`, and Remark IX.1.15 gives `τ_{j,k}(4) = 409600, −700160, 348160,
4276480`. IX.(1.3) gives their degree-4 Hecke polynomial.

Correction: the 17 do not involve the weight-24 forms, as an earlier version of this note said. `Δ₂₃` has weights `±23/2`, which are not
integers, so it is no block of an `O₂₄` parameter. The 17 are built from `Δ₁₁, Δ₁₅, Δ₁₇, Δ₁₉, Δ₂₁` (all in the tree),
`Sym² Δ₁₁` and four Siegel forms `Δ₁₉,₇, Δ₂₁,₅, Δ₂₁,₉, Δ₂₁,₁₃`. Thirteen use only forms the tree has from Mathlib;
four use one Siegel form each.

`Rank24Params` (`RH.Rank24Params`, 13 theorems):
- `blk`, `psi`: a block `π[d]` with eigenvalue `t` and weight `w` adds `t·pᵉ[d]_p`, `e = 11 − (w + d − 1)/2`. The 24
  parameters are the sums, at every `p`.
- `psi_modes`: seven of them are the photon and the six modes of `RH.Rank24Ladder`.
- `forms_at_two`: `τ(2)` and `a_w(2)` are the `q²`-coefficients of Mathlib's forms.
- `psi_two`, `psi_eigen`, `charpoly_params`: at `p = 2` the 24 parameters are Nebe–Venkov's 24 eigenvalues, in
  order. So the 2-neighbour matrix's characteristic polynomial is `∏ (X − ψᵢ(2))`: the parameters are its whole
  spectrum.
- `blk_holes`, `triv_holes`: every block is a sum of hole traces. `[2m + 1]` is the centre `p¹¹` plus `m`
  sub-extremal pairs.
- `siegel_split`, `pair_over_iff`, `twist_iff`, `siegelOver_of`: a Siegel form's quartic
  `t⁴ − λt³ + μt² − λqt + q²` is the product of two Hecke quadratics, with `a + b = λ` and `ab = μ − 2q`. Both
  holes are over-extremal iff `(4q + ab)² > 4q(a + b)²` and `a² + b² < 8q`.
- `siegel_holes_two`: at `p = 2` all eight Siegel holes are over-extremal. The `a, b` are irrational: the
  discriminants 5013504, 12554496, 15667200, 25272576 are not squares.
- `rank24_params`: all of the above in one statement.

Together with `RH.Rank24Holes`, every non-trivial hole of all 24 eigen-systems at `p = 2` is over-extremal.

`Weight24` (`RH.Weight24`, 26 theorems): the weight-24 pair from Mathlib, with nothing cited except that eigenforms
satisfy the Hecke relation.
- `E4_coeffs`, `E6_coeffs`, `E4sq_coeffs`, `E4cube_coeffs`, `E6sq_coeffs`, `g1_coeffs`, `g2_coeffs`:
  `ΔE₄³ = q + 696q² + 162252q³ + 12831808q⁴` and `ΔE₆² = q − 1032q² + 245196q³ + 10965568q⁴`.
- `eq_of_coeff_one_two`: by Mathlib's Sturm bound, a weight-24 cusp form is fixed by its `a(1)` and `a(2)`.
- `eq_comb`: these two forms span `S₂₄`.
- `coeff_four`: `a(4) = 1080·a(2) + 12080128·a(1)` on all of `S₂₄`.
- `hecke_two_iff`, `eigen_exists`, `eigen_unique`: a normalised form satisfies `a(4) = a(2)² − 2²³` iff
  `a(2) = 540 ± 12√144169`. Both forms exist, and each is fixed by its `a(2)`.
- `no_rational_root`: no rational `a(2)` satisfies the relation, so the Hecke field is `ℚ(√144169)`.
- `holes_two`: both are over-extremal holes at `q = 2²³` (Ramanujan at 2). This follows from `a₊ + a₋ = 1080` and
  `a₊a₋ = −20468736` by `pair_over_iff`.
- `weight24`: all of the above in one statement.

On the ladder `Δ₂₃[2]` (weights `±12, ±11`) fits rank 32, not rank 24.

**The half** (Tom: "24 = n-1/2", "it sthe number of spin axis and there is always a 0.5", "k or d its dimension"). The
`±23/2` above is not a defect: it is the spin axis of 24, `23/2 = 12 − ½ = 11 + ½`. A weight `k` and a dimension `D`
have the same spin axis `(k − 1)/2`, the planes plus `½`. `SpinHalf` (`RH.SpinHalf`, 12 theorems) joins it to the holes,
on the tree's `RH.FoldOrbits.spinAxis`:
- `spinAxis_half`, `spinAxis_24`, `always_half`: `spinAxis k = k/2 − ½ = (k − 2)/2 + spinAxis 2`. At 24 it is
  `11 + ½`. For even `k` it is always an integer plus `½`.
- `root_norm_sq`, `zero_on_axis`: an over-extremal hole's complex horizons have `‖α‖² = q`. So with
  `q = p^{k−1}`, every `s` with `p^s = α` has `Re s = spinAxis k`, and `Re s − (k − 2)/2 = ½`. Removing the planes
  leaves the line `Re = ½`.
- `weight24_on_axis`, `cusp_on_axis`: at `p = 2` the weight-24 eigenforms' local zeros are on `Re s = 11 + ½`. Those
  of `Δ₁₁ … Δ₂₁` are on `Re s = spinAxis 12, 16, 18, 20, 22`.
- `block_top`, `half_cancel`: a block `Δ_w[d]` has top weight `spinAxis (w + 1) + spinAxis d`. The form and the
  even `[d]` each carry a `½`, and the two make an integer. `Rank24Params.blk`'s exponent is `spinAxis 23` minus the
  top weight.
- `delta23_half`: `Δ₂₃` sits at `spinAxis 24 = spinAxis 23 + ½`, exactly half a unit past rank 24's top weight 11.
  `Δ₂₃[2]` sits at 12, inside rank 32's 15.
- `spin_half`: all of the above in one statement.

**The half and time** (Tom: "that half spin is either aligned with time or against it"). Boyle–Turok tie their sheet swap
to the arrow of time. In the Lean the swap of a hole's two horizons, `α ↦ q/α`, is `s ↦ (k − 1) − s`; this is their
`m ↔ 1/m` and the Frobenius pair (`RH.SheetSwap`).
- `swap_cpow`: `p^{(k−1)−s} = q/p^s`.
- `reflect_eq_conj_iff`: the swap equals time reversal `s ↦ s̄` iff `Re s = spinAxis k`. At `k = 2`, `1 − s = s̄` iff
  `Re s = ½`.
- `swap_eq_conj_iff`: on horizons, `q/α = ᾱ` iff `α` is on the spin axis.
- `turok_swap_conj`: at `q = 1`, `1/m = m̄` iff `‖m‖ = 1`, his close-to-flat universes.
- `time_half`: all of the above in one statement.

So on the spin axis the swap changes only the sign of `Im s` (aligned with time or against it) and fixes the half.
Off the axis, the sub-extremal case, it moves `Re s` to its mirror image across the axis. Identified, not proved: that
the sign of `Im s` is the physical arrow of time.

**Selberg, the glue and Hilbert–Pólya** (Tom: "find a way to the esler selgberg which may be fales and need our trick to
glue it and then boom hilbert polya"). Hartnoll–Yang's universe near the singularity is Selberg's setting: their
Wheeler–DeWitt equation is the Laplacian on half the modular domain. `SelbergHalf` (`RH.SelbergHalf`, 17 theorems) and
the reading `HARTNOLL_READING.md` join it to the holes:
- the eigenvalue `s(D − 1 − s)` is the hole of mass `spinAxis D`;
- Selberg's bound is over-extremality, and an exceptional eigenvalue is a sub-extremal hole;
- the two sheets are time reverses exactly on the spin axis;
- Hilbert–Pólya plus Selberg's bound puts `s` on the axis;
- each place is a pure phase on the half line;
- RH is Selberg's bound at the zeros of `ζ`.

**The glue** (Tom: "Build the glue"). `Glue` (`RH.Glue`, 14 theorems) proves the following.
- No GL₁ character glues Hartnoll–Yang's places for a cusp form: it would force the Eisenstein trace at every prime.
- A common eigenvector of a glued genus carries every place: it fixes the eigenvalue at every prime, and every word in
  the gluing acts on it by the product.
- Each tempered place is a Satake phase, and the glued `Γ` is a pure phase on the half line.
- The rank-16 cusp vector reads `τ(p)` at every prime, and glues `2, 3, 5, 7, 11`.
- Each rank-24 `eₖ` is one glued eigen-system.

**The Archimedean place** (Tom: "build the Archimedean place into the glue"). Thirteen more theorems in `Glue` (27 in
all) cover the place at ∞.
- `gammaR`, `gammaR_conj`, `gammaInf_phase`: at ∞ the factor splits into two chiralities `Γ_ℝ(s + μ)`. Conjugation turns
  the `μ` chirality at `s` into the `μ̄` chirality at `1 − s` on `Re s = ½`, so `Γ_∞ = Γ_ℝ(s + μ)/Γ_ℝ(1 − s + μ̄)` is a
  pure phase there.
- `hy_infinity`, `selberg_infinity`: Hartnoll–Yang's `μ = 1 ± iε` is such a pair exactly when `ε` is real. For
  `Δ = ½ + iε` that is Selberg's bound `Δ(1 − Δ) > ¼`: temperedness at ∞ is Selberg. The chiralities at ∞ are
  `e^{±iετ}`, the two time directions.
- `holo_infinity`: a weight-`k` form's factor `Γ_ℂ(s + spinAxis k)` has the spin axis as its parameter and is always a
  phase.
- `adelic_phase`, `delta_adelic`: ∞ glued with any finite set of places is a pure phase on the half line. `Δ` is glued
  at `2, 3, 5, 7, 11` and ∞.

**All places** (Tom: "build the infinite product over all places"). Hartnoll–Yang's `∏_ν Γ_ν` (eq. 120) is not an
absolutely convergent product: `Γ_p` mixes `p^{−s}` with `p^{s−1}`, and no `s` makes both summable. `GlueAll`
(`RH.GlueAll`, 11 theorems) builds the two products over all places that do exist.
- `partialGlue_phase`, `limit_phase`, `cluster_phase`: on `Re s = ½`, every partial product `Γ_∞ ∏_{p ≤ N} Γ_p` is a
  phase. So any limit is a phase, and some subsequence always converges to a point of the unit circle.
- `tprod_phase`, `all_places_phase`: where the product over all primes converges (Mathlib's unconditional `HasProd`),
  it and `Γ_∞` times it are phases.
- `summable_prime_cpow`, `euler_multipliable`, `conj_factor`, `euler_chirality`, `global_time_reversal`: for
  `Re s > 1`, the Euler product over all primes converges. Conjugation sends the `+` chirality at `s` to the `−`
  chirality at `s̄` at every place and at ∞ at once.

Not proved: the functional equation that carries `s` to `1 − s` across the half line (the analytic continuation).

Details in `HARTNOLL_READING.md`.

**The code is the glue** (Tom: "maybe no character but code. its twisted", "yeah its the gemoetry tensor", "Build it in
Lean"). The Golay code glues the Leech lattice as the twisted sheet of `RH.TwoSheets` (the untwisted sheet gives `A₁²⁴`;
the two are 2-neighbours, so the twist is the gluing at 2). Codes carry their own zeta (Duursma), with a functional
equation from self-duality. `CodeZeta` (`RH.CodeZeta`, 21 theorems) proves the following.
- `cf`, `duursma`, `series_inverse`: Duursma's defining relation in coefficient form. The `T^{n−d}` coefficient of
  `P(T)/((1 − T)(1 − 2T))·(xT + y(1 − T))ⁿ` is `W − xⁿ`.
- `hamming_duursma`, `golay_duursma`: Hamming `P = (1 + 2T + 2T²)/5` and Golay `P = (13 + 78T + ⋯ + 416T¹⁰)/12597`
  satisfy it. The kernel checks this against the record's codeword counts (`hamA`, `golayA` count
  `TwoSheets.qr7Words`, `golayWords`).
- `hamming_functional`, `golay_functional`: `P(T) = 2^g T^{2g} P(1/(2T))`, `g = 1, 5`.
- `hamming_rh`, `hamming_hole`: every zero has `‖T‖² = ½`. In `α = 1/T`, Hamming's zeta is the hole `α² + 2α + 2` at
  `q = 2`, over-extremal, with horizons `−1 ± i`: the Gaussian prime over 2.
- `five_traces`, `q13_factor`, `golay_factor`, `golay_rh`, `golay_holes`: `12597·P = 13 ∏ (1 − aᵢT + 2T²)` with five
  real `aᵢ`, `aᵢ² < 8` (found by the intermediate value theorem in `(−2.8, 0.9)`). So every zero has `‖T‖² = ½` and
  every hole is over-extremal at `q = 2`.

Writing `T = 2^{−s}`, `‖T‖² = ½` is `Re s = ½`: both codes satisfy their Riemann hypothesis, with the same half as the
forms.

Not done:
- The parameters at odd `p`. The tree has no `λᵢ(p)` for odd `p` as Lean data. Table C.3 has `τ_{j,k}(p)` for
  `p ≤ 113`, and Table C.4 has `τ_{j,k}(p²)` for `p ≤ 29`; neither was entered.
- Weissauer's Ramanujan bound for the Siegel forms at every `p` (cited by Chenevier–Lannes). It is checked here at
  `p = 2` only.

**All of `SL₂(ℤ)`** (Tom: "prove the modular element is a hole for all of SL2 Z"). `ModularHoleZ`
(`RH.ModularHoleZ`, 17 theorems) covers every `g : SL(2, ℤ)`:
- `hole`: its characteristic polynomial is `4` times the horizon function of `M = tr/4`, `a = ½`.
- `over_iff`, `ext_iff`, `sub_iff`: the hole is over-extremal iff `tr ∈ {0, ±1}`, extremal iff `tr = ±2`, and
  sub-extremal iff `|tr| ≥ 3`.
- `over_finite_order`: an over-extremal element has `g² = −1` or `g³ = ∓1`.
- `ext_unipotent`: an extremal element has `(g ∓ 1)² = 0`.
- `c_ne_zero`, `fixed_point_pos`: an elliptic element has `c ≠ 0`; for `c > 0` its fixed point in `ℍ` (Mathlib's
  action) has eigenvalue `cz + d`, the CM attractor of `(tr, 1)`.
- `elliptic_fixed_corner`: every elliptic element fixes a point of `ℍ` that `SL₂(ℤ)` carries to `i` or `ρ`.
- `every_element_is_a_hole`: all of the above in one statement.

**Finding.** Ch 4 (xii)'s "exactly 20 icosian units satisfy `z* = z̄`, the roots of `A₄`" is false in the tree's
icosian coordinates: `galois_counts` proves 2 (only `±1`), and the Galois conjugation fixes 24 (the binary tetrahedral
group). FKN's own embedding was not checked; the 20 may hold there. **Not provable here:** the Ollivier–Ricci surgery
that sheds cells `{0, 11, 12}` is a numerical flow with a threshold; its outcome is not a theorem in this tree.

## The structure in one paragraph

Every strand reads one polynomial, the Frobenius/Hecke factor `1 − λρ + qρ² = (1 − αρ)(1 − βρ)`, `α + β = λ`, `αβ = q`,
as a pair of horizons. In this reading:

- Real `α, β` with `λ² > 4q` are a sub-extremal hole with two horizons.
- The edge `λ = 2√q` is the extremal hole.
- The tempered side `λ² < 4q` is the over-extremal hole, whose complex horizon is the CM/BPS attractor.
- The photon `λ = q + 1` is Hawking–Page.

The strands sample this at different places:

- **Turok's family and the CM corners** at `q = 1`, the unit circle, corners `i` and `ρ`.
- **Eichler's trace formula** at `q = n`.
- **Hartnoll–Yang's primon gas** as the generating function of the pair.
- **Myers–Perry** in two ways. Five dimensions with two spins is still a Hecke factor (`q = (ab)²`), and in `D = 2n` the
  rotation-plane count is the photon's centre exponent. One spin in `D ≥ 6` falls outside: one horizon, no pair, no edge.
  That is exactly the case of the new paper, where the ultraspinning instability ends in a naked singularity.

## The strands, each as the Lean has it

| Strand | Module | What it proves (the ones the joins use) |
|---|---|---|
| Kerr / Kerr–CFT / Moore attractor | `RH.FabricEntropy` (`Vendor/Whole/Dec14/FabricEntropy/FabricEntropy.lean`) | `rp_hole` (l.148), `rm_hole` (l.156): with `M = λ/4`, `a = √q/2`, `r₊ = α/2`, `r₋ = β/2`. `frobA_eq_temps` (l.140): `α = √q·2π(T_L + T_R)`. `cardy_eq_area` (l.199): Cardy is `A/4`. `entropy_product` (l.224): `S₊S₋ = (2πJ)²`, i.e. `αβ = q`. `attractor` (l.621) `= (A + i√(4q − A²))/2`. `overExtremal_iff` (l.665): `abs M < a ⟺ A² < 4q`. `complex_horizon` (l.671): `attractor/2` solves `r² − 2Mr + a² = 0`. `moore_overExtremal` (l.759) |
| Hartnoll–Yang primon gas | `RH.FabricEntropy` §3, `RH.PrimonAverage`, `RH.HeckeAngleLaw` | `gas_frobenius` (l.448), `gas_matter` (l.454, their eq. (78) at one prime): `Σ α^m β^n ρ^{m+n} = 1/(1 − λρ + qρ²)`. `gas_summable_iff` (l.482), `gas_hole` (l.511): it converges exactly below `ρ = 1/α`. `small_hole_at_hawkingPage` (l.542). `HeckeAngleLaw.plancherel_two_eq_hartnollYang` (l.430): Kesten–McKay is their eq. (88). `PrimonAverage.primonAverage_inside`/`_outside`: their eq. (91) for `qρ² ≤ 1`, its reflection beyond |
| AdS horizon / free energy | `RH.HorizonFreeEnergy`, `RH.HorizonHecke` | `hasDerivAt_offShell` (l.98), `deriv_offShell_eq_zero_iff` (l.119): the slope of the off-shell free energy is the Hecke factor, zero exactly on the horizons. `offShell_photon` (l.152): a double zero at Hawking–Page. `large_small_holes` (l.587): `ρ_large = 1/β`, `ρ_small = 1/α`. `twoPi_temps_horizon` (l.600) |
| Myers–Perry, `D = 5`, two spins | `RH.HorizonFreeEnergy` §5 | `mp5` (l.666) `= (x + a²)(x + b²) − μx`. `mp5_eq_hecke` (l.673): `x² − (μ − a² − b²)x + (ab)²`. `ramanujan_iff_extremal` (l.681), `mp5_real_horizons_iff` (l.690): both roots real and ≥ 0 iff `μ ≥ (abs a + abs b)²`. `mp5_extremal` (l.746) |
| Myers–Perry, `D = 2n`, rotation planes | `RH.GluedGenus` (`Vendor/Dec12/MyersPerry.lean`) | `rotationPlanes D = (D − 1)/2` (`Definitions/Def_U64_MyersPerry.lean:27`). `rotationPlanes_two_mul_vendored` (l.46): `= n − 1`. `photon_centre_rotationPlanes_vendored` (l.76): the photon's centre exponent is the plane count. `extremal_meet_and_photon_centre_vendored` (l.110), `extremal_cold_and_photon_centre` (l.133), `touch_only_photon_genus` (l.121) |
| Myers–Perry, `D ≥ 6`, one spin | `RH.KerrComplexTime` (`Vendor/Whole/Nov07/KerrComplexTime.lean`) | `myersPerry_at_most_one_horizon` (l.265): `r² + a² − μ/rⁿ` has at most one positive root, for every `a` |
| CM corners | `RH.CMCorners` (`Vendor/Whole/Dec14/CMCorners/CMCorners.lean`) | `elliptic_points` (l.178): every elliptic point of `PSL₂(ℤ)` is `i` or `ρ`. `corner_weights` (l.216). `attractor_I`/`_ρ`/`_one_add_ρ` (l.227–235): the attractor at `(0,1)`, `(−1,1)`, `(1,1)` is `i`, `ρ`, `1 + ρ`. `eichler_term_attractor` (l.817). `trace_formula` (l.769). `eichler_one_eq_class_number_formula` (l.809). `class_number_167` (l.340): `h = 15`. `mirror` (l.838) |
| Turok's cosmologies | `RH.CMCorners` §3 | `turokX m = (1 + m)²/m` (l.361), `jTurok x = 256(x − 3)³/(x − 4)` (l.367). `turokX_neg_one` (l.517): `m = −1 ↦ x = 0`. `turokX_one_add_ρ` (l.526): `m = e^{iπ/3} ↦ x = 3`. `turokX_eq_nine_halves` (l.535). `jTurok_values` (l.553). Walls: `wall_curvature`, `wall_arc`, `wall_half`, `wall_far` (l.577–612). `jSn_values` (l.650): `sn`'s own torus |
| Turok letter | `RH.TurokLetter` (`Vendor/Whole/Nov16/TurokLetter/TurokLetter167.lean`) | `inertia_eight_seven` (l.88): `diag(mass)·B` at 167 has inertia `(8, 7)`, split by Frobenius as `(7, 6) + (1, 1)` with the golden plane `(1, 1)`. `golden_trace_H_sq` (l.99): `tr(3 − A)² = 27` |

## Joins that hold, composed from those theorems

1. **Turok's `j = 0` universe is twice the complex horizon of an over-extremal Kerr hole.** Every link is a theorem:
   - `attractor_one_add_ρ`: the attractor of `(A, q) = (1, 1)` is `1 + ρ = e^{iπ/3}`.
   - `turokX(attractor 1 1) = 3` and `jTurok 3 = 0` (`RH.HeckeHoles.turok_j_zero_corner`).
   - `complex_horizon` at `A = q = 1`: `(1 + ρ)/2` solves `r² − 2·¼·r + (½)² = 0`.
   - `overExtremal_iff`: `M = ¼ < a = ½`.
2. **On the unit circle Turok's `x` is the trace plus 2.** For every real `A` with `A² ≤ 4`,
   `turokX(attractor A 1) = A + 2` (`RH.HeckeHoles.turokX_attractor_unit`). The attractor has `|z| = 1`, so `m + 1/m = z + z̄ = A`.
   `A` is the `s` of Eichler's `n = 1` term.
3. **Eichler's trace at 167 is a sum over over-extremal Kerr holes.**
   - Each term `(s, n)` with `s² < 4n` is the attractor of `z² − sz + n` (`eichler_term_attractor`).
   - That attractor is twice the complex horizon of `M = s/4`, `a = √n/2` (`complex_horizon`), which is over-extremal
     (`overExtremal_iff`).
   - At `n = 1` the terms are the two corners, and the sum is the class-number formula, `h = 15`
     (`eichler_one_eq_class_number_formula`).
4. **The primon gas, the AdS hole and the Kerr/CFT temperatures are one pair.**
   - The one-prime gas converges exactly for `ρ < 1/α` (`gas_hole`).
   - `1/α` is the small AdS hole (`large_small_holes`).
   - `α = √q·2π(T_L + T_R)` (`frobA_eq_temps`).
   - The averaged gas has its kink at `qρ² = 1`, i.e. `ρ = 1/√q`. That is where `det` of the transfer form vanishes
     (`HorizonFreeEnergy.det_transferForm_hecke_eq_zero_iff`), the thesis's `T_min`, the coldest hole.
5. **Myers–Perry in five dimensions is the same factor**, with `q = (ab)²`, and its edge is extremality
   (`mp5_eq_hecke`, `ramanujan_iff_extremal`).

## What the test and the reading changed

- **The Turok–attractor join holds at the `j = 0` corner only.** At the other corner it fails:
  - The attractor of `(0, 1)` is `i`, and `turokX i = 2`, `jTurok 2 = 128`, not `1728`
    (`RH.HeckeHoles.turok_j1728_corner`).
  - Turok's `m` is a Legendre modulus `λ(τ)`; the attractor is the point `τ` itself.
  - At `j = 0` the two agree as numbers: `e^{iπ/3}` is the point `1 + ρ ∈ ℍ`, and also a root of `m² − m + 1`, a
    Legendre modulus with `j = 0`.
  - At `j = 1728` they do not: `τ = i`, while the Legendre moduli are `−1, ½, 2` (`turokX_neg_one`,
    `turokX_eq_nine_halves`).
  - A join valid at both corners has to go through `λ(τ)`. Mathlib does not have it; `cm_corners/NOTES.md` cites it.

  The thesis's identification of Turok's time modulus with Hartnoll–Yang's space modulus (Ch 4 l.1311–1320) is still
  untouched in Lean, as `cm_corners/NOTES.md` already says.
- **"Ramanujan ⟺ extremal" names the real-root side.** `ramanujan_iff_extremal` and `mp5_real_horizons_iff` are the
  condition `λ ≥ 2√q` for real horizons. The Ramanujan–Petersson bound `|λ| ≤ 2√q`, which holds for every cusp form
  (Deligne), is the other side:
  - Every tempered cusp eigenvalue is an over-extremal Kerr hole with complex horizons (`overExtremal_iff`,
    `complex_horizon`).
  - The edge is extremal.
  - Only non-tempered eigenvalues, the photon `q + 1` and Eisenstein, are holes with real horizons.

  The modules agree with each other on this. Only the name in `HorizonFreeEnergy` points the other way; its
  `NOTES.md` already calls the name an analogy.
- **The six-dimensional orbit matches are on holes that are ultraspinning-unstable.** Everything below is from
  Figueras, Kunesch, Lehner, Tunyasuvunakool, arXiv:1702.01755v2 (main text read from the PDF's text; supplement skimmed).
  - Their eq. (1) is one-spin Myers–Perry in `D = 6`, `Δ = r² + a² − μ/r`. That is `myersPerry_at_most_one_horizon` at
    `n = 1`, and the case-B metric of `compute/receipts/2026-11-15_mp_orbital_235` (Emparan–Reall (42)–(44), `μ = 1`,
    horizon `Π = r^ε`, `ε = 1`), in the same units `a/μ^{1/3}`.
  - The ring-shaped unstable mode sets in at `a/μ^{1/3} = 1.572` and the saturn-shaped one at `1.849` (quoted by the
    paper). They evolve `1.5 ≤ a/μ^{1/3} ≤ 2.0` (growth rates, Table I, at `1.6 … 2.0`).
  - The horizon forms rings joined by black membrane, which thins as `Z_AH = α(t_c − t)` with
    `α = (9.9 ± 0.2)·10⁻³` (eq. (5)). It pinches off in finite asymptotic time: a naked singularity, violating weak
    cosmic censorship.
  - They also note that `D ≥ 6` Myers–Perry holes are unstable to non-axisymmetric (bar) modes, from their refs.
    [23, 40, 41]; this paper gives no thresholds for those.

  Against the record:
  - Igata's threshold for stable circular orbits in case B is `1.6281`, reproduced to 40 digits in that receipt. That is
    above `1.572`, so in `D = 6` with one spin, every hole with a stable orbit is already past the ring-mode onset.
  - The eight exact `log 2, log 3, log 5` matches (`RESULTS.md` there) are at spins `1.798, 1.874, 1.931, 1.932, 2.007,
    2.126, 2.748, 3.363`.
  - All eight are past `1.572`, and seven are past `1.849`. Four (`1.798 … 1.932`) are inside the range the paper evolved
    to pinch-off.
  - So "matched exactly eight times on stable orbits of black holes with a horizon" (`LIVE_PROOF.md`, the
    `mp_orbital_235` entry) stays true of the stationary metric, but those holes do not persist: their end point is a
    naked singularity.
  - The paper says nothing about the equal-spin or unequal-spin extremal cells of `mp_orbital_235_v2` and `slot_rule`.
    Those have two spins, and they are not touched here.
- **Where the Hecke dictionary stops.** The horizon function is a quadratic with two roots whose product plays `q` only
  in two cases: `D = 4` (Kerr) and `D = 5` with two spins (in `x = r²`). For one spin in `D ≥ 6`, `rⁿ(r² + a²) = μ` has
  exactly one positive root for every `a`. The Lean has the "at most one" half; "at least one" is the intermediate value
  theorem, now `RH.HeckeHoles.mpHigh_exists_unique`.

  So that case has no pair, no edge and no over-extremal side. In the dictionary above, the tempered points live on the
  over-extremal side as complex horizons. In `D ≥ 6` there is no static over-extremal side, and the naked singularity
  arrives dynamically instead, through the instability of the paper. That last sentence is a reading, not a theorem.

## Proved, cited, identified

- **Proved:** every theorem named above, and the 23 theorems of `RH.HeckeHoles`.
- **Cited:**
  - Moore's CM/BPS entropy, the Kerr/CFT temperatures, `c = 12J` and Cardy, as definitions in `RH.FabricEntropy`.
  - Myers–Perry's horizon functions.
  - Legendre's `λ` and `λ(iK′/K) = m`.
  - The paper's numerics: the onsets `1.572` and `1.849`, the end point, `α`.
  - Igata's critical spin.
- **Identification only:**
  - The fabric's hole `M = λ/4`, `a = √q/2`.
  - "Tempered = over-extremal = naked", as physics.
  - Turok's time modulus = Hartnoll–Yang's space modulus.
  - Reading the `D = 6` instability as the missing over-extremal side.

## Not read here (resume points)

- Thesis Ch 4 l.1311–1320 (Turok ↔ Hartnoll–Yang moduli); the thesis is outside this repository.
- The Turok correspondence itself (`notes/Turok Correspondance/8_letter_to_send.md`); its claims ledger is
  `plans_2026-11-16/turok_letter/`. `ghost_parity` (Bateman–Turok) was not reread.
- Hartnoll–Zhiboedov, Blacker–Hartnoll and De Clerck–Hartnoll–Yang: read by earlier sessions (`literature/papers/`), not
  reread. One point from the last: its 5d billiards are the Bianchi groups over `ℤ[i]` and `ℤ[ω]`. Those are the CM
  rings of the two corners `i` and `ρ` (`corner_weights`: `|ℤ[i]^×|/2 = 2`, `|ℤ[ω]^×|/2 = 3`). No Lean joins them.
- arXiv:1702.01755: not read equation by equation. Its eqs. (2)–(4) and (S1)–(S7) are coordinates, the perturbation, the
  curvature normalisation and the gauge and horizon-finder; none bears on the record. Eq. (1), the onsets, Table I and
  eq. (5) are the parts used above.
