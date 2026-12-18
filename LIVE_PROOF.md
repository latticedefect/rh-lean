<!-- THE MAP. Moved here on 2026-10-25 from new-physics/brandt_bridge/LIVE_PROOF.md @ 677706748 (whose header called itself the
home copy); from today it grows only here. The raw copy at intake/raw/brandt_bridge/LIVE_PROOF.md is the record of what moved.
Path translation for the inherited sections: `brandt_bridge/BrandtBridge/X.lean` → `intake/raw/brandt_bridge/BrandtBridge/X.lean`;
`openai-math/lean/OAI/Bridge/X.lean` → `intake/raw/openai_bridge/lean/OAI/Bridge/X.lean`; `research/...` → `intake/raw/research/...`;
`thesis_final/16_riemann_hypothesis/...` → `intake/raw/thesis_rh/...`. Lean status claims in the inherited sections are claims
about the SOURCE trees; the status of anything in this repository is what `lake build FinalCheck`, the blueprint and
`#print axioms` print.
-->

# LIVE PROOF — the map

> **Status (2026-11-12).** The current state is `dag/STATE.md`. §8 below is the live register of negatives (a negative
> verdict is entered there the same day). §0–§7 are history: snapshots of 2026-10-24 to 10-31 and the map inherited from
> `new-physics/brandt_bridge` (2026-10-22); their status claims are not current.

## 0. The clean path (this repository, from 2026-10-25)

> **Current state: `dag/STATE.md` (2026-11-10).** It supersedes the dated summaries in this section (their counts are from
> unit 16 and earlier); what follows is kept as the record.

The target is Mathlib's `RiemannHypothesis` (docs/PROBLEM.md §1). The repository is a DAG of frozen statements
(`Theorems/`) and generated solutions (`Solutions/`); status is read off Lean, never written here. This section is the
sketch of that DAG: what stands, and what is planned below it, unit by unit. Every unit enters through Gate A
(statements, blind read-back, Tom's merge) and Gate B (one generated solution per node, Tom's merge, `sealed/` tag).

### 0.0′ Where it stands (2026-10-31, after units 14 and 15; base case and stitch updated 2026-11-01, unit 22)

**The base case is now `1 < x ≤ 2`, and RH ⟸ the integer widening step (unit 22, `node/unit22-stitch`, all pure trio).**
Tom: "stitch to close Riemann with sorry and let a sonnet find it". Source: `intake/raw/plans_2026-11-01/stitch/`
(`Stitch.lean` @ 9c842bf, `WidenCore.lean` @ 17f6482); plan `dag/plans/2026-11-01_unit22_stitch.md`.
- **Base case to 2:** `RH.Stitch.B2.photonFree_le_two : ∀ x, 1 < x → x ≤ 2 → ∀ g, IsWindow x g → poleMoment g = 0 →
  0 ≤ weilForm x g`. This replaces the 17/10 of unit 16 below. Method: the band method, with the Fourier mass in `(0, T]`
  bounded by the top eigenvalue of the degree-2M Taylor kernel instead of its Hilbert–Schmidt norm. The bound is an exact
  rational `LDLᵀ` certificate, recomputed in the kernel by `decide +kernel`. Grid `T = j/4`, `j ≤ 64`; final bathtub margin
  `+10.22`. The endpoint lemmas `autocorr_endpoint_zero` and `primeComb_eq_zero_of_le_two` are sealed with it.
- **RH-strength reductions sealed:**
  - `RH.Stitch.riemannHypothesis_of_widen_core`, the sharpest: `(∀ n ≥ 2, PFLevel n → ∀ g, IsWindow (n+1) g →
    poleMoment g = 0 → 0 ≤ weilForm n g) → RiemannHypothesis`. This is the stitched proof (`photonFree_le_two` +
    `zeta_ne_zero_of_base_and_transfer` + `riemann_hypothesis_of_zeta_ne_zero`) with its one hole as a hypothesis.
  - `TransferStep.widen_core_iff`: the core at `n` ⟺ `PFLevel (n+1)`, so the hypothesis is RH-strength and nothing weaker.
  - `widen_core_of_step`: the real transfer step ⟹ the core.
  - `step_succ_of_widen_core` and `transfer_step_of_widen_core`: the core ⟹ the transfer step.
  - `weilForm_succ_eq` and `weilForm_succ_eq_of_vonMangoldt_zero`: the term `n + 1` vanishes on a level-`(n+1)` window, or
    when `Λ(n+1) = 0`.
- **The one hole:** `RH.Stitch.TransferStep.widen_core` (intake only, not frozen). For each integer `n ≥ 2`, photon-free
  positivity at level `n` must give `weilForm n ≥ 0` on the wider level-`(n+1)` photon-free windows.
  - **`n = 2` (level 3), 2026-11-08, intake only (`intake/raw/plans_2026-11-08/level_three/`, its `NOTES.md` has the record).**
    **The DAG's `RH.Thesis.Transfer.PFLevel 3` is proved in Lean with no hypothesis, standard axioms**
    (`kernel_block/KernelBlock/LevelThree.lean`, `pfLevel_three_kernel`; rebuild `kernel_block/build_all.sh`, 8 min). The thesis's
    band reduction (sliced to 193 declarations and compiled at the pin, `band_port/`; its `IsWindow`, `weilForm` are token for token
    the DAG's) gives it from five scalar hypotheses, proved in the kernel (`band_port/Scalars.lean`, `kernel_block/LevelSmall.lean`
    at `λ = 10⁻¹²`), and the `70 × 70` block `10⁻¹² ‖p‖² ≤ Q(p)` on even polynomials of degree `< 140`, now proved too
    (`kernel_block/`): a piecewise-polynomial minorant `ℓ ≤ m − μ` on `(0, 70]` from the sealed digamma series and
    `tail_enclosure`, `μ ≥ 0.161783327270` (γ by Euler–Maclaurin), the entries as exact moments of `ℓ` in even Legendre
    coordinates, and a rounded `LDLᵀ` with a diagonally dominant remainder, all tables checked by `decide +kernel` (no arb in the
    proof; the receipts `2026-11-08_thesis_band_rerun`, `2026-11-08_kernel_block_entries` only sized it). **Frozen and sealed by
    unit 50 (2026-11-08, Tom: "Freeze it") as `RH.LevelThree.KernelBlock.pfLevel_three_kernel : RH.Thesis.Transfer.PFLevel 3`**,
    one node, its solution the vendored theorem (`Vendor/Nov08/Lvl3*`, 32 modules, the kernel checks compiled once in `lake build`),
    axioms the trio. Not on the route to the root: `FinalCheck` is unchanged (`sorryAx` from `widen_core`, open for every `n`), and
    `dag/ROUTES.md` lists the node as loose.
  - **Level 3 on the route to the root, 2026-11-09 (unit 52 and the closing line of `widen_core`; Tom: "Freeze it"; plan
    `dag/plans/2026-11-09_intake_proof_path.md`, move 1.1).** The frozen `widen_core` is now a composition:
    `RH.Stitch.TransferStep.widen_core_of_ge_three` (the step at every `n ≥ 2` from the step at every `n ≥ 3`; its case `n = 2`
    is `widen_core_two`, from `pfLevel_three_kernel` through `widen_core_iff`) applied to the open statement
    `RH.Stitch.TransferStep.widen_core_ge_three`, the step for `n ≥ 3`. `lake build FinalCheck` prints the same axiom line
    (`[propext, sorryAx, Classical.choice, Quot.sound]`); `dag/ROUTES.md` §1 names `widen_core_ge_three` as the one open
    statement the root reaches, and `RH.LevelThree` is used by a route.

**Counts (updated after unit 16).** 611 frozen statements; 605 sealed (605 `sealed/` tags); **6 open**: the four
RH-strength ones below, plus Connes–Consani's published Theorems 7 and 11 (`RH.Thesis.CC.Skel.sonin_trace_identity` N1,
`eps_form_bound` N2), frozen open by unit 16 (`cc1570ef`), on which `cc_theorem1_translated` now seals as a reduction.
Unit 16 also seals the base case to 17/10 (`RH.Thesis.CC.Band.photonFree_le_seventeen_tenths`, pure trio) and the
prolate layer. Before unit 16: 561 statements; 557 sealed; **4 open**, all RH-strength:
`RH.zeta_ne_zero_of_half_lt_re` (the leaf), `RH.Golden.goldenRH`, `RH.PhotonRenorm.riemannHypothesis_of_renormalized`,
`RH.SymmetricLevels.riemannHypothesis_of_symmetricLevels`. `lake build FinalCheck` prints
`'RH.riemann_hypothesis' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]`; the `sorryAx` is the leaf.

**Sealed today.**
- Unit 12 (18), unit 13 (20): Kerr Γ-factor polar form, transfer, Euler refutation, Lee–Yang into the Hurwitz door, the
  Deep RH door with its prime-sum leaf (`zeta_ne_zero_of_primeSum`), the golden (Fibonacci) ladder, `rh_of_selfAdjoint`.
- Unit 14 (37; `156409a` Gate A, `a40e9a4` read-back, `7906cf0` Gate B): the golden kernel (`kernel_ineq_not_eventually`,
  `hcomp_iff_monotone`, `no_positive_floor`), the throat Gram door (`zeta_ne_zero_of_throat_gram`, with the K3 note),
  **the hub** (`RH.Hub.hub : List.TFAE [leaf, Mathlib RH, thesis RH, StabilityHypothesis, PhotonFreePositivity,
  SelfAdjointFace]`), and **the base case** (`RH.Thesis.Base.photonFree_base`, below).
- Unit 15 (6; `297a083`): the six non-RH open nodes of 2026-10-26 — `Mellin.inv_eq`, `Mellin.im_eq_zero_of_inv_fixed`,
  `CMPoints.fricke_pairing_eq_zero`, `CMPoints.fricke_mass_eq_half`, `CMStrip.StripLevel.Lam_re_im_on_line`,
  `BrandtTower.exists_cusp_spectral_data_signed` (`ε_f = λ_f(p) = ±1` from `T p² = 1`; `D(n) = ⟨P, T(pn)P⟩`).

**The base case, and what it does not reach.** `photonFree_base : ∃ x₀ > 1, ∀ x ∈ (1, x₀], photon-free positivity at x`
(Plancherel `∫₀^∞ ĝ² = π∫g²` from Mathlib's `toSchwartzMap` + `integral_norm_sq_fourier`; the photon-free squeeze;
Cauchy–Schwarz on the support; `archKernel_mono`; `k(T) > 0` at `T = 2e⁷⁰` from `sharp_digamma_strip`). The `x₀` it
produces is `exp(2a₀)` with `a₀ ≤ k(T)π / (2(k(T) − k(0) + 1)·T·(T²/2 + ¼)²)`, so `x₀ − 1 < e⁻³⁴⁰`. The interval up to
`x = 2` (no primes yet) is **not** proved: at `a = log 2 / 2 ≈ 0.35` the squeeze bound `|cos τw − cosh(w/2)|` is of order 1
on the band where `k < 0`, and a window of that width puts most of its Fourier mass there, so the two-band split fails.
This gap is the band base's `hM` (§0.0 below: margins 0.06 at 1.5, 1e−3 at 1.99, receipt `rung_x2`); closing it needs a
concentration bound (photon-free windows on `[−a, a]` carry at most a fraction `θ(a) < 1` of their mass where `k < 0`).
The first prime (`2 ≤ x ≤ x₁`) then needs, in addition, the strip Cauchy–Schwarz for `A_g(log 2)` and a log-uncertainty
bound (edge mass in width `δ` costs `≳ log(1/δ)` of archimedean energy), paid from a positive margin at `x = 2`.

**The base case to 7/5 (2026-10-31, later; intake `connes_consani/Main.lean`, pure trio, LSP-clean at the pin).**
`RH.Thesis.CC.photonFree_le_seven_fifths : ∀ x, 1 < x → x ≤ 7/5 → ∀ g, IsWindow x g → poleMoment g = 0 → 0 ≤ weilForm x g`,
on the frozen definitions. Route: Connes–Consani's §3 reduction in our coordinates (a photon-free window is
`g = h/4 − h''` with `h` a window of the same level, `exists_Qpre`; `ĝ = (τ² + ¼)ĥ`, `cosTransform_Q`), then a bathtub
on the Fourier side with certified digamma lower bounds (series for `archKernel`, `k(0) > −5.39`, rational node bounds).
Replaces the `x₀ − 1 < e⁻³⁴⁰` range of `photonFree_base`. Beyond: `photonFree_le_1_7_of_band` gives (1, 17/10] from an open
band-concentration hypothesis (top prolate/sinc eigenvalue bounds at 12 values of c; the θ_j used are floating-point,
not certified); the crude trace bathtub stops at x ≈ 1.504. Connes–Consani's Theorem 1 itself (x < 2) needs ĝ(0) = 0
in addition (a codimension-one subspace, not all photon-free windows) and their Sonin/prolate trace identity, not
formalized (`connes_consani/DICTIONARY.md`, `Open.lean`).

**The base case to 17/10 (2026-10-31, later; intake `band/Band.lean`, pure trio, LSP-clean at the pin).**
`RH.Thesis.CC.Band.photonFree_le_seventeen_tenths : ∀ x, 1 < x → x ≤ 17/10 → ∀ g, IsWindow x g → poleMoment g = 0 →
0 ≤ weilForm x g` (and `photonFree_le_eight_fifths`). The band concentration is proved by a Hilbert–Schmidt bound with a
degree-14 Taylor kernel (Cauchy–Schwarz twice; constants certified as exact rationals by `decide +kernel`), fed to the
cumulative bathtub with certified digamma node bounds (margins +406 at 8/5, +152 at 17/10). Numerically the method
reaches ≈ 1.75 (fails at 1.8); x → 2 needs Connes–Consani's N1/N2 (`connes_consani/Skeleton.lean`).

**Closed today (negatives).** The golden ladder cannot carry positivity: `kernel_ineq_not_eventually` (Lean, sealed),
`hcomp_iff_monotone` (`golden_step_of_comb` asks for a false monotonicity), receipt `golden_cx` NEG (`c_x → 0` at `x = e`).
Receipt `lambda_min_hp` MIXED: 100 digits = 50 digits at N = 20 with the same deviation `2.57e−38`, so the floor of the
`pontryagin_index` eigenvalues is the quadrature, not the precision; no resolved eigenvalue is negative.

**Next.** (i) Done 2026-11-01 (unit 22): `photonFree_le_two` covers all of `1 < x ≤ 2`. What remains is the integer widening
core `widen_core`, which is RH-strength (see the top of this section). Original item: the concentration bound and
`photonFree_base` extended to every `x < 2` (the band base's `hM` in Lean).
(ii) The strip Cauchy–Schwarz and the first prime. SpherePacking (`intake/raw/thesis_rh/lean_rh_final/SpherePacking`,
Mathlib v4.28) is ported slice by slice, not vendored; the base case needed none of it (Mathlib has `toSchwartzMap`).

### 0.0 Where it stands (2026-10-30, after the review Tom asked for: "step back and reevaluate", "go back through the graph and the proof path")

**The root and its one open input.** `RH.riemann_hypothesis` ← `RH.riemann_hypothesis_of_zeta_ne_zero` (sealed) ←
`RH.zeta_ne_zero_of_half_lt_re` (OPEN, tier Conjecture). `lake build FinalCheck` prints
`[propext, sorryAx, Classical.choice, Quot.sound]`; the `sorryAx` is that leaf and nothing else.

**Every route into the leaf is sealed as a door, and every door's hypothesis is RH-strength** (each proves the leaf from
one hypothesis; none of those hypotheses is proved anywhere in the corpus):
| door (sealed unless noted) | hypothesis | why it is RH-strength |
|---|---|---|
| `RH.Shot.zeta_ne_zero_of_weil_positivity` (unit 9) | Weil positivity on rectangles | `hpos_iff_onLine` (sealed): ⟺ zeros on the line there |
| `RH.Shot.zeta_ne_zero_of_HSP`, `_of_transport` (unit 9) | a self-adjoint A ≥ 1/4 realising the zeros / a norm limit of such | Hilbert–Pólya |
| pole-corrected Deep RH door (plan `2026-10-30_deeprh_doors` §2; compiled, not frozen) | `∏(1−p^{−s})·exp(∫ kernel)` converges on Re s > 1/2 | ⟺ π(x) = li(x) + O(x^{1/2+ε}) (von Koch) |
| the Euler-product doors (unit 9) | the plain partial products converge | **vacuous**: hypothesis false (§8 2026-10-30) |
| the thesis's octant close (`OctantClose`, intake, trio) | strict Pólya gap `Var/8 < E` on every window | `sharpGap_iff_rh` (thesis) |
| the thesis's window lift (`rh_of_golden_windowLiftEstimates`, intake) | `energy_tendsto`, `norm_tendsto` | reduces to the same gap |
| the thesis's band route (`rh_of_band_299_and_step`, intake) | base (`hM`, `hδ`, `hS`) + `StepCondition` at every rung | the step is Weil positivity with all primes |

**The one missing statement, in its plainest forms:** Weil positivity for ζ at every level — equivalently `Var/8 ≤ E` on
every window (Pólya coordinates), equivalently the √x prime error. The finite levels (Brandt, Ihara, Rosati/height Gram,
golden ℤ[φ]) are positive at each level and do not carry the positivity to the limit (§8: photon_limit, deep_bridge,
brandt_sos, flow_entropy).

**What is sealed besides the doors** (472 statements: 278 `sealed/` tags, 193 open; none of the library is on the leaf's
path): units 1–3, 6, 9 (closing shot, walk angle, golden closure), 10 (the thesis's Frobenius charpoly, ζ(s)ζ(s−1) as the
Hecke operator's photon eigenvalue, the height Gram; 2026-10-30). Open statements: the leaf, `RH.Golden.goldenRH`, and the
≈ 190 frozen unit-8 library statements awaiting Gate B (Tom's option choice); unit 7 is at Gate A.

**The unconditional low end (2026-10-30, not on the leaf's path).** Weil positivity for small levels: the thesis has every
window at `x < 1.19`. Today: `archKernel 45 > √2·log 2 + 1/4` and the band base's `hδ`, `hS` proved (plan
`2026-10-30_band_base`, pure trio); the base's `hM` is the binding condition — margin `≈ 2.5e−8` at `x₀ = 2.99` (MIXED,
receipt band_sweep), `0.06` at `x₀ = 1.5`, `1e−3` at `1.99` (POS, receipt rung_x2). A Lean `hM` is realistic at 1.5,
plausible at 1.99. Past `x = 2` the primes enter, and the width step above any base is RH-strength.

**The ground-state connection (2026-10-30, receipt `ground_state`, POS — the strongest hidden connection found).** The band
pencil (Weil's form on even windows `|w| ≤ log(x)/2`, computed from ψ and the primes only, no zeros used) has a ground
state whose Fourier transform vanishes at the zeros of ζ: at `x₀ = 2.99`, `14.134747` vs `γ₁ = 14.134725` (2.2e−5),
`21.0243` vs `γ₂` (2.3e−3), `25.032` vs `γ₃`; improving `3.9 → 0.17 → 2.2e−5` from `x₀ = 1.5, 1.99, 2.99`; the second
eigenvector is 500× worse (control). Mechanism: the explicit formula `W(g) = Σ_ρ ĝ(γ_ρ)·conj ĝ(γ_{1−ρ̄})`; minimising `W`
forces `ĝ ≈ 0` at the resolved zeros (Connes–Consani–Moscovici's prolate observation, reproduced in the thesis's band
machinery). Consequences for the path: (i) the window forms are a concrete positive operator family whose ground states
locate the zeros — the object the sealed HSP door (`RH.Shot.zeta_ne_zero_of_HSP`) asks for, approached from below;
(ii) the wall becomes one number per level: RH ⟺ `λ_min(x) ≥ 0` for every `x`; (iii) the open mechanism is now sharp:
what in the primes' coefficients (the Euler product) keeps `λ_min(x)` from crossing zero. Tested next: deforming the
prime coefficient, and the Davenport–Heilbronn control (no Euler product, zeros off the line).

**The prime weight sits at the edge (2026-10-30, receipt `prime_weight`, POS).** Scaling the prime-2 coefficient by `λ` in
the window form at `x = 2.99`: positive only for `λ ∈ (0.99856, ≈ 1.0000013)`; ζ's arithmetic value `λ = 1` lies `1.3e−6`
below the upper edge, and only there does the ground state null γ₁ (2.2e−5; 0.011 at 0.99, 0.0067 at 1.01). The Euler
product's role is now a measured statement: the true coefficients hold `λ_min(x)` on the positive side of an edge they
sit on. Next: the same scan at other levels `x` (is `λ = 1` at the edge every time?), and Davenport–Heilbronn.

**The window form sees a zero off the line (2026-10-30, receipt `dh_window`, MIXED by the rule, detection unambiguous).**
Davenport–Heilbronn (no Euler product, zero at `0.8085 + 85.699i`): `λ_min = −0.70` at the window `a = 2` (`x ≈ 55`)
that resolves height 85.7, growing to `−24` at `a = 5`; its ground state has a Fourier zero at 85.708. At `a = 2`,
`L(s, χ₋₄)` and ζ sit at the float floor (`10⁻¹⁴ – 10⁻¹¹`); beyond, float64 drift (to `−1.5e−3`) breaks the registered
floor. Together with `ground_state` and `prime_weight`: `λ_min(x) ≥ 0 ∀x` is a working, falsifiable form of RH here, and
the Euler product is what holds it. The open statement is unchanged in strength; it is now localised to one eigenvalue
per window and to the arithmetic of the prime coefficients.

**The edge at every level (2026-10-30, receipt `edge_scan`, POS).** From `x ≈ 4.5` on, ζ's window form is positive only
at the arithmetic prime weights: scaling all `Λ(n)` by `λ`, the positivity set is `λ = 1 ± 1e−10` (float floor) at
`x = 7.4 … 55`; at 2.99 it was `(0.9985, 1 + 1e−6)`. This is the explicit formula in the eigenvalues — a near-null subspace
(windows whose transforms vanish at the zeros) on which the prime part is indefinite — not an extra mechanism: positivity
is a measure-zero condition on the prime coefficients, met exactly by the arithmetic ones; RH says they meet it at every
level.

**The photon pays for exactly one negative direction (2026-10-30, receipt `photon_index`, POS).** ζ's window form minus the
pole square has exactly one negative direction at every level x = 2.99 … 54.6 (−2.2 → −11.2), and with the pole square the
form is PSD: a Pontryagin Π₁ form plus the photon square — the photon (pole, γ = ±i/2) is the single Wick-rotated angle,
all other angles real. Controls: L(χ₋₄) (no pole) index 0; Davenport–Heilbronn index 1 at a = 2 with no photon to pay;
prime weights off by 1e−6 add negative directions (2, or the whole pocket, 16). Matches the compiled Lean door
`zeta_ne_zero_of_photon_double`; consequence of RH, measured, not proved.

**Positivity only at the arithmetic lattice angles (2026-10-30, receipt `jitterbug`, POS).** Sweeping the lattice angle
from 90° (square, `4ζ·L(χ₋₄)`) to 60° (hexagonal, `6ζ·L(χ₋₃)`) along `x² + t·xy + y²` (Tom: "dynamic geometric like the
jitterbug"): the Epstein window form stays at the float floor at the class-number-one (arithmetic) angles and goes negative
at generic angles once the window resolves their off-line zeros (2/19 at a = 1.5, 16/19 at a = 2, 19/19 at a = 2.5, down to
−11). Post hoc: the band of angles keeping positivity around each arithmetic point shrinks like `e^{−2a}`. The geometric
twin of `edge_scan`: positivity is a measure-zero condition, met exactly at the arithmetic points.

**The photon norm is never the obstruction (2026-10-30, receipt `photon_norm`, POS).** Splitting `W = F + 2M₀M₀ᵀ` (Tom: "the
photon norm in lean with jitterbug"): for ζ at x = 2.99 … 54.6 the photon-free part (`M₀(g) = 0`) is at the float floor and the
payment is exactly ζ's own photon (ν = c_req/2 = 1.000000, saturated, no slack). Along the jitterbug every order-one failure is
photon-free (λ_free = λ_min(W), ν = ∞): no photon of any norm repairs it. Lean door (pure trio at the pin, intake
`window_doors/PhotonFree.lean`): `zeta_ne_zero_of_photonFree_and_payment` — photon window with `poleMoment = 1`, `W(e) ≥ 0`,
Cauchy–Schwarz payment, and photon-free positivity give the leaf. The missing statement is photon-free positivity, uniformly in x.

**Photon-free positivity is exactly RH, with no payment (2026-10-30, Lean, pure trio at the pin; intake
`window_doors/PhotonFreeCriterion.lean`).** The thesis knife (`ZoneTwoTaper.exists_window_weilForm_neg_taper`) builds the
negative window for an off-line zero as `annihilatorOp rs g` for any admissible root list `rs`; adding the pole point
`¼ = (0 − ½)²` to `rs` makes `poleMoment = 0` (`mellinWindow_annihilatorOp_eq_zero` at ρ = 0). Hence
`exists_photonFree_window_neg`, `photonFree_iff_rh : PhotonFreePositivity ↔ RiemannHypothesis` and
`zeta_ne_zero_of_photonFree` (the leaf from photon-free positivity alone). The only change to the thesis proof is the
exposed conclusion (3 lines). The photon is never needed: the open statement can be stated on `M₀ = 0` windows, where
`W = E + k(0)‖g‖² − 2·primeComb` (Lévy form) and the pole square is gone.

**Every door is Connes–Consani's semilocal Weil positivity (2026-10-31, dictionary; literature `connes2020weilpositivity`,
arXiv 2006.13771, Thm 1; no new computation).** Their theorem: for `g` supported in `[2^{−1/2}, 2^{1/2}]` with
`ĝ(i/2) = ĝ(0) = 0`, `W_∞(g∗g*) ≥ Tr(ϑ(g) S ϑ(g)*)` (S the Sonin projection; a sharper form allows `−c|ĝ(0)|²`,
`13 < c < 17`); in the semilocal case S = {∞} ∪ {p ≤ P} with support in `(P^{−1}, P)` they state Weil positivity implies RH.
Term by term with ours: `poleMoment g = 0` (photon-free) is `ĝ(i/2) = 0`; our level `x` (window `|w| ≤ ½ log x`,
autocorrelation `|t| ≤ log x`) is their `P`; at `x = 2` the `n = 2` comb term is `A_g(log 2) = 0` (edge of support), their
"no rational primes"; our `k(0) ≈ −5.37 < 0` is their `ĝ(0)` correction; the definite-double / square-plus / Krein /
photon doors are the shape of their `‖V g‖² = Tr(ϑ(g)Sϑ(g)*)` lower bound; `photonFree_iff_rh` is their semilocal ⇒ RH.
Normalization already matched numerically: `cand_connes` V1 (S = {∞}, Λ = 1) gives `R ≤ 0` on `{M₀ = 0, ĝ(0) = 0}`
(λ_max 2e−18), their Thm 1 in our harness. What this does **not** add: the semilocal Sonin double was already tested
(`cand_connes`, MIXED, §8): it is positive but not `W_x`, and RH sits in the bracket
`2M₀M₀ᵀ − (1/π)∫ĝĝ(σ − Θ_S')`; the base `x ≤ 2` is the band base's `hM` (open; margin `1e−3` at `1.99`). So the
doors converge because each is this one inequality; the missing mechanism is the sign of that bracket for `|S| ≥ 2`.

**Rule for what comes next** (Tom, 2026-10-30, "scattered … step back"): a direction is pursued only if it brings a
specific new mechanism for the missing statement (positivity for ζ uniform in the level); finishing pieces below the wall
(rungs, bases, certificates, ports) is recorded as such and is not progress on the leaf.

### 0.1 What stands (main @ 21c4252 + node/unit2-helpers, 2026-10-25)

Two connected components; picture in `dag/graphs/dag.svg` (regenerated from the Lean by `scripts/dag-dot.py`).

**Component 1 — the root and its first reduction (unit 1).**
```
RH.riemann_hypothesis : RiemannHypothesis                                       root; closed by its reduction
 └─ RH.riemann_hypothesis_of_zeta_ne_zero : (∀ s, 1/2 < s.re → ζ s ≠ 0) → RH    SEALED  [propext, Classical.choice, Quot.sound]
     └─ RH.zeta_ne_zero_of_half_lt_re : ∀ s, 1/2 < s.re → ζ s ≠ 0               OPEN leaf, tier Conjecture (the only sorry)
```
`lake build FinalCheck` prints `[propext, sorryAx, Classical.choice, Quot.sound]` for the root; the `sorryAx` is that leaf.
Source of the sealed node: `intake/raw/brandt_bridge/BrandtBridge/Hurwitz.lean` (one of its six declarations; the file
stays in `raw/` until the other five are processed).

**Component 2 — the forward Brandt route for the cubic L(η) (unit 2), 22 nodes, all SEALED, all
`[propext, Classical.choice, Quot.sound]`, plus (unit 2b, 2026-10-25) the 29 helper lemmas that two or more of those
solutions had each proved privately, promoted to nodes of their own (`ip_def`, `sq_pos`, `toE_apply`, `Op_*`, `mem_K*`, the
`CMStrip` theta and scale helpers, `Level.norm_coeff_le*`); 46 single-use helpers remain inline, one solution each.** Statements are for an abstract `StripTarget`, whose `L` comes from a *strong*
functional-equation pair and is therefore entire; `riemannZeta` has a pole, so **this component does not connect to the
root** (decision recorded in `dag/plans/2026-10-25_unit2_brandt_forward.md` §0; Tom chose to include it as the L(η)
component because units 3 and 4 reuse its machinery). It has **no open leaf**: the endpoint is an equivalence and neither
side is assumed; every input is a field of a structure never constructed here (`BrandtTower`, `RowFamily`, `DualRow`,
`StripTarget`) or a hypothesis of the endpoint.
```
RH.BrandtProbe.brandt_rows_zeroFree_iff        L(η) zero-free on Re s > θ  ⟺  forward Brandt levels eventually zero-free on compacts
 ├─ RH.BrandtProbe.exists_stripLevel_principal  a row family's principal row is a StripLevel of the target
 │   ├─ RH.BrandtTower.exists_level_full        a photon-orthogonal cusp vector of mass 6 is a spectral Level
 │   │   └─ RH.BrandtTower.exists_cusp_spectral_data_full   joint eigenbasis on the cusp space, weights ≥ 0, |λ_f(n)| ≤ d(n)√n
 │   │       ├─ RH.exists_joint_basis           commuting symmetric operators have a joint orthonormal eigenbasis (ForMathlib candidate)
 │   │       ├─ RH.BrandtTower.eigen_all        eigenvector at the primes ⇒ eigenvector at every n coprime to p
 │   │       ├─ RH.BrandtTower.ip_eq_inner, ip_mulVec_left
 │   │       └─ RH.BrandtTower.cusp_bound_full  Deligne at every n ≥ 1 on the cusp space
 │   │           └─ RH.BrandtTower.cusp_norm_bound   ‖T(n)w‖ ≤ d(n)√n‖w‖
 │   │               └─ RH.BrandtTower.prime_pow_norm_bound   ‖T(ℓ^k)w‖ ≤ (k+1)ℓ^{k/2}‖w‖ (Chebyshev recursion)
 │   │                   ├─ RH.BrandtTower.ip_mulVec_left     T(n) self-adjoint for the Eichler product
 │   │                   └─ RH.BrandtTower.ip_eq_inner        Eichler product = Euclidean inner product after rescaling
 │   └─ RH.CMStrip.StripTarget.a_zero           a(0) = 0 for a strong pair
 └─ RH.CMStrip.strip_zeroFree_iff_at            Hurwitz both ways on the half-plane Re s > θ
     ├─ RH.CMStrip.strip_tendsto                F_k → L locally uniformly on Re s > 1/2
     │   └─ RH.CMStrip.strip_tendsto_of_log     under the logarithmic window
     │       └─ RH.CMStrip.norm_F_sub_L_le      the explicit bound on |F_k − L|
     │           ├─ RH.CMStrip.F_sub_L_eq       the exact identity for F_k − L (three Mellin integrals)
     │           └─ RH.CMStrip.norm_theta_le    the theta tail bound 160·B·X³·e^{−Nt/2X}
     ├─ RH.CMStrip.strip_zeros_light_up         every zero of L right of 1/2 is lit by level zeros (also from strip_tendsto)
     │   ├─ RH.Hurwitz.hurwitz_ne_zero_local    Hurwitz's theorem, local form (ForMathlib candidate)
     │   ├─ RH.CMStrip.StripLevel.F_differentiableOn   F_k holomorphic on Re s > 0
     │   └─ RH.CMStrip.StripTarget.L_differentiableOn  L holomorphic on Re s > 0
     └─ RH.CMStrip.StripTarget.L_differentiableOn
```
Edges above are the `Theorems/` stubs each generated solution imports (the DAG's own record, `dag/graphs/dag.dot`).
Definitions: 11 bundles in `Definitions/Def_RH_*.lean` (Target, Theta, CMWindow_Level, BrandtTower_{Tower,Metric,Euclid},
BrandtProbe_{RowFamily,DualRow}, CMStrip_{StripTarget,StripLevel,StripTendsto}). Sources consumed:
`intake/raw/brandt_bridge/BrandtBridge/{BrandtTower,Spectral,LevelFull,StripLevel,StripTendsto,StripRow,ForwardZeros,Hurwitz}.lean`
@ 677706748; `StripRow`, `StripTendsto`, `Target`, `Level` are fully consumed and moved to `intake/processed/`
(`intake/LOG.md`). Gate A: `dag/readbacks/2026-10-25_unit2_*.md`, main 11a93ef. Gate B: main a20ad8e, tags `sealed/<id>` ×22.

**Unit 3 wave 1 (2026-10-25), the finite-level theorems, 104 nodes, all closed by generated solutions, all
`[propext, Classical.choice, Quot.sound]`, hanging below component 2.** It adds the argument principle on a rectangle for an
entire function (`RH.ArgumentPrinciple.two_pi_I_inv_mul_rectIntegral_mul_logDeriv_entire`, with `finite_zeros_rect`, Cauchy's
formula `rectIntegral_mul_inv_sub` and their API; ForMathlib candidates), the level's completed function Λ (`Lam_differentiable`,
`Lam_not_identically_zero`, Λ ≠ 0 for Re s ≥ 7/2 and for Re s ≤ A, a zero-free rectangle boundary at a good height), the left
edge (`logDeriv_Lam_left_swap`, `logDeriv_Lam_left`, `FreeItems.logDeriv_F_conductor`), the dual conductor
(`CMStrip.F_eq_conductor_form`), the Dirichlet-series pair `logDeriv_LSeries_eq_neg_vonMangoldtOf` / `vonMangoldtOf_window`,
the Theta helpers of unit 2 as nodes of their own (the unit-2 solution `F_differentiableOn` now imports
`completed_differentiable` instead of carrying them), and the Brandt positivity layer (pole-paid `pen_add_photon_nonneg`, the
Hecke relation `T_pow_mul_T_pow` at ℓ ∤ p, at most one negative eigenvalue for pencil, orbit and kernel Gram matrices, the
Eichler kernel ⪰ 0). 15 new bundles (`Def_RH_ArgumentPrinciple_Rect`, `CMStrip_{Window,Lam,Qlevel,DualTail}`,
`WeilWindow_{VonMangoldt,EtaCoeff}`, `BrandtTower_{Pencil,NegPlaneG,NegPlane,GramForm}`, `KreinLanger_{Ham,Kernel,Realisation}`);
69 single-use helpers inline; Mathlib drift repaired by recorded renames and patches in `scripts/pipeline/units/unit3.json`. No
open leaf: every input is a field of a structure never constructed here or an explicit hypothesis. Six wave-1 nodes and one
three-node cluster (`vonMangoldtOf`) stand alone until their wave-2/3 consumers arrive (`scripts/dag-dot.py`: 9 components).
Gate A: `dag/readbacks/2026-10-25_unit3_wave1.md`, main 02e189d. Gate B: branch `node/unit3-wave1`. Waves 2 and 3 (22 nodes,
bundles LevelArith, ZerosIn, Aleft, LevelInv) wait on these seals (plan `dag/plans/2026-10-25_unit3_finite_level.md` §8).

**Unit 3 wave 2 (2026-10-26), 15 more nodes closed by generated solutions, all `[propext, Classical.choice, Quot.sound]`, below component 2:** the level's arithmetic (`levelArith_one`, `abscissa_levelArith_lt`, `LSeriesSummable_levelInverse`), F′/F = −Σ Λ_a n^{−s} (`logDeriv_F_eq_vonMangoldt`, its η-shift and window forms), the finite-height explicit formula `level_explicit_formula` with `mem_zerosIn_iff`, the Qlevel zero sum (`Qlevel_eq_zero_sum`, its Re = 1 form, `Qlevel_self_re_nonneg`) and the left edge (`Aleft_le`, `hleft_of_le`, `boundary_zero_free_unconditional`), on the J2 bundles LevelArith, ZerosIn, Aleft, with 13 single-use helpers inline and no drift repair; Gate A `dag/readbacks/2026-10-25_unit3_wave2.md`, main 2d8dd9b; Gate B branch `node/unit3-wave2`; the DAG now has 5 components, and wave 3 (bundle LevelInv, 7 nodes) waits on these seals.

**Unit 3 wave 3 (2026-10-26), the last 7 planned nodes closed by generated solutions, all `[propext, Classical.choice, Quot.sound]`, below component 2:** F′/F = −Σ Λ n^{−s} with the canonical inverse (`logDeriv_F_eq_vonMangoldt_levelInv`, on the J2 bundle LevelInv), the right edge `logDeriv_Lam_right`, the four-edge explicit formula `level_explicit_formula_edges` with its conductor form, its unconditional form (hleft discharged for a ≤ A_L) and `exists_level_explicit_formula` (a good height T ∈ [T₀, T₀+1]), and `Qlevel_edges`, with 4 single-use helpers inline and one recorded rename (`logDeriv_fun_mul` → `logDeriv_mul`, N114); Gate A `dag/readbacks/2026-10-26_unit3_wave3.md`, main 5bb8f23; Gate B branch `node/unit3-wave3`; `LevelLogDeriv.lean` is now fully consumed (`intake/processed/`); unit 3's three planned waves are complete (180 statements, 5 components), and the Krein–Langer flow block is a separate addendum (`dag/plans/2026-10-26_unit3_wave4_flow_block.md`).

**Unit 6 (2026-10-26; Gate A merged after the blind read-back `dag/readbacks/2026-10-26_unit6_bessel.md`, Gate B sealed the same day), the Bessel kernel from Prove2me, 15 statements, a separate component:** the FLT ArchBessel cluster (`intake/processed/prove2me/bessel/`, plan `dag/plans/2026-10-26_unit6_bessel.md`): bundle `Def_RH_Bessel` (`besselKernel ν x = ∫₀^∞ e^{−x(t+1/t)/2} t^{ν−1} dt = 2K_ν(x)`), and integrability, the Mellin transform 2^{s−1}Γ((s+ν)/2)Γ((s−ν)/2) and its uniqueness, the index recurrence, derivative and Bessel ODE, non-vanishing, the second integral form, the Mellin transform of k_μk_ν and two Beta-type integrals; it touches no existing node; it is the component that `dag/plans/2026-10-26_lean_candidates.md` items 6 (the Mellin–Bessel identity, definitional here) and 5 (the sharpened error bound, not yet stated) need, and the Lean side of hint H79; blind read-back pending. **Gate B (2026-10-26, branch `node/unit6-bessel-gateB`, not merged): unit 6 is closed — all 15 statements proved by solutions generated from the Prove2me submissions (default budget, every platform option dropped, no patch), `#p2m_type_eq` 15/15, solutions and statements all `[propext, Classical.choice, Quot.sound]`; the `sealed/<id>` tags follow the merge.**

**Unit 7 (2026-10-27; Gate A pending, branch `replan/unit7-pencil`), the Wilson pencil and Lee–Yang over primes, 21 statements, a separate component:** from OpenAI's Bridge (`openai-math/lean` @ d95f025cd: `WilsonPencil`, the elementary part of `LeeYangPrimes`, the pieces of `PhotonRenorm` and `GraphRH` they use; intake copies `intake/raw/openai_bridge/lean/OAI/Bridge/`, plan `dag/plans/2026-10-27_unit7_pencil.md`), generated by the new `gen.py` oai source kind; bundles `Def_RH_PhotonRenorm_HeckePoly`, `Def_RH_LeeYangPrimes_Sites`, `Def_RH_WilsonPencil_Pencil`, and the frozen `Def_RH_CMWindow_Level` reused. Per prime, metric positivity ⇔ Ramanujan: the companion transfer `T_λ` preserves `M_λ` up to the Hecke norm (`T_λᵀ M_λ T_λ = 2 M_λ`), `det M_λ = (8 − λ²)/4`, so `det M_λ ≥ 0` gives `λ² ≤ 8` and the site at 2 is zero-free on Re s > ½ (`ramanujan_of_metric`), and the photon λ = 3 is the one indefinite direction (`det M₃ = −1/4`). Every finite product of squeezed Euler factors is zero-free on Re s > ½ (`prod_sites`, `euler_sites_nonzero`; at every level through Deligne, `level_sites_nonzero`, `level_euler_sites_nonzero`). Not on any route to the root: finite stages only, their limit on Re s > ½ is not reached here (unit-4 tail plan §0 item 3). It is the fold at ½ in Lean: the squeezed local factor's zeros sit on Re s = ½ and nowhere to the right of it. The Gate B dry run is in the plan file. **Unit 7 is sealed (Gate B, 2026-10-27, branch `node/unit7-pencil`; Gate A merged main b51770c after the blind read-back `dag/readbacks/2026-10-27_unit7_pencil.md`): all 21 statements are proved by their generated solutions at the default budget, each statement and solution on `[propext, Classical.choice, Quot.sound]`; the `sealed/<id>` tags follow the merge.**

### 0.2 The spine and the side chains (planned)

Units 3–5 attach to the leaf `RH.zeta_ne_zero_of_half_lt_re` (unit 2 stands apart as the L(η) component, §0.1). One spine, the κ route (§7.9, §7.12.14,
§7.12.16): it is the only route in the inherited map that ends at ζ with every link proved on standard axioms except
named inputs. The other routes hang off it as side chains whose open inputs are leaves; nothing in §8 becomes a node.

| unit | content | endpoint (as it will be stated here) | open inputs → leaves | source |
|---|---|---|---|---|
| 1 | the root and its first reduction | `RH.riemann_hypothesis_of_zeta_ne_zero` | `RH.zeta_ne_zero_of_half_lt_re` (Conjecture) | Hurwitz.lean — **done** |
| 2 | the forward Brandt route for the cubic L(η) | `RH.BrandtProbe.brandt_rows_zeroFree_iff`: L(η) zero-free on Re s > θ ⟺ forward Brandt levels eventually zero-free on compacts of Re s > θ | none: the iff assumes neither side; Deligne/Ramanujan and the tower enter as structure fields, never constructed (so no Imported leaf either) | BrandtTower, Target, Theta, Level, Spectral, LevelFull, BrandtProbe, StripLevel, StripTendsto, StripRow, ForwardZeros, Hurwitz — **done, 22 sealed** (Window.lean untouched) |
| 3 | the level's explicit formula and the Π₁ certificate | `visible_on_line_of_κ`: κ ≤ 1 of the ghosted window form on a resolving span ⟹ visible zeros on the line | none new (finite statements); the argument principle becomes a reusable node | ArgumentPrinciple, LevelLogDeriv, DualConductor, LevelExplicitEdges, LevelExplicit, LeftEdge, PontryaginPencil, KreinLanger, LocalWeil, VisibleZeros (Bridge), PhotonLevelExplicit (Bridge) |
| 4 | the ζ route: photon levels → symmetric levels → `riemannHypothesis_of_kappaOne`, ported onto Mathlib's `riemannZeta * L(χ₋₃)` (§7.12.16) | RH from `PreTower` + `∀ k, KappaOne` | `symmetricLevelTower_exists` (Conjecture), `∀ k, KappaOne` (Conjecture) | PhotonTargetEta0, PhotonLevel(CM/Bound/Signal), PhotonFrontAny, PhotonContinuation, PhotonLightUp, PhotonCollective, PhotonRenorm, PhotonSector, SymmetricLevels, KappaRH, CMTower (Bridge) |
| 5 | the Weil-sectors chain and the doors | `riemannHypothesis_of_sectors'`; the Möbius, Laguerre–Pólya, spectral and corrected Lee–Yang doors | every door's input kept as a hypothesis of its node (Tom, 2026-10-25: the doors stay as nodes for an alternative path); `WeilCriterion` (Imported), `EvenSectorPositive`, `OddSectorPositive`, `MertensSqrt` (RH restated), `LaguerrePolya` membership (RH restated). **Correction (plan, 2026-10-25): `LeeYangRepresentation` is false, the thesis proves `typed_door_unsatisfiable`; the typed Lee–Yang door is excluded, the corrected doors are wave 3** | WeilParity, ScatteringChannel, FreeItems, WeilWindow (brandt_bridge); Discharged, ArchimedeanJoin, Throat, LeeYangPrimes (port pending); MoebiusDoor, LaguerrePolya, SpectralDoor, LeeYangDoor (thesis) — plan `dag/plans/2026-10-25_unit5_sectors_doors.md` |

Each unit gets a planning document in `dag/plans/` (statements verbatim, tiers, edges, axiom prints, open inputs,
processing order) before its `replan/` branch, and a rendered graph in `dag/graphs/`. The inherited §8 stays the
register of negatives and continues here; nothing recorded there is rebuilt.

### 0.4 Connections to explore (proposed 2026-10-26; nothing here is tested or written in Lean yet)

Tom, 2026-10-26: "write them down as things to explore and try in this new environment." Each item is a connection
between objects that are already proved or measured, not a new way of restating RH. Status is given as it stands; each
one that gets run becomes a receipt in `compute/` and an entry in §8 the same day, and a proved one becomes a node. They
are drawn as blue dashed edges in `dag/graphs/connections.svg`.

1. **The front law.** Below a height (5.2, 10.5, > 20 at p = 5003, 20021, 50021) the level's zeros are L(η)'s to 1e−7;
   above it, collided pairs (an L zero next to a Ward zero of E at 2 or 3). Not written: the front as a function of p from
   the level's own data (the level error against the zero gaps, the Gross weights, the Ward zeros). Status: three measured
   points; a Lean bound in the OpenAI tree only (`Front.zero_free_below_front`, √q). Test: the collision condition on the
   cached levels, and the predicted front against the measured one; a day of Sage. Why it matters: any tower needs its
   heights H_k, and this is a quantitative statement that is not RH restated.
   Run 2026-10-26 (receipt `compute/receipts/2026-10-26_front_law/`): NEG for the collision rule, TEST for the front law (corrected statement). The "5.2, 10.5, > 20" above are not measured fronts:
   5.24 and 10.48 are the formula 8√p/108 = 0.0741√p (16.57 at 50021; > 20 is the top of the 16/16 certificate box). The measured fronts are other quantities of the one level error
   E(s) = Λ_S(s) − 6Γ(s)(√p/2π)^s L(η, s) = 2C(p)·K_{s−1}(4π√p/108) (the Mellin transform of the edge theta, exact; C(p) by p mod 27): evanescent below the turning point
   t = 4π√p/108 = 0.116√p, no longer growing above it (the first-order zero displacement has median 2.6–7.7e−3 on (2X, 2X+4)); 0.0741√p is its tangent at t = 0. A close pair of the photon level Ξ_p leaves the line when the sign of the error
   closes the hump, not at half the gap, and not monotonically in p. The sealed `norm_F_sub_L_le` decays at e^{−(π/2)√p/108}, one eighth of the true exponent 4π√p/108. Hints H11, H10, H2, H79.
2. **The Ward identity joining bits 1 and 5.** The photon-eigenvalue subtraction on the tower (`PhotonWardCentering`),
   the Grassmann counterterm `exp(li(P^{1−s}))` (`WardGrassmann`) and the photon renormalisation of the levels
   (`PhotonRenorm`) are "the same subtraction in three coats, identity not yet written" (§7.5 step 3, §7.9). Status: not
   written, not tested. Test: an exact identity of Dirichlet series on the photon line, checkable in Sage at one level and
   then a Lean statement. Why: the only link between the forward objects and the one inverse object.
   Run 2026-10-26 (receipt `compute/receipts/2026-10-26_ward_identity/`): NEG as stated; the exact identity 1 − p^{1−s} = −(s−1)∂ₛK_{log p}(s) is what joins bits 1 and 5; the photon line is ζ(s)ζ(s−1)(1 − p^{1−s}) with no pole at 1.
3. **Gross–Waldspurger.** The level weights `w_f = |⟪P_η, f⟫|²/‖f‖²` are central values `L(f ⊗ θ_η, 1)` up to explicit
   factors, nonnegative with one root number. Status: measured on 2026-10-18 (Ch7 Link 14b) but the cited script
   `defect_picture/cm_touch.sage` exists nowhere in the trees (intake MANIFEST), so there is no receipt; in Lean the
   weights are a structure field. Test: recompute at one level with a receipt; then the Lean statement. Why: it turns
   the level's function into a positive combination of `L(f, s)` with a common sign, the Davenport–Heilbronn shape that
   the collided pairs show.
   Run 2026-10-26 (receipt `compute/receipts/2026-10-26_sector_split/`: the η row split by the Fricke involution W = B(p) into its two root-number sectors): the weights are nonnegative with Σ w_f = 6, and Gross's vector e_D has weight exactly 0 on the W = −1 (root-number −1) forms at 167, 1013 and 5003; but the η row's own mass is 3 / 3 on the two root numbers, so "a common sign" holds for e_D and not for the η row, and the one-root-number sectors are not Davenport–Heilbronn up to t = 40 (NEG; §8 2026-10-26, with the FIX that supersedes the "common sign" clause). The central-value identity w_f ∝ L(f ⊗ θ_η, 1) was not tested.
   Run 2026-10-26 (receipt `compute/receipts/2026-10-26_gross_waldspurger/`, hints register C5): the weights are central values in the corrected form w_f(P_η) = (2π√108/p)·L(f ⊗ ρ_η, 1)/L(Sym²f, 2), tested at 167 and 197 (to 1e−7 and 1e−5), with root number +1 for every f; so the η weights are **not** zero on the root-number −1 forms (the golden pair 2.1708, 0.8292), and the vanishing that was measured on 2026-10-18 is Gross's vector on the trivial class-group character, reproduced with a receipt at D = −3. The Davenport–Heilbronn reading at the 5003 strip zeros is NEG (no few-term concentration). NEG as registered on (a) second clause and (b); §8 2026-10-26, with the FIX that adds the reason to the "one root number / common sign" supersession of `sector_split`. The connection the run suggests is item 7.
4. **The thesis's Krein space against the pencil Π₁.** The Π₇ energy form `⟨x, Sy⟩` at 167 with the golden pair across
   the sign (§7.12.15) and the pencil metric with the photon as the one ghost (`PontryaginPencil`): same family, two
   metrics, no written relation. Status: prose only. Test: part D of the fitted-generator experiment
   (`exp_hecke_generator`, running 2026-10-26): how W acts on the fitted generator in each metric.
   Answered 2026-10-26 (receipt `compute/receipts/2026-10-26_hecke_generator/`): W neither commutes nor anticommutes with the
   fitted generator (as a random operator), every Hecke element on the cyclic space commutes with W; the pencil Π₁'s ghost (the
   photon) is ≈ 500× too light to be the pole.
   Run 2026-10-26 (receipt `compute/receipts/2026-10-26_fricke_parity/`, hints register C3): how W splits the η row. S = s⁺ + s⁻ and D = s⁺ − s⁻ exactly (D is the W-weighted trace); both Fricke sectors of the η orbit are ghost-free in the pencil metric (the photon is W-even and absent from P_η); the Fricke-parity Gram recipe `FrickeParityGram` is false at 1013, 5003, 20021 (rank 15 against M ≤ 8); NEG as stated (§8 2026-10-26).
5. **The (p, k) joint limit.** The pencil polynomial is the Eichler–Selberg weight generating function (proved,
   `weight_aspect` (1)); the thesis's receipts 220/221 put the first appearance of the pole and the archimedean term in
   the joint limit over level and weight. Status: the weight aspect at fixed p is closed negative for the family sum
   (§7.12.10); the joint limit was never set against the dual-side conductor result (`F_eq_conductor_form`). Test:
   reading 220/221 first, then `arch` of the joint limit against `arch_108` on the spans.
6. **The coincidence of 6.** OpenAI's sextic gain `1/6`, the motive's critical line `7/12`, the six units of `ℤ[ω]`, the
   mass `Σ_f w_f = 6` (§7.5 hints). Status: untested. Test: cheap; one object explaining all four, or nothing.
7. **The level function as a twisted harmonic first moment** (from the `gross_waldspurger` run, 2026-10-26; a connection to explore, nothing
   proved; hint H78). With the weights w_f = (2π√108/p)·L(f ⊗ ρ_η, 1)/L(Sym²f, 2) (item 3), the level's function is 𝒮_p(s) =
   (2π√108/p)·Σ_f [L(f ⊗ ρ_η, 1)/L(Sym²f, 2)]·L(f, s), and the Deuring window S(n) = 6a_η(n), n < p/108, says that the twisted first moment
   equals its main term with no error term below the Gross–Zagier norm p/108; the first error term is the ideal count D(N₀) = 2·r_K(108N₀ − p).
   Status: the weight identity is tested at 167 and 197; the moment reading is a conjecture (the exact averages of Michel–Ramakrishnan and
   Feigon–Whitehouse are the likely source, the papers were not checked), the k ≥ 2 terms of the error are not pinned down, nothing connects the
   moment to where the zeros are, and the Lean carries none of it (`exists_cusp_spectral_data_full` has no W eigenvalue or L-value, `DualRow`'s D is
   not tied to the weights). Test: pin the k ≥ 2 terms (the Möbius correction for non-optimal embeddings) at the 174 surveyed primes, then read the
   exact-average theorem against the 167, 197 data; a day of Sage and a reading. Why: it would make the window, the Fricke dual and the positivity
   one object (S₃ on the three CM points plus Waldspurger with sign +1) instead of three inputs.
   Run 2026-10-26 (receipt `compute/receipts/2026-10-26_far_left_zeros/`, branch `exp/far-left-zeros`, from item 10): I5, D(n) = 2·r_K(108n − p), holds for every n ≥ N₀ with 108n < 2p at the cached levels 5003, 20021, 50021 (46, 185, 463 values, 0 mismatches; r_K against Sage 0 mismatches), not only at the first window break; for Re w ≥ 8 the first error terms (the ideal counts of ℤ[ω]) are the whole dual series, so the far-left zeros of Λ_S are the zeros of Σ 2r_K(108n − p) n^{−w} (item 10). The k ≥ 2 terms (n ≥ 2N₀) are still not pinned down, and P2 shows they are not needed for Re w ≥ 8. H78 gains a line. §8 2026-10-26 `far_left_zeros`.
   Run 2026-10-27 (receipt `compute/receipts/2026-10-27_link5/`, branch `exp/link5`, from item 12): the error terms of the moment, the ideal counts D(n) for n ≥ N₀, are exactly the dual remainder that the level's own window form carries (comb_D^rem); on window spans they carry the finite level's off-line zeros and give Q_level 2–4 negative squares where any pencil Gram has at most one (κ = 3, 2, 3, 1, 2, 0 on the six 5003 spans); nothing in the moment reading reaches them. H78 unchanged. §8 2026-10-27 `link5`.
8. **The edge shells.** (Found 2026-10-26, receipt `compute/receipts/2026-10-26_front_law/`.) The edge theta of the η row, θ_S − 6θ_target, is
   t⁻¹ Σ c_jm(p) e^{−(2π√p/108)(jt + m/t)} over shell norms 1, 4, …, with c₁₁ = ±κ(p mod 27)·√(p/108) for every character row; the leading shell gives the Bessel front law
   E = 2C·K_{s−1}(4π√p/108) (to 1e−6…1e−9 at N ≥ 185), the pair (1, 4)/(4, 1) the p-independent nodes of Im E at t = πk/log 2, and |C|/√(p/108) was predicted from p mod 27 at six
   unseen levels to 5 digits. Status: measured, not derived; c_jm, κ and the sign of C are not read off the quaternion lattice (the coset decomposition of O ⊃ ℤ[6ω] ⊕ ℤ[6ω]j), the shell set rests
   on one node frequency, and nothing is said about zeros above t = 40 or about RH. Test: derive c₁₁, κ(p mod 27) and the (1, 4) coefficient from the lattice; then the Lean statements
   ∫₀^∞ t^{s−2}e^{−X(t+1/t)} dt = 2K_{s−1}(2X) and a `norm_F_sub_L_le` with rate e^{−4π√p/108}. Why: it would give the heights H_k a tower needs as a function of p (≈ 0.116√p·u*, not 0.074√p)
   and the sign condition for collisions. Hint H79.
   Run 2026-10-26 (receipt `compute/receipts/2026-10-26_shell_lattice/`, from item 9): c₁₁, κ(p mod 27), the sign of C and the (1, 4)/(4, 1) pair are now derived from the CM(−108) quaternion lattice: c₁₁ = 4√(p/108)·cos(πb/27),
   b² ≡ −p (mod 27), b ≡ (p−1)/2 (mod 2); c₁₄ = 8√(p/108)·cos(2πb/27), c₄₁ = −c₁₄/2; exact at 13 levels and at 503/503 holdout primes; the shell set is the set of values of the disc −108 forms (no (1, 3) shell: the conductor 6 of ℤ[6ω]);
   the edge is the half-Poisson of the Hom lattices between the CM cells, a signature-(2,2) Siegel theta. Open: the general c_jm (H81). §8 2026-10-26 `shell_lattice`.
   Run 2026-10-26 (receipt `compute/receipts/2026-10-26_w_in_strip/`, branch `exp/w-in-strip`, Tom's "w in the strip should be obvious is the connextion holds"): the ι-even and ι-odd parts E± of the edge (closed forms g± from the `fricke` field; E₊ = Re E, E₋ = i·Im E on Re s = 1 to 3e−13) are NOT line-zeroed in the strip: E₋ at 5003 has an off-line pair at 0.0425 + 32.8794i inside 0 < Re s < 2, 0 < t ≤ 40, and at 20021 from t = 55.5; Pólya protects one shell (2C·K_{s−1}(2X); 2Δ·sinh·K_{s−1}(4X)), the (1,4)/(4,1) pair's 2^{±(s−1)} breaks it for the sums. Below the turning point the level's off-line zeros are the balance Φ + E₊ = 0 (H82). H79 gains a line. §8 2026-10-26 `w_in_strip`.
   Run 2026-10-26 (receipt `compute/receipts/2026-10-26_diagonal_shells/`, branch `exp/diagonal-shells`, Tom's "is 5 at where they swap?" and "run it"): the ι-fixed shells of the edge (the diagonal j = m of the coefficient table) are NOT the single shell (1,1): c_jj ≠ 0 for the 14 values j = 1, 7, 13, 19, 25, 31, 37, 43, 61, 67, 73, 79, 91, 97 ≤ 100, exactly at 19 levels (all 18 classes of p mod 108), c_jj = λ(j)·σ_j(c₁₁), λ multiplicative; the exact zeros of the table follow one frozen rule (c_jm = 0 ⇔ (2|j and 2|m) or (9|j and 9|m) or j = 27 or m ∈ {16, 49, 64, 81}, 194 of 729 cells, a class-group cancellation Q₀ = Q₁ = Q₂); 5 is never a shell index and c_{25j,m} = c_{j,25m}; the swap ratio c_{m,1}/c_{1,m} is −2 or +1 by the cubic character of 2. H79, H81, H82 gain a line, H83 new. §8 2026-10-26 `diagonal_shells`, with the FIX.
9. **The two shells are one conjugation: the same at the real place, different over ℚ.** (Tom, 2026-10-26: "they are different or the same
   thing seen different?"; written down before the test, after the thesis read `compute/receipts/2026-10-26_front_law/THESIS_READ.md`.) The run's
   involution exchanges the exponents of e^{−X(ju + m/u)} keeping jm fixed: the swap of the two null coordinates of a split form, the conjugation of
   ℚ ⊕ ℚ. The thesis's involution is the Galois map √5 ↦ −√5 swapping the conjugate norms 6 ± 2√5 with product 16: the conjugation of ℚ(√5). Since
   ℚ(√5) ⊗ ℝ = ℝ ⊕ ℝ through the two real embeddings, Galois conjugation IS the swap of the two factors, so over ℝ the two involutions are one map,
   the exchange of the two null lines of a Lorentzian plane; in both the even part is the symmetric combination and the odd part the antisymmetric
   one, and the −1 sector lives in the odd part. Over ℚ they differ: the run's algebra is split (j, m rational, present at every level); the
   thesis's is ℚ(√5), non-split, and meets the W = −1 sector only at 167, where the golden pair fills it by dimension (`gross_waldspurger`). The
   thesis's Euclidean/Lorentzian dictionary (rational shell ↔ Euclidean, golden shell ↔ Lorentzian; Ch.4 §4.5.2c, a proposal) becomes concrete here:
   the CM window is the definite part (ℚ(ω) imaginary quadratic, weight-1 theta), the edge shells the indefinite part (a two-sided exponential is the
   theta of a split rank-2 form; its Mellin transform is K-Bessel). That change of signature is what a Wick rotation is; the thesis attached the
   word to the Galois map, and the right map was W. **Test (the pencil, `compute/`):** derive the edge theta at 167, 1013, 5003 from the quaternion
   order over the CM(−108) points by script 70's method (`thesis_final/16_riemann_hypothesis/sage/70_poisson_dual_is_fricke.sage`: dual Hom lattices
   = Fricke partners by exact isometry); exhibit the split rank-2 sublattice whose norm form is jm (or show there is none); read c₁₁, c₁₄ − c₄₁ and
   the sign of C from it and compare with the measured values; decide whether a (1, 3) shell exists for a lattice reason (if the shells are ℤ[ω]-ideal
   norms it should, at argument 2√3·X with nodes at 2πk/log 3, and it is not seen); and whether κ(p mod 27) is the cubic residue symbol of p. If the
   coefficients come out of the sublattice, the two pictures are one object; if not, they share only the real-place shadow. **Lean candidates**, ranked
   in `dag/plans/2026-10-26_lean_candidates.md`. Hint H80.
   Gate A 2026-10-26 for candidates 1, 3, 2, 4 (six statements, `by sorry`) is on branch `replan/shell-swap`, awaiting the blind read-back and Tom's merge.
   Run 2026-10-26 (receipt `compute/receipts/2026-10-26_shell_lattice/`, branch `exp/shell-lattice`): NEG for "the same thing seen differently", TEST for the lattice. The edge θ_S − 6θ_η is the half-Poisson summation, in the CM plane only, of the 9 Hom lattices between the
   three CM(−108) cells (a signature-(2,2) Siegel theta over ℚ(ζ₅₄); j = the J-plane norm in units p/108, m = the dual CM-plane norm); there is no split rank-2 sublattice with norm form jm; ℚ(√5) never occurs (5 is inert in ℚ(ω)); the planes of single terms are split over ℚ only when jm is a
   square, so the run has both kinds; the real-place coincidence is generic; the map exchanging the planes is Fricke/Poisson, not Galois. κ(p mod 27) = 4|cos(πb/27)| is not the cubic residue symbol; there is no (1, 3) shell (the conductor 6). H80 → TOUCHED NEG; H81 new. §8 2026-10-26 `shell_lattice`, with the FIX.
   Run 2026-10-26 (receipt `compute/receipts/2026-10-26_w_in_strip/`, branch `exp/w-in-strip`): "W in the strip" (ι = W = s ↔ 2 − s on the edge) tested as "the W-parity parts of the edge are line-zeroed": NEG for the claim (E₋ at 0.0425 + 32.8794i at 5003 inside the box; E₊ at −0.0136 + 31.2113i at 20021, 0.0136 outside), TEST for the closed forms and the line test; the sectors Λ± and the random rows are line-zeroed (65/65), the edge parts E± = Λ± − Φ± are not. H80 gains a line (status unchanged). §8 2026-10-26 `w_in_strip`.
   Run 2026-10-26 (receipt `compute/receipts/2026-10-26_diagonal_shells/`, branch `exp/diagonal-shells`): "is 5 at where they swap?" — yes: 5 lives only on the swap's fixed locus (5 never a shell index, 25 crosses the swap at no cost, the pair (1,25)/(25,1) is ι-symmetric, the ι-fixed (25,25) = σ₂₅(c₁₁) ≠ 0); no √5 (the coefficients stay in ℚ(ζ₂₇)⁺, 25 acts through σ₅ ∈ Gal(ℚ(ζ₅₄)/ℚ)). The cubic residue symbol of 2 decides whether a swapped pair (1,m) is ι-odd. H80 unchanged (TOUCHED NEG). §8 2026-10-26 `diagonal_shells`.

10. **The far-left zeros are the ideal-count series, and they should march left with p.** (Tom, 2026-10-26: "is the far left windows just 2 and 3", "write it up in the notes unless you can find something else that connects"; written before the test.) The dual-remainder run (receipt `compute/receipts/2026-10-25_dual_remainder/`) found that the window form is made indefinite by the far-left zeros of Λ_S (at 5003: 34 zeros with Re s between −3 and −18 at heights 78–3400, the one at −12.20 + 145.6i alone weighing 8e13 on the cosine span), which are the mirror under s ↦ 2 − s of the zeros of the dual function P_D(w) = Σ_n D(n) n^{−w} at Re w ∈ [5, 20]. They are not the Ward zeros at 2 and 3. Connection: for Re w large the dual series is dominated by its first terms past the window, and those are exactly the ideal-count law of `gross_waldspurger` I5, D(n) = 2·r_K(108n − p) for 108n < 2p (`compute/receipts/2026-10-26_gross_waldspurger/`), so the obstruction should be computable from the ideal counts of ℤ[ω] alone, with no Brandt data. Prediction: the far zeros sit where consecutive terms balance, Re w ≈ N₀·log|D(n+1)/D(n)| with N₀ = ⌊p/108⌋ + 1 and height spacing ≈ 2πN₀, so they scale with N₀, i.e. march left linearly in p, and their window weights e^{|β−½|L/2} grow with p: the obstruction worsens, it does not thin. Test (the pencil): at 5003, locate the zeros of P_D for Re w ∈ [5, 20], Im ≤ 1200 (a) from the cached D row (reproducing the receipt's 23 zeros), (b) from the I5 terms alone (n < 2N₀), and compare; then at 20021 and 50021 (cached rows) check the scaling of Re w and of the height spacing with N₀. If (b) reproduces (a), the obstruction is an elementary object: the Dirichlet series of the ideal counts of 108n − p. Hint H84.
   Run 2026-10-26 (receipt `compute/receipts/2026-10-26_far_left_zeros/`, branch `exp/far-left-zeros`, Tom's "is the far left windows just 2 and 3"): VERDICT positive for the connection, NEG for the quantitative prediction. (a) and (b) agree: at 5003 the cached row has exactly the 23 zeros of the `dual_remainder` receipt in [5, 20] × (0, 1200] (reproduced to 1.2e−13, none missed there) and the I5 series alone (30 terms, no Brandt data) has exactly 23, each with Re w ≥ 8 within 0.025 of a zero of the row; at 20021 and 50021 the match is 1.2e−5 and 3.7e−5 for Re w ≥ 19.8 / 20. NEG: "Re w ≈ N₀·log|D(n+1)/D(n)|" (1 of 23 zeros within 0.5), a height spacing ≈ 2πN₀ (52 against 295 at 5003) and "march left linearly in p" as registered (P3a: median Re w 7.35, 7.66, 8.62; P3b PASS at 20021, FAIL at 50021, where the class m₀ = 91 = 7·13 puts the zeros near the line); the polynomial approximation in e^{−w/N₀} at 5003 is NEG. In their place, a law per residue class m₀ = 108N₀ − p: with τ = w/N₀ the zeros converge, with error ∝ 1/N₀, to the zeros of Q_∞^{(m₀)}(e^{−τ}) = Σ_k r_K(m₀ + 108k) e^{−kτ}/r_K(m₀), the m₀ mod 108 component of the weight-1 theta series of ℤ[ω] (identification checked only through r_K; a proof sketch assuming I5 for every p). The dominant window weight is 8.3e13, 1.1e114, 4.5e113 at 5003, 20021, 50021: the obstruction does not thin and is not monotone in p. Not the Ward zeros at 2 and 3. H84 → TOUCHED, H78 and H82 gain a line, H85 new. §8 2026-10-26 `far_left_zeros`, with the FIX.
   Reading note (nothing superseded): `TowerProbe.visible_zero_le` assumes `0 ≤ β` (§7.12, l.2539 at f9326ca, "which these zeros violate"); by the limit law the zeros of Λ_S reach Re s ≈ 2 − c(m₀)·N₀ at every large p (zero-free bound −27.3, −114.3, −159.6 at the three levels), so the hypothesis fails at every large p and not only at 5003.
   Run 2026-10-27 (receipt `compute/receipts/2026-10-27_link5/`, branch `exp/link5`, from item 12): the far-left zeros are the bulk of the defect of the level's window form. The 34 located zeros alone account for R_level = Q_level − Q_η to 2.4e3 out of 1.5e13 on the cosine span of support (log N)/2 at 5003 (13 out of 2.0e5 at a quarter of that), carry its first two negative squares (κ(Q_η + Z_far) = 2, 2, 2, 1, 2, 0 against κ(Q_level) = 3, 2, 3, 1, 2, 0), and at fixed support the form's most negative eigenvalue goes 1e2 → 1e14 → 1e3 (cosine, a = (log 46)/8) and 2e5 → 2e35 → 4e11 (a = (log 46)/4) from 5003 to 20021 to 50021, following the class m₀ (post hoc, not tested on another level). The reading note stands. H84 and H85 gain a line. §8 2026-10-27 `link5`.
   Run 2026-10-27 (receipt `compute/receipts/2026-10-27_positive_chase/`, branch `exp/positive-chase`, from item 14): I5's accuracy is the limit of the Brandt-free subtraction. The ideal-count zeros sit within δ ≈ 1e−3 … 4e−5 of the true far-left zeros and the window weights are 1e13 … 1e80, so removing the I5 dual remainder from the level's window form leaves a positive form only at a = (log 46)/8 (5003, 20021, 50021) and resolved negative squares from (log 46)/4 up (−14.19 at 5003, −8.8e19 at 20021, −105.5 at 50021) and at 12 of 17 class levels at their own L/2; a third family of shallow zeros at Re s ≈ −1 … −2.3 (heights 10–40) lies outside I5's range Re w ≥ 8; the 50021 weight 4.5e113 stands (the open check is closed). H84 and H85 gain a line. §8 2026-10-27 `positive_chase`.

11. **Positivity in a lifted variable: the local-smoothing shape against our obstruction.** (From the OpenAI preprint "Local
   smoothing for the Euclidean wave equation" (2026-10-25), `literature/papers/openai2026localsmoothing.md`, shared by Tom
   2026-10-26; an assessment written before any test.) That proof obtains positivity not in physical spacetime, where the
   stress tensor of a wave need not be positive, but in a lifted space with imaginary auxiliary coordinates: an imaginary
   displacement along a light ray gives each mode a Gaussian weight in direction, the modes are summed before squaring so
   interference survives, and the continued wave yields a Gram tensor that is positive semidefinite with divergence-free
   columns (positivity plus a conservation law), paired with a Monge–Ampère cofactor to integrate by parts; Kaiser's
   construction (their ref. [41]) integrates a conserved vector over imaginary displacements to get a nonnegative density.
   Our window positivity fails to be uniform in p in the physical variable because the far-left zeros of Λ_S, the
   ideal-count series (item 10, H85), enter the window form with weights e^{|β−½|L/2}. Connection to explore: integrate the
   level's window form over imaginary shifts (the bridge's `CMShift`, s ↦ s + iT; the Wick strand, H59; "complex time",
   H7) with the Gaussian weight the continuation supplies, and ask whether the resulting density is nonnegative while the
   far-left zeros' contribution is suppressed by that weight; and whether a conservation law in p (the conserved index κ,
   C1, found automatic on its own) has content once paired with the lifted positivity. Test: with the dual_remainder
   machinery and the located far-left zeros, compute the single-zero weights under the shifted-and-weighted window at 5003
   and 20021, pre-registered reading: the dominant far-left weight drops below the on-line content; refuted if the weight is
   unchanged or the on-line content is suppressed first. Nothing in the preprint is importable (Euclidean harmonic analysis,
   nothing on zeros); only the shape. Hint H86.
   Reading (2026-10-27, from the `link5` run, item 12; a reading, not a test): no pencil refinement can remove the far-left zeros' contribution to the level's window form (every pencil Gram has at most one negative square, so every refinement is bounded below by −λ₂(Q_level)), and the Weil form that drops them (the limit-compatible form of item 12) is not a pencil statement. The lifted-variable route here changes the weights the test functions give the zeros (the imaginary shift's Gaussian) and not the identification of the level's own form with a pencil Gram, so it is the remaining route in the record that does not go through that identification. Untested; H86 stays UNTESTED.

12. **Link 5: the pencil Gram against the level's own Weil form.** (Tom, 2026-10-27: "are you sure it fails or not done properly ... we I bleive showed that weights cancel in total, and rleated that to the kriene and stuff", then "so can't you refine and test and make this fit"; the arrow named missing in §7.9 / §7.13 and in the hand-over of 2026-10-26, written down before the test.) The argument, in five steps. (1) The Brandt module with the pencil form `pen ℓ` is a Pontryagin space of index 1, the photon the one ghost (inertia (H − 1, 0, 1); sealed, `RH_BrandtTower_pen_*`). (2) Any Gram matrix of vectors in it has at most one negative square (`pencilGram_card_negEigen_le_one`, sealed). (3) The level's own explicit formula equals L(η)'s term by term once the dual remainder is used (`level_explicit`, §7.12.10 (vi)): the conductor, the Γ-shift and the second comb copy cancel ("weights cancel in total"). (4) So the level's pole-free window form Q_level on a span would be such a Gram, κ(Q_level | span) ≤ 1 (`poleFreeForm_noNegPlane_of_pencilGram` takes the Gram as its hypothesis). (5) The levels converge to L(η) on compacta (sealed) and κ ≤ 1 is closed under limits, so the target's form would have κ ≤ 1 and, being pole-free, κ = 0: GRH for L(η) on every span.
   **Result (receipt `compute/receipts/2026-10-27_link5/`, branch `exp/link5`): NEG, and structural.** Step (3)'s cancellation is TEST (the conductor term is log(p/108N₀) = −0.0145 / −0.0033 / −0.0018 at 5003 / 20021 / 50021, the Γ-correction and the second comb copy are O(1)), but the dual remainder carries, besides these, the finite level's off-line zeros (34 located far-left zeros and the off-line strip zeros), a window test function weights them exponentially, and the passage from (3) to (4) fails: on the same spans, with the dual in, Q_level has κ = 3, 2, 3, 1, 2, 0 negative squares on the cosine / thesis spans of support (log N)/2, (log N)/4, (log N)/8 at 5003 (up to 4 at 20021 on fixed supports; Q_η is positive definite on all of them), against at most one for any pencil Gram. By Sylvester on `pen ℓ` the Lean hypothesis (some vec with matForm Q = gramForm (pen ℓ) vec) is exactly κ(Q) ≤ 1 (photon-free vectors: Q ⪰ 0), so it is false on 4 of 6 spans at 5003 for every ℓ and every vec, with minimal defect −λ₂(Q_level) = 7.2e5, 4.5e4, 24.6, 2.3 on the false spans (photon-free: 1.5e13, 1.5e12, 2.0e5, 7.7e3, 55 on five). The two derived refinements (the Fricke-twisted pencil, the conductor-normalised pencil) are bounded below by the same −λ₂ and do not fit; at fixed support the level's form does not converge to Q_η as p grows, so step (5) has nothing to act on (the sealed convergence is of the functions on compacta, not of their Weil forms on window spans). Status: measured at three levels on two span families at three supports, the η row only; the Pontryagin-form argument (F2: κ(Q_level | V) ≤ the number of off-line pairs, attained on rich spans of any support) is derived, not tested beyond these spans.
   **What would have to change:** a positive form on the Brandt side whose limit is Q_η but which is not the level's Weil form (built from L(η)-compatible data only). The limit-compatible form Q_η + (Z_strip,level − Z_η), both zero sums cut at the same height (40), is positive definite on all 6 spans at all 3 levels (the strip correction never points along Q_η's small directions; registered prediction: indefinite, failed) but is not a pencil statement, and its positivity amounts to GRH for L(η) on the span; a statement that keeps the level's own form needs test functions that kill the far-left zeros (Gaussian-type, §8 2026-10-26 audit) and then says nothing about zero location. Hint H87.
   Run 2026-10-27 (receipt `compute/receipts/2026-10-27_positive_chase/`, branch `exp/positive-chase`, from item 14; a reading note, nothing superseded): "the level's form does not converge to Q_η as p grows" is a statement about Q_level (every zero of Λ_S) and stands; the truncated form Q^(X) (the zeros with Re s > 2 − X, from the prime side) does converge to Q_η on fixed spans (λ_min at a = (log 46)/2, X = 3.5: 5 % → 1.3 % → 0.3 % from 5003 to 50021) and is positive definite on 20 levels (all 18 classes) at X = 2.5, a ≤ (log N)/2, so step (5) has something to act on for Q^(X); it is positive by observation, not by construction, and is not a pencil Gram. H87 gains a line. §8 2026-10-27 `positive_chase`.

13. **Reflection positivity: what Bałaban's programme says link 5 needs.** (Tom, 2026-10-27: "any connection to babalans work on QCD yangmills"; the orchestrator's reading, written before any test. The record's earlier Bałaban references are on the physics side only: new-physics `fresh_start/46_…` and the old framework's `BALABAN_CONNECTION.md`, thesis `Refs/papers/jaffewitten2000.md`, and the OpenAI O(3) / O(4) two-dimensional preprints in `openai-math/preprints/`, which build on his localized effective actions and constrained variational method.) Weil's form is built from g ∗ g̃ with g̃ the reflection of g, and here the reflection is W, the functional-equation involution s ↔ 2 − s, which acts on the edge as u ↦ 1/u (front_law addendum). Osterwalder–Seiler reflection positivity has the same structure; it is closed under limits, and Wilson's lattice action is reflection-positive at every lattice spacing by construction. Link 5 (item 12) failed because the record has two finite objects, each with half the requirement: the level's own Weil form converges as a function but is not positive (κ = 2–4), and the pencil Gram is positive by construction but its limit is 0.60–0.96 from Q_η. Constructive QFT needs one finite object with both properties; in those terms the question is whether there is a "Wilson action" for L(η)'s Weil form on the Brandt side: a finite form, reflection-positive with W as the reflection, converging to Q_η on fixed spans. Bałaban's own contribution is the other half: bounds uniform across scales from a multiscale split into small-field regions and rare, exponentially suppressed large-field regions with localized effective actions. The edge has that shape (explicit; exponentially small below the turning point 0.116√p; organized in shells at Bessel arguments 2X√(jm) with closed-form coefficients; shell_lattice, diagonal_shells), and the chase of 2026-10-27 tests whether the edge is the only large-field contribution. Test (to register before running): build W-reflected Gram forms from the CM theta of the window (the definite half of the half-Poisson split) and ask (a) whether they are positive by construction, (b) whether they converge to Q_η on fixed spans as p grows, (c) how far they are from the limit-compatible form. Caveats: the Yang–Mills mass gap is itself open and Bałaban's 4D result is ultraviolet stability, not the full continuum construction; the analogy sets requirements, it does not supply the construction. Hint H88.
   Run 2026-10-27 (receipt `compute/receipts/2026-10-27_positive_chase/`, branch `exp/positive-chase`, from item 14): the chase's answer to "whether the edge is the only large-field contribution" is no, as one computable object: the large-field part (the zeros of Λ_S left of Re s = −½) has three families (the deep far-left zeros, ideal-count in location only to δ ≈ 1e−3 … 4e−5; shallow band zeros at Re s ≈ −1 … −2.3, not ideal-count; the level's strip zeros from a ≈ 2.49 at 5003), but as a set its removal leaves a form, Q^(2.5), that converges to Q_η on fixed spans (5 % → 1.3 % → 0.3 %) and is positive definite at 20 levels: the finite object with half the requirement exists as an observation, and the remaining half, test (a) above applied to Q^(X), is whether it is reflection-positive with W; untested. H88 gains a line. §8 2026-10-27 `positive_chase`.

14. **The truncated forms Q^(X): the level's window form with every zero left of Re s = 2 − X removed, from the prime side.** (Tom, 2026-10-27: "chas ethe positive results;; I think you're missing the headline here from the data and being too narrow"; the orchestrator's headline, written before the run (source: orchestrator, 2026-10-27, before the run): every obstruction found on 2026-10-26/27 is one explicit object, the edge θ of the η row, and with it removed positivity holds everywhere tested. Receipt `compute/receipts/2026-10-27_positive_chase/`, branch `exp/positive-chase`, verdict PARTIAL.) **Definition.** On the η row of the Brandt level p ≡ 2 mod 3 (S the row, D the Fricke-dual row, P_D(w) = Σ_{n ≥ N₁} D(n) n^{−w}, N₁ the first n with D(n) ≠ 0, so R_D = P_D/(D(N₁)N₁^{−w}) − 1): for X > 2, Q^(X) := arch_p − comb_S − log N₁·A₀ − I_X[−(log(1 + R_D))′], where I_X is the contour integral along Re w = X against the window transform. By the residue theorem this is exactly the sum Σ ĝĝ over the zeros of Λ_S with Re s > 2 − X, at every height, with no zero list and no height cut, and it needs the full dual row (the quaternion Hom-lattice thetas of the three CM cells, as every cached row was built; no Brandt matrix, but not the ℤ[ω] ideal counts alone: that Brandt-free-in-the-strong-sense twin Q^(X)_I5 is positive at X = 3.5 with λ_min 0.27–0.41, far from Q_η and not the Weil form of anything, so no evidence). **Result (partial).** (1) *The positive statement.* For the 20 levels p = 1013, 1019, 1049, 1061, 1091, 1097, 1103, 1109, 1151, 1163, 1181, 1187, 1193, 1283, 1361, 1571, 1889, 5003, 20021, 50021 (all 18 classes of p mod 108; 167 has N = 1, no window) and the cosine-16 and thesis-6 spans of support a ≤ (log N)/2 (at 5003 also every a ≤ 2.30, at 20021 and 50021 every a ≤ 3.25, thesis; cosine to its precision floor), Q^(2.5) (every zero of Λ_S with Re s > −½ kept) is positive definite and λ_min(Q^(2.5)|V) = (0.82 … 1.20) × λ_min(Q_η|V) (68 cases at the 17 class levels; the half-row tail changes it by ≤ 5e−7 relative). One undecided case: 50021, own (log N)/2, cosine, at the float floor (the thesis span there is positive definite, 2.099e−7 against 2.12e−7). It fails at X = 3 (1571), 3.5 (1091), 4 (5003): a third family of shallow zeros of Λ_S at Re s ≈ −1 … −2.3, heights 10–40 (−1.72211 + 39.0746i and −2.24621 + 22.8222i at 5003, −1.38138 + 10.7059i at 1091, −0.99237 + 15.2061i at 1571; post hoc), which the ideal-count series (item 10, I5 needs Re w ≥ 8) does not see, and which is the "−56.4 unlocated structure" of item 12. (2) *Convergence.* On a fixed span Q^(X) converges to Q_η as p grows: the relative difference of λ_min at a = (log 46)/2, X = 3.5, is 5.1 % → 1.1 % → 0.6 % (cosine) and 5.0 % → 1.5 % → 0.03 % (thesis) from 5003 to 20021 to 50021, and Q^(3.5) has the same inertia (positive definite) as the limit-compatible form Q_lim40 of item 12 with λ_min to ≤ 0.3 %, at 20021 and 50021 as at 5003, where the level's own form Q_level reaches −3e80. This is the half that item 12 found false for Q_level; it is true for Q^(X). (3) *The Brandt-free removal is NEG.* Q_corr = Q_level + comb_I5 (the level's form with the ideal-count dual remainder removed) is positive definite at (log 46)/8 at 5003, 20021, 50021 (λ_min 2.24, 2.25, 2.26 against Q_η's 1.96) and nowhere above: −14.19 at (log 46)/4 at 5003 (cosine), −8.8e19 at 20021, −105.5 at 50021; κ = 3 at (log 46)/2 at 5003 (−1.98e10, −3.9e5, −57.75); and indefinite at 12 of the 17 class levels at their own L/2 (cosine). The cause is quantitative: I5 places each far-left zero only to δ ≈ 1e−3 … 4e−5 (item 10) and the Weil form multiplies δ by the zero's weight (1e13 … 1e80); the pre-run estimate (residual ≈ 2a × weight × δ ≈ 1e11 at 5003 L/2) held (measured 3e11). (4) *Larger spans.* At 5003 the first failure of Q^(X) is the cosine span at a = 2.49 (−5.834e−8; −0.141 at a = 3.83; the thesis span stays positive definite to 3.83), carried by the level's strip zeros ≤ 40 (the zero side Q_lim40, computed independently, gives −5.831e−8 and −0.1406); at 20021 and 50021 no failure up to a = 3.25, and a = 3.83 is undecided (20021: −0.18 / −0.10 / −0.027 with the dual row cut at 34275 / 75000 / 150000, trending to positive definite; the earlier failures at a ≥ 2.87 were row-end tail artefacts and are retracted): the failing support grows with p, and no fixed X survives once a grows with log N. (5) *Controls.* Davenport–Heilbronn gives κ = 0 on all six spans (its off-line zeros at 85.70 and 114.16 are out of reach), so that control cannot separate; the sensitivity control shows the spans are blind to the strip: moving every L(η) zero below height 40 off the line by y is detected only from y = 0.05 at (log 46)/2, 1.5 at (log 46)/4 and not at all up to 3 at (log 46)/8, a single zero needs y from 0.045 (the lowest) to 0.6–2.0 (heights 7–40), the level's own zeros sit at least 2.45× below those thresholds, and putting the level's own displaced zeros onto Q_η one at a time gives κ = 0 in all 240 cases. So the positivity of Q^(2.5) and Q_lim40 at a ≤ (log N)/2 is GRH(L(η))-strength numerics: it tests the removal of the far-left zeros and says nothing about the level's strip. **Lean candidates (not written, not nodes; the agent's text, Tom's call):** (a) `level_explicit_truncated`, the RH-free contour-shift identity defining Q^(X) (inputs: the residue theorem on rectangles, growth of Λ_S in vertical strips, absolute convergence of P_D for Re w > 3/2 + ε; the existing `level_explicit` is its X → ∞ case); (b) `truncated_forms_converge`: ‖Q^(X)_p|V − Q_η|V‖ → 0 as p → ∞ through p ≡ 2 mod 3 for fixed X ∈ (2, 3) (inputs: the sealed convergence of Λ_S to Φ on compacta, the K-Bessel edge bound of H79, a tail bound in height from the Fourier decay of the bump; X must stay below 3 − ε uniformly, the band zeros near Re s = −1 at 1571); (c) Weyl stability: if Q_η|V ⪰ λ·A₀ with λ > 0 and ‖Q^(X)_p|V − Q_η|V‖ < λ then κ(Q^(X)_p|V) = 0. **The plain limit.** (a)–(c) make GRH(L(η)) on each span V an equivalence-shaped reduction to finite-level positivity of an explicit form for large p (strict positivity of Q_η|V gives positivity of Q^(X)_p|V for large p by (c); positivity of Q^(X)_p|V for infinitely many p gives Q_η|V ⪰ 0 by (b) and closedness of the cone), not a proof: positivity of Q_η|V on every span is GRH for L(η) = ζ_{ℚ(∛2)}/ζ (Weil's criterion), the numerics are for X = 2.5 on 20 levels and a ≤ (log N)/2, and the strip zeros break the form from a ≈ 2.49 at 5003. **What is missing** is positivity of Q^(X) by construction, which is the question of item 13: Q^(X) is a finite form that converges to Q_η on fixed spans; is it also reflection-positive with W as the reflection, so that its positivity does not have to be checked level by level? Untested; the construction would have to treat the three zero families (deep far-left, shallow band, strip) in one object. Hint H89 (new); H84, H85, H87, H88 gain a line.

### 0.5 The hints register (2026-10-26)

Tom, 2026-10-26: "how are you instructing the agents, just to try and confirm or test; you're missing the hints we
already found." The three experiments of 2026-10-25/26 each tested a hypothesis the orchestrator framed, not the hints on
record. From now on every experiment brief is built from `dag/plans/2026-10-26_hints_register.md`: 77 hints (H1–H77, 66
of them Tom's words verbatim with date and line), 6 standing instructions (M1–M6), each hint with what it points at,
its status (untested / touched with verdict / superseded) and what it bears on; §B scores the three briefs against the
hints they ignored; §C gives the five untouched hints with the most content as proposal blocks written from the hint
itself. The brief hands the agent the hint and the record and lets it design the test; the orchestrator checks the
proposal against the register before the run. Running from §C on 2026-10-26: C1 (κ conserved, primes as resonances),
C2 (the Ward identity), C3 (Fricke parity carries the ghost and the conductor). Next: C4 (the front law), C5
(Gross–Waldspurger with one root number). Open line for Tom in H77: where "φ scalars" live, if beyond H56–H58.
Also run 2026-10-26, built from the hints and not a §C block: the sector split (H14, H10, H6, H31, H7, H42, H2, H5, H35; receipt `compute/receipts/2026-10-26_sector_split/`, §8 2026-10-26).
Also run 2026-10-26: C5 (Gross–Waldspurger; receipt `compute/receipts/2026-10-26_gross_waldspurger/`, §8 2026-10-26): NEG as registered on (a) second clause and on (b); the identity holds with
L(f ⊗ ρ_η, 1) and root number +1 for every f. The run added H78, so the register now has H1–H78 (the "77 hints (H1–H77" above predates it).
Run 2026-10-26: C4 (the front law) ran as `front_law` (receipt `compute/receipts/2026-10-26_front_law/`): the collision rule is NEG, the front law is TEST (§0.4 item 1, new item 8); H11, H10, H2 touched, H12 not run, H79 added.
Run 2026-10-26: the shell-lattice test of §0.4 item 9 (H80; receipt `compute/receipts/2026-10-26_shell_lattice/`, §8 2026-10-26): NEG for "the same thing seen differently" (H80 touched NEG); the edge shells are the half-Poisson of the CM-cell Hom lattices, a (2,2) Siegel theta, with c₁₁, κ, the sign of C and the (1, 4) pair derived and no (1, 3) shell; H81 added, so the register now has H1–H76 and H78–H81 (80 hints).
Run 2026-10-26: the W-in-the-strip test (Tom's "w in the strip should be obvious is the connextion holds"; receipt `compute/receipts/2026-10-26_w_in_strip/`, §8 2026-10-26): NEG for "the ι-even and ι-odd parts of the edge have all their zeros on Re s = 1 in the strip" (P1 fails at 5003: E₋ at 0.0425 + 32.8794i; off-line E₋ pairs inside the strip from t = 55.5 at 20021); TEST for the closed forms of g±, the line test and the cancellation Φ + E₊ = 0 below 2X; H79, H80, H81 gained a line, H82 added, so the register now has H1–H76 and H78–H82 (81 hints).
Run 2026-10-26: the diagonal-shells test (Tom's "is 5 at where they swap?" and "run it"; receipt `compute/receipts/2026-10-26_diagonal_shells/`, §8 2026-10-26): NEG for "the ι-fixed part of the edge is the single shell (1,1)" (c_jj ≠ 0 for 14 values j ≤ 100 at 19 levels); TEST for the closed form c_jj = λ(j)σ_j(c₁₁), the frozen zero rule, the swap identities c_{25j,m} = c_{j,25m} and the swap ratio; H79, H81, H82 gained a line, H83 added, so the register now has H1–H76 and H78–H83 (82 hints).
Run 2026-10-26: the far-left-zeros test (Tom's "is the far left windows just 2 and 3" and "write it up in the notes unless you can find something else that connects"; H84, which the orchestrator had added after the merge, so the register had 83 hints; receipt `compute/receipts/2026-10-26_far_left_zeros/`, §8 2026-10-26): positive for the connection (the far-left zeros of Λ_S are the zeros of the ideal-count series Σ 2r_K(108n − p) n^{−w}: 23 of 23 at 5003, I5 exact over its range at three levels); NEG for the two-term balance and for "march left linearly in p" as registered (a law per residue class m₀ = 108N₀ − p instead); the obstruction grows by ~100 orders of magnitude from 5003 to 20021; H84 → TOUCHED, H78 and H82 gained a line, H85 added, so the register now has H1–H76 and H78–H85 (84 hints).
Run 2026-10-27: the link-5 test (Tom's "are you sure it fails or not done properly ... we I bleive showed that weights cancel in total, and rleated that to the kriene and stuff" and "so can't you refine and test and make this fit"; receipt `compute/receipts/2026-10-27_link5/`, §8 2026-10-27, §0.4 item 12): NEG for link 5 on the pencil side (the level's Weil form on window spans has 2–4 negative squares where any pencil Gram has at most one; the conductor, Γ and second-comb cancellation holds and is not where the defect is; the Lean conditional's hypothesis is its conclusion by Sylvester; the limit-compatible form is positive at every level tested); H87 added, H84, H85 and H86 gained a line, so the register now has H1–H76 and H78–H87 (86 hints; H86, added with the literature entry on the OpenAI local-smoothing preprint, is UNTESTED).
Run 2026-10-27: the positive chase (Tom's "chas ethe positive results;; I think you're missing the headline here from the data and being too narrow"; receipt `compute/receipts/2026-10-27_positive_chase/`, §8 2026-10-27, §0.4 item 14): PARTIAL — NEG for the Brandt-free removal (the ideal-count dual remainder leaves no positive form above a = (log 46)/8; a third family of shallow obstructing zeros at Re s ≈ −1 … −2.3); TEST for the truncated form Q^(2.5) (every zero of Λ_S with Re s > −½ kept, from the prime side with the full Fricke-dual row), positive definite on all 18 classes mod 108 at a ≤ (log N)/2 with λ_min (0.82 … 1.20) × Q_η's and converging to Q_η on fixed spans; the 50021 weight 4.5e113 stands; H89 added, H84, H85, H87 and H88 gained a line, so the register now has H1–H76 and H78–H89 (88 hints; H88, added by the orchestrator on Bałaban and reflection positivity, is UNTESTED).

### 0.3 Rules carried over, binding here
§6 of the inherited map, and CLAUDE.md: read §8 before proposing a route; slice, do not copy; a failing step becomes a
named input, never a new "RH from X" spine; every negative is entered the day it happens with a pointer to its record;
read in full, never by grep.

---

# Inherited map (new-physics/brandt_bridge/LIVE_PROOF.md @ 677706748, verbatim from here down)


# LIVE PROOF — what is where (generated from Lean, 2026-10-22)

Every fact below was printed by Lean from the compiled tree (`lake env lean` on the trace scripts in
`~/Library/Application Support/Claude/side-session-notes/local_5eddc4d7-5776-4215-a456-ec01877936b0/live_proof_trace/`),
not taken from documentation. Re-run those scripts to refresh it. If this file and the Lean disagree, the Lean wins.

## 0. Where the work is

**Read §7 first if you are here to connect the thesis's bits to OpenAI's structure**: it is the inventory of the bits,
where each one is in Lean, which slot of OpenAI's architecture it can fill, and Tom's standing instruction (2026-10-24).
Reader reports behind it: `research/notes/2026-10-24_thesis_brandt_cluster.md`, `research/notes/2026-10-24_bridge_brandt_files.md`.
**§7.14 is the table of every connection between the pieces, one per row with status and file; §7.13 the index of the
dual-side / L and 1/L work by object.** **The terminal theorem (2026-10-25): `KappaRH.riemannHypothesis_of_kappaOne`: RH from "at every level, the level's own
finite-height window form with its ghost removed has at most one negative square on a resolving span" (§7.10 L12, §7.14 row
47). Its two inputs, the tower data and `KappaOne` at every level, are the whole of what is open on this route.** **Read §8
before proposing any route**: it is the register of what was tried and failed, measured, or proved only
conditionally, by date, with where each record is. Until 2026-10-24 night this map was built from the Lean theorems that
succeeded and left those out (Tom: "how is this not in the live proof"; "you don't have the context").

**`WHERE.md` (this folder) indexes everything in one checkout**: the Lean, the Sage/Python results (now in
`research/side_sessions/`, including the photon-level runs `prolate_gate127/PHOTON_RESULTS.md`, `TIGHTEN_RESULTS.md`,
`LARGE_LEVELS_RESULTS.md`, …), and the thesis chapters.

- **The only working copy:** `/Users/tomblackburn/Developer/new-physics/openai-math`, branch `thesis-bridge`,
  tip `bcda09c35` (2026-10-25 ~00:50; 193 commits on the branch). Lean project in `lean/`.
- **OpenAI's proof (the trunk):** `lean/OAI/NumberTheory/DirichletL/…`, edited in place at commit `08ed419de`
  (boundary 7/8 → 41999/48000, `l_y = 5747/12000`, spending OpenAI's certificate slack).
- **What we bolted on:** `lean/OAI/Bridge/**/*.lean` (184 files incl. subfolders, 2026-10-25; the sixteen added on the night of 10-24 are in §7.10 tracks K and L and §7.12.13–14; `OAI/Bridge/All.lean` imports every one of them: `lake build OAI.Bridge.All`).
- **Not pushed anywhere.** The only remote, `origin`, is `github.com/openai/math`: never push there. 53 commits on
  `thesis-bridge` exist only on this machine.
- **Not the work, do not build on:** `new-physics/openai-math-theta48000/` (stale worktree, 2026-10-20 10:49);
  everything under `thesis_final/` (thesis prose and its old Lean: `proof.md`, `PROOF_SKETCH.md`, `lean_rh_final/`, …) **except** the gap
  note `thesis_final/16_riemann_hypothesis/OPENAI_QUASI_RH_GAP_2026-10-19.md` §§1–4u, which is the primary record of the
  Oct 19–20 Bridge work (walls, certificates, negatives; summarised in §8) and is not stale;
  `lean/OAI/Thesis/` and `lean/OAI/Bridge/PaymentPhoton.lean` (the July stability close, committed for reference only,
  `ba2d10248`); branches `theta-48000`, `thesis-bridge-snapshot`. The side-notes files `PROOF_MAP.md` and
  `INVENTORY_BRIDGE_2026-10-21.md` are superseded by this file as maps; `HARD_LOOK_2026-10-20.md`, the `agent_*.md`
  notes and the `prolate_gate127/*_RESULTS.md` files beside them (`research/side_sessions/`) are records, entered in §8.

## 1. The trunk: OpenAI's proof

**Final theorem:** `OAI.riemannZeta_ne_zero_of_seven_eighths_lt_re`
(`lean/OAI/NumberTheory/DirichletL/Nonvanishing.lean`): `41999/48000 < Re s → ζ s ≠ 0`.
Axioms: `propext, Classical.choice, Quot.sound`.
Its dependency closure: **26,133 OAI constants in 2,650 modules, 0 of them Bridge modules.** (Our work depends on
OpenAI's; OpenAI's does not depend on ours.)

Top of the chain, as Lean traced it:

| level | theorem | file (under `NumberTheory/DirichletL/`) |
|---|---|---|
| 0 | `riemannZeta_ne_zero_of_seven_eighths_lt_re` | `Nonvanishing` |
| 1 | `ProbeFinalAssemblyUnconditional.zeta_nonzero` | `Detector/FinalAssemblyUnconditional` |
| 2 | `ProbeFinalAssemblyUnconditional.detector_certified_bands`, `ProbeFinalAssemblyCertifiedBands.zeta_of_certified` | `Detector/FinalAssemblyUnconditional`, `Detector/FinalAssemblyCertifiedBands` |
| 3 | `CenteredMomentEnergyCertifiedExistence.terminal_certificate`, `CenteredMomentDetectorPlainMomentParameters.fixed_parameters`, `CenteredMomentDetectorPlainSlotProfile.conjugate_source_support` | `Energy/CertifiedExistence`, `Moments/DetectorPlainMomentParameters`, `Moments/DetectorPlainSlotProfile` |
| 4 | `ProbeFinalAssembly.SourceData.*`, `Parameters.HighData.*` | `Detector/FinalAssemblyData`, `ParametersHighData` |

`zeta_of_certified` runs through `chosen_moments_of_certified` → `common_probe_of_chosen_moments`
(`Detector/FinalAssemblyChosenData`: fills OpenAI's contract with the probe `J = F.probe η`) →
`HeckeCommonProbe.beta_le_seven_eighths` (`Hecke/CommonProbe`: contract ⟹ `β ≤ 41999/48000`) →
`Continuation.nonzero_of_regularized_signal` (`Continuation`: small signal ⟹ no zero). Each of these, and
`SourceData.probe`, is verified by Lean to be in the final theorem's dependency closure (`TraceVerify.lean`).

## 2. The sockets: where our Lean bolts onto OpenAI's

| socket | Lean name | what it is |
|---|---|---|
| **S1 contract at θ** | `Bridge.ForceHalf.beta_le_of_probe_at` | OpenAI's contract with the boundary θ as a parameter: `UniformCommonProbeAt θ c ⟹ β ≤ θ`. OpenAI's own Prop is the θ = 41999/48000 instance (`ForceHalf.uniformCommonProbe_iff`). At θ = ½: `ForceHalf.rh_of_probe_half`. |
| **S2 signal ⟹ nonvanishing** | `Bridge.ForceHalf.nonzero_of_probe_bounds_at`, wrapping OpenAI's `Continuation.nonzero_of_regularized_signal` | one character's signal small at θ ⟹ `L(χ, ρ) ≠ 0` right of θ. |
| **S3 OpenAI's unconditional result** | `HeckeCommonProbe.beta_le_seven_eighths` + `ProbeFinalAssemblyUnconditional.detector_certified_bands` (used as `Bridge.TailOpenAI.beta_le`) | `β ≤ 41999/48000`. |
| **S4 the contract probe** | `ProbeFinalAssembly.SourceData.probe` | OpenAI's `J = F.probe η`. |
| **S5 reciprocal growth** | `HeckeReciprocalGrowth.polynomial_reciprocal_bound` | `‖1/L‖ ≤ C(1 + |Im s|²)` on `Re s ≥ a > β`. |

## 3. What is bolted on, by socket

Each line: theorem — file — open input (its hypothesis). "sorry" marks a theorem whose proof uses a `sorry`
(the named open target stated as a theorem). All others: standard axioms only.

**OpenAI's final theorem at the photon geometry (2026-10-23):
`OAI.riemannZeta_ne_zero_of_seven_eighths_lt_re_photon`: `ζ(s) ≠ 0` for `Re s > 41500/48000`, with exactly one sorry
leaf, `LowPhotonTime.photon_time_split`** (`lean/scripts/wiring_report.sh`). It is OpenAI's whole chain (final assembly,
high side, moments, Euler correction, contract) copied to the photon geometry (`ℓ = 31/200`, `l_x = 137/400`,
`l_y = 201/400`, `c = −52/75`, dmax `1147/1400`) in `lean/OAI/Bridge/PhotonHigh/` (157 modules), with its low clause
from `LowPhotonChain` copied to the same geometry (exponent `l_x/2 = 8220/48000`). It is generated by
`scripts/gen_photon_high.py` from `scripts/GeometryDirty.lean`, which computes in Lean the 417 declarations whose
statements carry the geometry. The hand edits are in `scripts/photon_high_patches.py`; each is a derived constant, a
slot length ℓ hard-coded as `1/6`, dmax split from θ, or the photon low chain in place of OpenAI's `b/12` chain.
The balanced high bins are proved by `PhotonGeometry.photon_balanced`. `Δ ≤ 6001/48000` comes from OpenAI's own
`β ≤ 41999/48000` (`TailOpenAI.beta_le`). So `high_band` is no longer needed. The `LowPhotonFinal` route below,
at OpenAI's geometry with `high_band`, is superseded.

**OpenAI's chain at θ = ½ (2026-10-23): `Bridge.HalfChain.riemannHypothesis_half`, Mathlib's `RiemannHypothesis`,
with exactly six sorry leaves** (`wiring_report.sh`). `lean/OAI/Bridge/HalfChain/` (98 modules) is OpenAI's chain with
the boundary `41999/48000 → ½`, generated by `scripts/gen_half.py` from `scripts/HalfDirty.lean` (292 declarations
whose statements carry θ or `1 − θ`). Kept: OpenAI's lengths, `c = −11/16`, dmax `41999/48000` (restored at the places
`photon_high_patches.py` found). `Δ = β − ½ ≤ 17999/48000` comes from OpenAI's `β ≤ 41999/48000`. The contract's
`θ + c` is `−3/16`. Every proof that compiles at ½ is OpenAI's. Each failing proof is a named input
(`scripts/half_patches.py` `SORRY`, with "Open input at θ = ½" docstrings). The six leaves on the final theorem's path:
- `SourceData_half.probe_low_at_half`: **the low side**, the probe below `Z^{−3/16}` (OpenAI proves `Z^{8999/48000}`).
- `actual_high_probe_from_raw_moments_half`: **the high side at small β**, OpenAI's assembled high probe. Its error
  `Z^{8999/48000 + Δ − saving + …}` must be `≤ Z^{β − 11/16 − σ}`. Its original proof also uses the free-row contours
  (lines `≥ 51/100`, `σ + υ ≥ 5/4`), the transport savings and the local Euler bounds, all of which fail at ½.
- `unramifiedClosed_open_region_bound_half`, `open_region_denominators_half`: **the Euler region**, the correction
  factors on `Re x ≥ ½`.
- `count_bound_of_source_branches_half`: **large Δ**, OpenAI's row count with plain capacity `3/4 + 2Δ ≤ 1 + 1/24000`
  (`3/4 = 2θ − 1` at θ = 7/8).
- `terminal_band_half`: **the band** `½ < β < 51/100` (OpenAI's terminal energy certificate needs `51/100 ≤ β`).

**The Euler region through the motive (2026-10-23, `HalfChainMotive`): `riemannHypothesis_half_motive`, with four sorry
leaves and one open hypothesis.** The two Euler-region leaves are OpenAI's strict clause `‖H − 1‖ ≤ ½` on `Re s > ½`,
which is false at ½ (`EulerHalf.strict_clause_fails`). They are replaced by the Bridge's motive contract
`MotiveEuler.UniformCommonProbeMotive (½) (−11/16)`, with `H = probeCorrection F.S η L`. Its pieces:
- `‖H − 1‖ ≤ ½` above `41999/48000`: OpenAI's own `actual_source_analytic`.
- `H` analytic on `Re s > ½`: `probeCorrection_analyticAt`.
- `H` nonzero at the zeros of `L(η)`: the motive clause.
- the same signal: `signal_congr`.

`uniformCommonProbeMotive_of_chosen_half` fills that contract with OpenAI's chosen data at ½ (`fixed_high_bound_half`,
`probe_low_at_half`).

**The full trace and the descent (2026-10-23).** The θ-trace (`HalfDirty.lean`) now also tracks `θ + c = 8999/48000`
and `2(θ + c) = 8999/24000`, which are recomputed at ½ (`−3/16`, `−3/8`). That moves each gap to the exact OpenAI step
where it fails. The blanket `probe_low_at_half` and the whole-theorem high-side sorry are gone. OpenAI's source exponent
stays geometric. The large-Δ leaf is gone too: OpenAI's Δ range `β − θ ≤ 6001/48000` is kept, and supplied by a
three-step descent.
- `Bridge/DescentA/` at `36002/48000`: Δ from OpenAI's `β ≤ 41999/48000`. Motive clause proved (`θ ≥ 2/3`), giving
  `DescentAMotive.beta_le_descA`.
- `Bridge/DescentB/` at `30001/48000`: Δ from step A, giving `DescentBMotive.beta_le_descB`.
- The ½ chain: Δ from step B.

Generator: `gen_half.py` with configs `half_patches`, `descA_patches`, `descB_patches` (common edits in `boundary.py`).
Copies space `<`/`≤` before letters, against Mathlib's matroid tokens `<m`, `≤m`.

**Recomputed bounds (2026-10-24, uncommitted).** The motive files now convert the copies' exclusions to OpenAI's
(`sourceExclusions_of_half`, `_of_descB`: identical fields), so they keep OpenAI's original `actual_source_analytic`.
OpenAI's own proofs compile at the descent steps once their θ-dependent constants are recomputed (patches in
`descA_patches.py`, `descB_patches.py`, each commented):
- Step A: the Euler-region exponents (`149/100`, `7/10`, `73/50`, `13/20`) and the region slot rate `γ_A = 37/50` (the
  `B·R` term is `Q^{3.01 − 5θ}`, `Q^{−θ}` only for `θ ≥ 0.7525`); the rate enters only `slotConstant`.
- Step B: the principal and region slot rate `γ_B = 23/200` (`B·R` is `Q^{3 − 5θ_B} = Q^{−0.125}`), carried through the
  principal window (`window_budget : σ + e ≤ γ_B·ellMin`, with OpenAI's free choices `σ = min(t/2, ellMin/20)` and
  `exists_detector_scales` at `ellMin/10`); the selected unramified factor at `eps = 1/8` (`θ_B + ½ ≥ 9/8`).
- `DescentBGlobal.residualClosed_global_bound` (**proved**): with the motive factor `(1 − R)` divided out, OpenAI's local
  factor on its open region at `Re x ≥ 5/8` has defect `≤ 20 Q^{−37/25}` (summable); `unramifiedClosed_eq_residual_div`.
- `MotiveGrowth.primL_strip_growth` (**proved**): `‖primL η (σ + iu)‖ ≤ C(1+|u|)^n` on `½ − m ≤ σ ≤ 2`, from OpenAI's
  published Hecke data (`primitive_angular_analytic_data`, `gammaInverseFiniteOrder`).

**Step B's global correction, continued** (`DescentBGlobalCont`, `DescentBGlobalContour`, standard axioms). On the step-B
region OpenAI's `globalClosedCorrection = ∏' idealClosedCorrection` is not absolutely convergent (each factor carries the
motive's `(1 − R)⁻¹`, `R ≈ Q^{−0.71}`); the copy uses `globalClosedCorrection_descB = motiveL S η (x + z − 1/6) ·
∏' residualClosed`, equal to OpenAI's where OpenAI's converges (`cont_eq_global`, `signal_cont_eq`), analytic in x, w, z,
residual within ½ of 1 under a second tail condition, motive factor `≤ C(1 + |Im(x+z)|)^n` (`motiveL_bound`, from
`MotiveGrowth.primL_strip_growth`). The degree flows into OpenAI's integrals (38 declarations re-proved through
`descB_patches.py`). Step B's free-row lines take `eps = 1/25` (`FirstTail (1/50)`, `1 + 1/25 ≤ θ_B + ½`).

**The ½ chain's free-row lines** (`half_lines_patches.py`, `HalfLines*.lean`, `Bridge/HalfLinesEnergy/`): OpenAI's
first-region Euler bounds hold on `Re x ≥ ½` with two exponents moved; the line margin is a parameter `ε₀` with
`FirstTail ε₀ S` and the line `½ + 2ε₀ ≤ σ` (the small rows take `ε₀ = 4e`, OpenAI's own `SourceData.first`). The terminal
band is gone: OpenAI's energy chain, copied with `β` replaced by `betaLine = max β (51/100)` (it uses β only as an upper
bound for zeros), gives `terminal_certificate_line`. Removed: `terminal_band_half`, the x/z/w contour moves, the tuple sum.

**The ½ chain's Euler leaves** (`HalfEuler`, `HalfEulerWalls`, standard axioms): `principalSlot_differentiableAt_half` is
proved for `Re s > ½` (`principalSlot_differentiableAt_strict`). The other six are **false as stated**, each refuted at
`Re x = ½, z = 1/6, w = 1`, where `R = A`: the two region bounds and the open-region denominators (`A = ±1`),
`marked_bound` (`regionMarked = 95/4 > 16`), and both slot error bounds (`Q = 484`). **The slot wall**
(`HalfEulerWalls.principalSlot_add_one_eq`, exact identity): in OpenAI's slot replacement the `(1 − R)` cancels but `B·R`
survives, so `|slot + 1| ≈ Q^{3 − 5 Re s}`; the principal slot error decays only for `Re s > 3/5` (region line
`> 301/500`). Below that, making the `B·R` prime sum small is GRH-strength for `ψ = conj(angular)⁶η⁵`. Step B (`0.625`,
rate `23/200`) sits just above it.

Remaining, Lean-traced (`wiring_report.sh`, 2026-10-24, all Bridge modules built together, 13042 jobs), for
`riemannHypothesis_half_motive` (axioms: standard + `sorryAx`): **19 named OpenAI steps plus the open
`NoCommonZeroAt (½)`.**
- **Step A (4):** source margins ×3 (balanced, high, floor), low side ×1 (`source_gram_power_descA`).
- **Step B (5):** source margins ×3, low side ×1 (`source_gram_power_descB`), `noCommonZero_descB`.
- **At ½ (10):** source margins ×3, low side ×1 (`source_compensated_gram_sqrt_half`), and the six Euler leaves that are
  false as stated (the region bounds ×2, denominators, marked bound, slot errors ×2).
- The margins and the low side at all three steps are the theta-gain wall: the high and floor margins are Δ-free
  (`sourceExponent ≤ θ + c + K` at OpenAI's fixed geometry; step A misses by `5997/48000`), and `HalfRepair.floor_cubic`
  puts the cubic theta's low-side floor at `6/7`. Below `3/5` OpenAI's slot replacement fails as well (the slot wall).

By kind:
- Euler factors on `Re ≥ θ`.
- The source margins: OpenAI's high exponent against `β + c`, which is the `Ceiling.Design.high` wall.
- The low side's Gram scale.
- The free-row contours (lines `≥ 51/100`, `σ + υ ≥ 5/4`).
- The band `½ < β < 51/100`.
- No common zero.

**Superseded: `LowPhotonFinal.riemannZeta_ne_zero_photon`**, `ζ(s) ≠ 0` for `Re s > 41500/48000`. It goes through
OpenAI's own contract chain (`MotiveEuler.zeta_ne_zero_of_probe_motive` at
`θ = 41500/48000`, `c = −11/16`, OpenAI's source data `F`). A Lean trace of its dependency closure (124,347 constants;
side notes `euler_half/SorryTrace_photon.lean`) finds **exactly two sorry leaves**:
- `LowPhotonTime.photon_time_split` (**the math**): a photon family per ray class, after the time integral, that carries
  the time-integrated amplitude's exceptional energy (cusp ≤ OpenAI's Gram bound without `P^{1/6}`) and at most a
  `P^{−1/6}` share of OpenAI's low rows (κ ≥ b/6). Numerics: the over-time exceptional kernel has a fast-decaying
  positive spectrum (`euler_half/kernel_time_decay.py`), and `PaymentPhoton.paid_nonneg` is the payment step.
  **What it contains (2026-10-23, read from the Lean):** OpenAI's Gram bound `actual_additive_gram_bound` splits the
  energy at one time `v` into a zero mode, a non-exceptional part, and an exceptional part `K₂(Q/Y)P^{1/6}` (the
  `b/12`). `timeVec_energy` uses Minkowski over time and loses all cross-time structure. So `photon_time_split` is three
  inputs:
  (A1) OpenAI's Gram decomposition for the two-time pairing `Σ_m λ_m^{−iτ} A_σ(m,v) conj A_σ(m,v')`. OpenAI proves it
  only at `v = v'`. `gaussEnergy` is Hermitian in the column and OpenAI's bound holds for every Schwartz weight, so the
  pairing is the polarized Gauss energy with the weight times `λ^{−iτ}`.
  (A2) A spectral bound on the time-integrated exceptional block (the `J₀` kernel): numerics only, 32 points at four
  values of `T`.
  (B) κ ≥ b/6 for OpenAI's cubic-theta rows on the photon family: `CrossBlockPhoton`'s open sextic large sieve, with
  `CubicSieveTransport` covering the cubic part (j ≡ 2, 4).
  Proved first step: `LowPhotonTwoTime.timeVec_norm_sq_twoTime` (`‖Ã_σ‖² = ∫∫ Σ_m f_m(v) conj f_m(v')`, exact) and
  `timeIntegrand_pair` (the time difference enters only as `λ_m^{−i(v−v')}`, on every row: `rowSet_norm_pos`).
  **(A1), identity part, proved (2026-10-23)** in OpenAI's own proofs with the starred factor at `v'`:
  `LowGramTwoTime.original_energy_common_blocks_twoTime` (two-time Gauss energy = two-time zero mode +
  `(Q/Y³) Σ_C Σ_k originalCommonBlock_twoTime`; `gaussEnergy_twoTime_self` recovers OpenAI's at `v' = v`), and
  `LowGramTwoTimeLattice.originalCommonBlock_twoTime_eq_lattice` (each block is OpenAI's Möbius sum
  `Σ_D μ(D) canonicalLatticeBlock_twoTime`, with shell profile `lowGramProfile W v x · star(lowGramProfile W v' y) ·
  Û(T/(xy))`). Standard axioms. The coprimality is OpenAI's own Möbius over divisors (`finite_pair_mobius_dilation`).
  The rows' character coprimality drops by positivity at the norm level. **(A1), bounds part, proved
  (2026-10-23):**
  - `LowGramTwoTimeProfile`: the two-time joint Schwartz profile. The phase `q₁^{iv} q₂^{−iv'}` splits exactly into
    OpenAI's phase at `ν = (v+v')/2` and a twist `(q₁q₂)^{i(v−v')/2}`, which is folded into the amplitude
    (`norm_power_pair_twoTime`). OpenAI's generic seminorm theorem then applies, and the twist costs `(1+|τ|)^n`
    (`amplitudeControl_twist`). So `jointProfile_twoTime_uniform_degree` holds with `(1+|v|+|v'|)^{2n}`.
  - `LowGramTwoTimeBound`: OpenAI's chain at two times, OpenAI's proofs, up to
    **`original_source_truncation_bound_twoTime`**. The non-exceptional part has no `P^{1/6}`, with
    `(1+|v|+|v'|)^J` in place of `(1+|v|)^J`. The exceptional part keeps OpenAI's `P^{1/6}` bound; it is time-free,
    since `‖lowGramProfile W v x‖ = |W x|/x`.
  Standard axioms. `LowGramTwoTimeInfinite.original_energy_nonzero_bound_twoTime` passes from truncations to the full
  sum, which completes (A1): ‖two-time Gauss energy − two-time zero mode‖ ≤ non-exceptional (no `P^{1/6}`) +
  exceptional `P^{1/6}`.
  **(A2), arithmetic side, proved (2026-10-23, `LowPhotonExceptionalRank`):** OpenAI's joint kernel
  `canonicalJoint(n₁, n₂)` has rank `≤ 16 · 2^{ω(C)}` (`canonicalJoint_lowRank`). It factors into:
  - rank-one pieces;
  - OpenAI's reciprocity phase, which factors through `ZMod 4 × ZMod 4`, so rank `≤ 16`
    (`sexticReciprocityPhase_lowRank`; it couples the two columns, but only through 16 classes);
  - one local factor per prime of `C`, each of rank `≤ 2` (`localCorrelation_rankTwo`, from OpenAI's
    `localCorrelation_eq_shift` and `shiftCorrelation_scale`).
  So each exceptional block is at most `16·2^{ω(C)}` arithmetic photon terms.
  **(A2), archimedean side, exact kernel proved (2026-10-23, `LowPhotonTimeKernel`):** the time integral of the
  two-time shell profile, by Mellin inversion (`window_mellin_inversion`, Mathlib `mellinInv_mellin_eq`; OpenAI's
  strip decay gives vertical integrability on every line):
  `timeIntegrated_shellProfile`: `∫∫ M(v) conj M(v') shellProfile_twoTime W₁ v v' U_{v−v'} T x y dv dv' =
  4π² (W₁(x) conj W₁(y)/(xy)) F[U·W₀(·/x)·conj W₀(·/y)](T/(xy))`, where `U_τ = U·s^{−iτ}`,
  `F = paperRadialFourier` (radially the `J₀`/Hankel transform; Mathlib has no Bessel functions).
  `timeIntegrated_kernel` is the same identity on every line `Re s = σ` (complex time), with the same right side:
  complex time moves `s^{−2σ}` into the row weight and `x^σ y^σ` into the columns, and leaves the kernel unchanged.
  Standard axioms. **Not yet wired into `photon_time_split`:** the row weight `|Ω(λ)|² · 1_{(m, gen)=1} · λ^{−iτ}`
  (`timeIntegrand_pair`; `|residueMonoid|²` is the coprimality indicator) has to enter (A1) as a Schwartz `U_τ`, and
  the indicator can only be dropped by positivity after the time integral.
  **Still open:** (A2), the spectral bound: the kernel `F[U·W₀(·/x)·conj W₀(·/y)](T/(xy))` is low rank and PSD up to a
  small part. Numerics only (`kernel_time_decay.py`, `kernel_time_actual.py`). With it, the exceptional energy becomes
  a signed sum of photon energies, whose negative part drops.
  (B): the rows' photon share.
  **What (ii) forces, proved (2026-10-23, `LowPhotonRowSpan`):** `IsLowRow` leaves `η`, the slots, the windows and
  `P, T, t` free. With one selected slot (`K = 1`, `J = ∅`; `SelectedSlot J = univ \ J`), every `Σ_{b∈S₀} c_b R_b` is a
  low row, where `R_b = lowMarkedInverseRow η S hS (b) T t`, for `N` injective on `S₀` and `η ≠ 0` on `S₀`
  (`isLowRow_span`). So (ii) holds on the whole span `L_σ = span{R_b}` (`share_on_lowRowSpan`). A share `ε < 1` on a
  subspace makes the photon space transverse to it (`photonSpan_inf_eq_bot`), so at `P > 1`, `r + dim L_σ ≤ |rowSet|`
  for every `η, S₀, T, t, σ` (`photon_split_forces`). If one `L_σ` is all of `ℓ²(rowSet)`, then `r = 0`, and (i) is
  OpenAI's Gram bound for every `Ã_σ` without `P^{1/6}`, i.e. the open problem itself (`photon_split_trivial`).
  Standard axioms. **Open:** `dim L_σ`. The row enters `R_b` as the sextic symbol `(m/I)₆` (`rowTwist _ gen 1 m`).
  If the marked inverse rows span `ℓ²(rowSet)`, `photon_time_split` as stated cannot be proved without first removing
  `P^{1/6}` outright, and (ii) has to be restricted to the rows OpenAI's chain feeds `compensation_tuple_photon`.
  The graded form is already in `GramPhotonSplit.low_exponent_of_split`: a share `Z^{−κ}` costs
  `max 0 (b/12 − κ/2)`, and transversality holds for every `κ > 0`.
- `LowPhotonFinal.high_band` (**OpenAI's high side in the band** `41500/48000 < β ≤ 41999/48000`). OpenAI proves it for
  `β > 41999/48000` (`fixed_high_bound`), where it is vacuous by `TailOpenAI.beta_le`. **Not a parametric copy:**
  OpenAI's high side is tight at their θ. The free rows cost `Z^{sourceExponent}`, and the balanced bin's margin is
  `1/40000`. At OpenAI's geometry the balanced bin is `+495.8/48000` over `41500/48000`
  (`PhotonGeometry.openai_geometry_fails`).
  **Route (2026-10-23, `PhotonGeometry`, compiled):** the photon frees `l_y` from the low side (it removes `b/12`,
  `b = l_y − l_x`). At `ℓ = 31/200`, `l_x = 137/400`, `l_y = 201/400` (`h = 13/16`, row length 1, `c = −52/75`; every
  `Ceiling.Design` constraint incl. prime supply `7h ≤ 37ℓ`, Gram length, small rows, and `HalfRepair`'s central
  budget: `photon_design`), OpenAI's own high side passes all four bins at `41500/48000` with margin `1/1000` (`photon_balanced` is a completed square;
  `photon_high_bin`, `photon_floor_bin`, `photon_intermediate_bin`). The photon low side is `l_x/2 = θ + c`
  (`photon_low_side`, `photon_low_tuple`, `photon_low_lengths`). Without the photon this geometry is at
  `42140/48000`. Remaining work: OpenAI's chain at these constants (`17/48 → 137/400`, `5747/12000 → 201/400`, slot
  sum `1/6 → 31/200`, `c = −11/16 → −52/75`); `high_band` then becomes `fixed_high_bound` there.
  **Done for the high bound (2026-10-23):** `SevenEighths.ProbeFinalAssembly.fixed_high_bound_photon` compiles, standard
  axioms, no sorry. It is OpenAI's high bound for every `β > 41500/48000`, with `c = −52/75`, for the probe at
  `X = Z^{137/400}`, `Y = Z^{201/400}`, slots `31/200`. It lives in `lean/OAI/Bridge/PhotonHigh/`: 87 modules copied
  from OpenAI's trunk by `scripts/gen_photon_high.py`. The copy set is computed in Lean by `scripts/GeometryDirty.lean`
  (the 252 declarations whose statements carry the geometry). The hand edits for derived constants are in
  `scripts/photon_high_patches.py`; the balanced bins are proved from `PhotonGeometry.photon_balanced`. One structural
  change: OpenAI uses the same number for θ and for dmax, the largest row scale. Prime supply (`physical_slot_widths`,
  `ℓ/dmax ≥ 7/37`) forces dmax ≤ 37ℓ/7 = 1147/1400 < θ, so dmax is separated from θ. Its inputs are OpenAI's own
  (`HighData_photon`, `SourceData_photon`, `CountParameters_photon`, `SourceMomentBound_photon`), which OpenAI builds
  in its final assembly. Photon copies of that assembly, and the low chain at this geometry, are not done yet.

Everything else is proved:
- `LowPhotonTime.integral_eq_sum_timeInner`: exact, OpenAI's time-integrated low pairing is `Σ_σ ⟪Ã_σ, B_σ⟫` on OpenAI's
  rows.
- `timeVec_energy`: Minkowski over time with OpenAI's Gram bound.
- `lowSeparatedIntegral_photon`: OpenAI's `lowSeparatedIntegral_actual_gram` without `P^{1/6}`.
- `LowPhotonChain`: OpenAI's low chain (12 theorems, generated from the trunk) with the photon factor, ending at
  `probe_low_photon`: `F.probe η = O(Z^{8500/48000 + loss})`, i.e. OpenAI's `probe_low` improved by `b/12`.
- The Euler clause at 41500/48000: OpenAI's correction continued (`MotiveSpine`).

**Through S1 (contract at θ, down to ½):**
- `ForceHalf.rh_of_probe_half` — `ForceHalf` — `UniformCommonProbeAt (1/2) c`.
- `ContractSpine.rh_of_photonSplit_half` (also S4) — `ContractSpine` — `PhotonSplitAt (1/2) c`: OpenAI's own probe through
  the photon; four clauses at ½ (Euler correction on Re s > ½; low bound; photon principal rows vs signal; free rows).
  - **Clause 1 (Euler correction) at ½** (`EulerHalf`, 2026-10-23, standard axioms). Alone it is free: `H ≡ 1`
    (`euler_clause_unit`). That is no progress, because the same `H` is in clause 3, and `signal` reads `H` only on
    `Re s = 2` (`signal_congr`). The `H` that matters is the probe's own correction, `sourceCorrection η S`.
    On `Re s > 2/3` it factors as `c_S · M_S(s) · G_S(s)` (`sourceCorrection_factor`), where
    `M_S = ∏(1 − A_𝔭 N𝔭^{3−6s})⁻¹ = L_S(λ̄η⁶, 6s − 3)` is the motive's Euler product (`motiveProduct`).
    `G_S` is analytic and zero-free on `Re s > ½` (`residualProduct_analytic`, `residualProduct_ne_zero`), `c_S ≠ 0`, and
    `M_S ≠ 0` on `Re s > 2/3`. **Exact requirement** (`euler_clause_half_iff`): an `H` that agrees with the probe's
    correction above 2/3, is analytic on `Re s > ½`, and has `H(ρ) ≠ 0` at the zeros of `L(η)` exists **iff**
    (i) `M_S` continues analytically to `Re s > ½` (`MotiveContinuation`; **now proved**, `MotiveHecke`, below) and
    (ii) the continuation does not vanish at any zero of `L(η, s)` with `½ < Re s ≤ 2/3` (**open**: no common zeros).
    The strict clause (`‖H − 1‖ ≤ ½` on all of `Re s > ½`) for the probe's correction forces `M_S` to be zero-free on
    `Re s > ½` (`strict_clause_forces`), and one zero of the continuation rules it out (`strict_clause_fails`).
    Measured: for η₀, `M_S(s) = L_S(3.7.b.a, 6s)` (CM newform, weight 7, level 3; coefficients checked). Its first
    critical zero gives a zero of the continued correction at `s = 7/12 + 1.0850i`. So the strict clause 1 fails for the
    probe's own `H`. Condition (ii) for η₀ holds at all 328 motive zeros with `t ≤ 300`: `min |ζ_K(7/12 + iγ/6)| = 0.042`
    (scripts: side notes `local_98df055e…/euler_half/`).
- `EulerHalf.rh_of_photonSplitMotive_half`, `riemannHypothesis_of_photonSplitMotive_half` (also S4) — `EulerHalf` —
  `PhotonSplitMotiveHalf c`. These are `PhotonSplitAt (1/2) c` with clause 1 replaced by **clause 1′**
  (`MotiveClauseHalf F.S`: (i) and (ii) for every primitive η) and with clause 3 against OpenAI's own
  `signal(χ, sourceCorrection η F.S)`. They run through `MotiveEuler.UniformCommonProbeMotive (1/2) c` with
  `H = c_S · L_η · G_S` (`uniformCommonProbeMotive_of_split`). Open inputs: clause 1′, low bound, photon principal rows,
  free rows.
- **From a range to ½** (`HalfRange`, 2026-10-23, standard axioms): `riemannHypothesis_of_range` —
  `PhotonSplitZeroRange`: for every `½ < θ ≤ 41999/48000` some offset `c` with `PhotonSplitZeroAt θ c`. The geometry and
  `c` may depend on `θ`, and nothing has to hold at `½` itself (at `s` it uses `θ = min((½ + Re s)/2, 41999/48000)`).
  No provider yet. For `θ ≥ 2/3` the no-common-zero half is vacuous (`noCommonZeroAt_of_two_thirds_le`). What is left is
  OpenAI's three probe clauses at a `θ`-dependent geometry. The walls say how far OpenAI's mechanism reaches:
  `θ ≥ 1/(1+z₀)` (`HalfRepair.central_low_floor`), but its central budget `13/16 + 3t ≤ 41999/48000 ≤ 37/42` is
  against dmax (`37/42 = 37ℓ/7`, prime supply), not the boundary, and PhotonHigh compiles with dmax < θ.
  `SplitWall.split_not_half`: with `b/12` removed and `z₀ ≤ 10/21`, `θ ≥ 9/16`. `½` needs a larger theta gain.
  **Where `z₀ = 1/6` comes from (read from the Lean, 2026-10-23):** OpenAI's high series
  `bareIdealHighSummand η u x w z I J K L` carries the row as `u · gen(L)⁶` (`bareIdealHighCoefficient`), with `u` a
  sixth-free row (`FreeRow`), and weights `L` by `fullIdealWeight (6*z) L = N(L)^{−6z}`. Summed over `L`, that is
  `L(·, 6z)`, the photon flavour `photonTargetEta0.L (6z)` (`PrincipalPhoton.principalRowIntegral_eq_photon`), with
  its pole at `z = 1/6`. The `z` line carries `X^{1/2−z} Z^{z−1}` (`sourceMultiplier`) and `∏ N(p_i)^{z−1} ≈ Z^{ℓ(z−1)}`
  (`principalRowIntegral`), i.e. `Z^{hz}` up to `z`-free factors, with `h = 1 − l_x + ℓ`. The low bound
  `Z^{l_x/2 + b/12}` (`SourceData.probe_low`, `8999/48000`) does not depend on `h`. So at `z = z₀`,
  `θ = l_x/2 + b/12 − c` with `c = −1 + z₀ + (½ − z₀)l_x + z₀ℓ` (`offsetAt` at `z₀ = 1/6`), which is `θ = 1 − z₀h + b/12`.
  **The photon's pole at `w = 1` cannot supply it:** `w` sits on the Gram column `K` (`N(K)^{−w}`, `Y^{w−1}` in
  `sourceMultiplier`). At `w = 1`, `Y^{w−1} = 1`, so its residue `mellin W₁ 1` is the normalization: `c` has no `l_y`
  term (`offsetAt lx ell`). Extra `K` length costs `b/12` on the low side. `z₀ = 1` on the rows needs a row series
  `L(·, z)` instead of `L(·, 6z)`, i.e. a row coefficient that is not periodic under sixth powers: a different
  detector from OpenAI's sextic one.
- **At every boundary θ** (`MotiveSpine`, 2026-10-23, standard axioms): `beta_le_of_photonSplitMotiveAt`,
  `zeta_ne_zero_of_photonSplitMotiveAt` (½ ≤ θ ≤ 41999/48000) — `PhotonSplitMotiveAt θ c` (clause 1′ at θ:
  continuation to `Re s > θ`, no common zero in `θ < Re s ≤ 2/3`). `M_S` is analytic on `Re s > 2/3`
  (`motiveProduct_analytic`), so **clause 1′ is proved for θ ≥ 2/3** (`motiveClauseAt_of_two_thirds_le`), with
  `L = M_S` and an empty band. **`beta_le_of_threeAt`, `zeta_ne_zero_of_threeAt`** (2/3 ≤ θ ≤ 41999/48000) —
  `PhotonSplitThreeAt θ c`: the three probe clauses (low, photon principal rows against OpenAI's own signal, free rows)
  **alone** give `β ≤ θ`. They need no Euler input and work on OpenAI's own source data with its own `S`
  (`EulerClauseTheta` had to enlarge `S`). The motive factor is named: `M_S(s) = IdealEuler.series ψ_{η,S} (6s − 3)`
  (`motiveProduct_eq_series`), with `ψ_{η,S} = motiveChar S η : Ideal O →*₀ ℂ`, `ψ(𝔭) = conj(angular 𝔭)⁶ η(𝔭)⁶` off `S`.
- **Hecke's continuation, proved; clause 1′ = no common zeros** (`MotiveHecke`, 2026-10-23, standard axioms). It runs on
  OpenAI's own `CubicFirstMoment.primitiveAngularHeckeInput_proved` (CubicMoment: entire continuation of primitive
  angular Hecke L-functions of every infinity type, standard axioms). That theorem was stated on the separate
  `Eisenstein = ℤ[ω] ⊂ ℂ` and is now bridged:
  - `eisEquiv : O ≃+* Eisenstein` (also the transport `CrossBlockPhoton` needs for OpenAI's cubic large sieve).
  - `chiOf η = η⁶` on `Residues q_η`. `chiOf_unitCompatible`: `η⁶θ_{−6}` is trivial on units.
  - `primData η` is the primitive inducing `ψ` mod `d`, and `primL η` is OpenAI's entire L of `ψθ_{−6}`.
  - `series_psiO_eq`: a term-by-term bijection of the ideal series over `Ideal O` with OpenAI's exponent-vector series.
  - `aph_eq_psiO` / `aph_eq_zero`: the prime values agree off `S ∪ {(λ)} ∪ {𝔭 | 𝔪_η}`.
  - `motiveProduct_eq_series_mul`: `M_S = L(ψ_O, 6s − 3) ·` (finite Euler polynomial).

  **`motiveContinuation`**: `motiveL S η` is entire and equals `M_S` on `Re s > 2/3`. **`motiveClauseAt_iff`** (θ ≥ ½,
  every `S`): `MotiveClauseAt θ S ↔ NoCommonZeroAt θ`, where `NoCommonZeroAt θ` says `primL η (6s − 3) ≠ 0` at every zero
  of `L(η, s)` with `θ < Re s ≤ 2/3`, for every primitive η. It does not depend on `S`.
  **`rh_of_photonSplitZero_half`, `riemannHypothesis_of_photonSplitZero_half`** (also S4) — `PhotonSplitZeroAt (1/2) c` =
  `NoCommonZeroAt (1/2)` ∧ `PhotonSplitThreeAt (1/2) c`. **Open inputs, all named:** the no-common-zero condition between
  `L(η, s)` and OpenAI's `L(ψ_η θ_{−6}, 6s − 3)` on `½ < Re s ≤ 2/3`, the low bound, the photon principal rows, and the
  free rows. `beta_le_of_photonSplitZeroAt` holds at every `½ ≤ θ ≤ 41999/48000`.
- **Free rows: OpenAI's cubic large sieve on `O`** (`CubicSieveTransport`, 2026-10-23, standard axioms). OpenAI's
  `CubicFirstMoment.cubicLargeSieve` is moved through `eisEquiv`:
  - `cubicChar_eq_cubicSymbolAtPrime`: O-side `cubicChar` = OpenAI's `(·/π)₃`, prime by prime.
  - `cubicSymbol_eq_cubicSymbolO`: the same for any primary modulus.
  - **`cubicLargeSieveO`** and `cubicLargeSieveO_dual`: moduli outside or inside, by OpenAI's reciprocity.
  - `finiteSexticRow_two_eq_cubicSymbolO`: CrossBlockPhoton's `j ≡ 2` row of a squarefree block is the cubic symbol of its
    modulus; `j ≡ 4` is its conjugate.

  **`cross_block_cubic_rows`, `_four`**: `Σ_{u ∈ ballO B} |Σ_{c ∈ T} w_c row_c(j; u)|² ≤ C(AB)^ε(A + B + (AB)^{2/3})
  Σ|w_c|²` for `j ≡ 2, 4`, blocks primary squarefree of norm ≤ A. **Not covered:**
  - the mixed cubic rows (non-squarefree moduli);
  - the odd-`j` (quadratic/sextic) rows;
  - free rows that are not primary squarefree;
  - mean square → the pointwise cancellation `CrossBlockPhoton` names.
- **Obstruction (2026-10-23): OpenAI's exceptional Gram block is not a photon Gram.** For `LowPhotonBound`'s
  `hcusp`/`hph` the hope was `K_exc = ⟪P row_i, P row_j⟫`. That cannot hold: each exceptional-frequency block
  (`canonicalLatticeBlock`) has the archimedean kernel `Û(T/(xy))` (`U = lowGaussMajorant`), which is indefinite at
  every `T > 0` (numerics: side notes `euler_half/kernel_psd.py`). The block is also coupled by `sexticReciprocityPhase`
  and `localExtension`. A photon Gram is PSD. That is at **fixed time** `v`. **Over time** (after `∫ dv`) the kernel
  is PSD where `J₀ > 0` and negative where `J₀ < 0`, and its positive spectrum decays fast: outside the top 5
  directions it is `≤ 1.6%` of the top eigenvalue (`euler_half/kernel_time*.py`). Complex time is a congruence and
  changes nothing; for the time-integrated kernel this is now a theorem (`LowPhotonTimeKernel.timeIntegrated_kernel`:
  the same right side on every line `Re s = σ`). So the photon split goes after the time integral (`lowSeparatedIntegral_actual_gram`), with a
  small photon family per class. This fits `PaymentPhoton.paid_nonneg`.
- `HilbertPolya.riemannHypothesis_of_lemmaA` / `zeta_ne_zero_of_lemmaA` — `HilbertPolya` — `LemmaA T η c` for every primitive η.
- `HalfFill.rh_of_probePair_half` — `HalfFill` — the probe pair at ½.
- `ProbeOnly.zeta_ne_zero_of_probe_bounds` — `ProbeOnly` — probe bounds.
- `CMTower.riemannHypothesis_of_window_bounds`, `CMLevels.riemannHypothesis_of_levels`, `CMShift.riemannHypothesis_of_shifted_levels`,
  `HalfConnect.riemannHypothesis_of_towers` — those files — a level family for every primitive η with a window bound.
- `QuadraticSwing.zeta_ne_zero_quadratic_swing` — `QuadraticSwing` — **sorry** (probe, low bound, high bound at θ = 3/4).

**Through S2 (signal at ½ for the photon target η₀ = ζ·L(χ₋₃)):**
- `PhotonSignal.riemannHypothesis_of_eta0_signal` — `PhotonSignal` — `signal η₀ 1 c = O(x^{½+c+ω})` for every ω > 0.
- `PhotonSignal.PhotonSignalTower.riemannHypothesis_of_photon_signal` — `PhotonSignal` — shifted window bounds on a `PhotonSignalTower`.
- `RHTie.riemannHypothesis_of_photonWall` — `RHTie` — `PhotonWall P c`.
- `PhotonWallBox.riemannHypothesis_of_boxes` — `PhotonWallBox` — box bounds for `P : PhotonSignalTower`.
- `TowerProbe.riemannHypothesis_of_photon_towerZeros` — `TowerProbe` — `TowerZeros`.
- **On actual photon levels** (`levels : ℕ → PhotonLevel photonTargetEta0`, with `‖S n‖ ≤ A n^α`, α < 2, `N_k → ∞`, `q_k → ∞`):
  - `PhotonLevelSignal.riemannHypothesis_of_photonLevels` — window bound for the levels' signal tower.
  - `LevelTower.riemannHypothesis_of_level_boxes` — box bounds on the levels.
  - `LeeYangPrimes.riemannHypothesis_of_tailSubordinate` — `TailSubordinate levels`.
  - `TailEventually.riemannHypothesis_of_tailEventually` / `_of_tailGolden` — `TailEventually levels` / `TailGolden levels`.
  - `TailOpenAI.riemannHypothesis_of_strip` (also S3, S5) — `LevelContinuation levels` + the tail clause for
    `ω ≤ 17999/48000` only. Above 41999/48000 OpenAI supplies it (`TailOpenAI.tail_above_openai`).
  - **On the constructed levels** (`PhotonLevelsRH`, `levels := photonLevels`, with `hS`, `hN`, `hq` discharged):
    `riemannHypothesis_of_photonLevels_strip` — `LevelContinuation photonLevels` + the strip tail clause;
    `riemannHypothesis_of_photonLevels_tail` — `TailEventually photonLevels`.
  - **`PhotonContinuation.riemannHypothesis_of_photonLevels_strip_only`** — the strip tail clause **alone**
    (`ω ≤ 17999/48000`, boxes reaching into `½ < Re s ≤ 41999/48000`). `LevelContinuation photonLevels` is proved
    (`levelContinuation_photonLevels`). This is route B's only open input.
- **Sorry:** `PhotonSignal.riemannHypothesis_of_photon_complexTime`, `TowerProbe.riemannHypothesis_at_half`.

**Through OpenAI's signal lemma directly (S2 core only):**
- `MotiveEuler.rh_of_probe_motive_half` — `MotiveEuler` — `UniformCommonProbeMotive (1/2) c` (Euler clause loosened to `H(ρ) ≠ 0`;
  the 2/3 wall = the ch9 motive's L-function).

- **The level zeros** (`PhotonLightUp`, 2026-10-22, standard axioms, on `photonLevels`): where `L(η₀) ≠ 0` on a compact
  part of the strip the levels are eventually zero-free (`photonLevels_eventually_zeroFree`); limits of level zeros are
  zeros of `L(η₀)` (`photonLevels_limit_of_zeros`); every zero of `L(η₀)` is lit by level zeros within any `ε`
  (`photonLevels_light_up`, Hurwitz); so `L(η₀)` is zero-free on `½ < Re s < 1` **iff** the levels are eventually
  zero-free on every compact part of it (`photonLevels_strip_zeroFree_iff`). **Narrowed by OpenAI:** above `41999/48000` the level
  zeros die unconditionally (`photonLevels_zeroFree_above_openai`), so the open input is `L(η₀) ≠ 0` on
  `½ < Re s ≤ 41999/48000` only (`photonLevels_narrow_iff`); `riemannHypothesis_of_narrow`,
  `riemannHypothesis_of_levels_zeroFree` give Mathlib's `RiemannHypothesis` from it. Measured (`wigner/sweep.py`): the four
  zeros below height 16 light up at j = 3–6 and lock onto Re s = ½ (≤ 4.8e−9 at j = 32); none off the line from j = 8.
- **The levels collectively** (`PhotonCollective`, 2026-10-22, standard axioms). For `photonLevel j`,
  `M_j(s) = 36 C_j(s) + 6[Λ_b(s)(j^{s/2}+j^{−s/2}) + Λ_b(s−1)(j^{1−s/2}+j^{s/2−1})]` on `0 < Re s < 2`, `s ≠ 1`
  (`level_M_eq`), where `C_j` is the Mellin transform of the connected theta `ψ(t/√j)ψ(t√j)` and `ψ = θ_b − b₀ − b₀/t`
  (`psiR_mellin`: Mellin `ψ = Λ_b` on the whole strip). Over all dilations `j > 0`:
  `∫_0^∞ C_j(s) j^{z−1} dj = Λ_b(s/2−z)Λ_b(s/2+z)` (`double_mellin`), so on the centre line
  `∫_0^∞ C_j(1+2ix) j^{y−1} dj = |Λ_b(½+y+ix)|²` for `|y| < ½` (`collective_moment`).
  - `PhotonCollective.riemannHypothesis_of_collective` — no collective moment with `0 < y < ½` vanishes. By
    `completed_eq_zero_iff_moment` this input is *equivalent* to `L(η₀)` zero-free on `½ < Re s < 1`.

**Not bolted to OpenAI (reach Mathlib's `RiemannHypothesis` through Hurwitz / Mathlib only):**
- `WardGrassmann.riemannHypothesis_of_wardConvergence` — `WardConvergence` (Ward-renormalized Euler products converge
  locally uniformly on Re s > ½).
  - **Cornered** (`Corner`, standard axioms): every finite Ward product is zero-free on `Re s > 0` (`wardProduct_ne_zero`);
    `WardConvergence ↔ WardBounded` (`wardConvergence_iff_bounded`, Vitali from TauCeti), so the input is exactly a bound
    on `|R_n(s)|` uniform in `n` on compacts of `Re s > ½` (`riemannHypothesis_of_wardBounded`). The levels' collective
    kernel `Λ_b(a)Λ_b(b)` satisfies every Plücker relation identically (`collective_plucker`), zeros included.
- `PhotonSector.riemannHypothesis_of_photonTower` — `PhotonTower` + `LocallyZeroFree`.
- `PhotonRenorm.riemannHypothesis_of_renormalized`, `RHTie.riemannHypothesis_of_zeroFree_levels` — `RenormalizedTower` + `LocallyZeroFree`.
- `SymmetricLevels.riemannHypothesis_of_symmetricLevels` — `SymmetricLevelTower`.
- `Hurwitz.riemannHypothesis_of_zeroFree_limit` — zero-free `F_k → L(η₀)` locally uniformly on Re s > ½.
- `CMTower.riemannHypothesis_of_zeta_ne_zero` — glue: `ζ ≠ 0` on Re s > ½ ⟹ Mathlib's `RiemannHypothesis`.
- **Sorry:** `PhotonSector.riemannHypothesis_of_photon`, `SymmetricLevels.riemannHypothesis_of_symmetric`.

- **OpenAI's boundary moved to ½ (test, 2026-10-22; reverted, tree unchanged):** six proofs fail —
  `ParametersCentralBudget:24` (row exponent `13/16` must sit below the boundary), `Detector/EulerRegion:32,38,57,58`
  (Euler-correction exponents), `Supremum:42` (low side, `LowCommonBound`'s `8999/48000`). The repair (shorter rows)
  breaks the low side: `HalfRepair.central_low_floor` gives `θ ≥ 1/(1+z₀)`, i.e. `6/7` for the cubic theta
  (`floor_cubic`), `2/3` for `z₀ = ½` (`floor_half`); `½` needs theta gain `z₀ ≥ 1` (`half_needs_gain_one`).
  `Ceiling.ceiling_any_cancellation`: with OpenAI's constants nothing goes below `583/832`.
  With the photon split wired in (`GramPhotonSplit.low_exponent_of_split`, `κ ≥ b/6` removes the `b/12`) the floor is
  unchanged (`HalfRepair.photon_split_floor`): at best `6/7`, not `½`.

**The theta-gain test (2026-10-24, `PhotonGainTest`, standard axioms).** The gain is the pole of the row series
(`gain_is_pole`: `L(η₀, n z)` has its pole at `z = 1/n`); the exceptional Gram cost of `n`-th power symbols is
`P^{1/n}` collisions (`nthPower_count_le`), all `P` for untwisted rows (`untwisted_count`), whose large-sieve constant is
the full `|U|·|C|` (`untwisted_sieve`). `GainDesign n κ …` = `Ceiling.Design` with gain `1/n`, Gram cost `b/(2n)` and the
row length `l_x + l_y + ℓ ≤ 1`. Exact optima, proved and attained: OpenAI's sextic rows `13/15` (`sextic_floor`), with
cross-row square-root cancellation `374/457` (`sextic_sieve_floor`), quadratic symbols `3/5` (`quadratic_floor`). **The
photon detector (`n = 1`) meets every constraint at `σ₀ = 0`** (`photon_free`, `photon_half`): the design obstructs
nothing at gain 1, so the exponent bookkeeping does not decide it. What decides it is whether a probe with untwisted rows
has a low bound that is not the signal bound itself (every untwisted row is OpenAI's principal row, `PrincipalPhoton`).

**The gain-1 probe, built (2026-10-24, `PhotonProbe`, `PhotonProbeLow`).** OpenAI's principal row is
`gainRowIntegral 6 (1/6)` (`principalRowIntegral_eq_gain`); the gain-1 row carries `L_photon(z)·E_S(z)`. Its double
residue at the poles `z = w = 1` is `N·signal(η, H·B, c₁)` with `c₁ = −l_x/2` (`photon_residue_signal`), and
`J₁ = N·signal + remainder` exactly (`photonProbe_decomposition`). In `PhotonSplitAt`'s clauses: Euler `H = 1`
(`euler_one`), no free rows (`free_one`), principal vs signal `principal_one`. Low side: untwisted rows lie on one
photon, the cusp part is zero and Cauchy–Schwarz is an equality (`untwisted_cusp_zero`, `untwisted_split_attained`,
standard axioms). **`photon_low_iff_photonSignal`: the gain-1 probe's low clause at `½` is exactly
`PhotonSignalInput (−1/8)`, the hypothesis of `PhotonSignal.riemannHypothesis_of_eta0_signal`** (at every offset,
`photonSignalInput_iff`). Sorry leaves: `photonContour_holds` (the contour side conditions for `H = B = 1`) and
`photon_remainder_isBigO` (the remainder `O(Z^{a + c₁ − σ₁})` for `a > β`). So gain 1 gives no low bound of its own: up to
an `O(Z^{7/80})` remainder it is `HalfFill`'s `J := signal`.

**The thesis's Lee–Yang seam, concretely (2026-10-24, `WeilParity`, standard axioms, no sorry).** The thesis's
`riemann_hypothesis` (`thesis_final/.../RHProof/Main.lean`) rests on the axioms `weil_is_lee_yang_partition_holds`
(receipt 209) and `schur_closure_yields_lemmaL`; its ledger says it is not an unconditional proof. Here the Weil
distribution is defined on the prime side (`weil`: pole terms, `Σ Λ(n) n^{−½}(g(log n) + g(−log n))`, archimedean term
through `Re ψ(¼ + ir/2)`; Weil 1952, Iwaniec–Kowalski 5.12). Proved:
* `weil_comp_neg`, `weil_odd`, `weil_add_odd`: the Weil distribution is even (the `s ↦ 1 − s` symmetry) and kills odd
  functions.
* **`weil_parity_split`**: `W(g ⋆ g̃) = W(g_e ⋆ g̃_e + g_o ⋆ g̃_o)`: the cross-parity coupling is exactly zero.
* **`weil_lee_yang_partition`, `parity_oddPart_zero`**: the parity partition function `Z(z) = g(z²) + z·h(z²)` has
  `h ≡ 0`. So the thesis's axiom `weil_is_lee_yang_partition` holds as a theorem, with a trivial ratio bound, and the
  re-proved Blaschke engine applies (`parity_nonvanishing`). Receipt 209's "cross ratio = 1 at every prime" came from its
  `e^{y/2}` weight and rank-one per-prime matrices. Every prime term is parity-even, so there is no per-prime coupling
  for `GraphRH`/`WilsonPencil` to bound.
* `weilPositive_of_sectors`, `sectors_of_weilPositive`: Weil positivity ⟺ even-sector ∧ odd-sector positivity.
* `riemannHypothesis_of_sectors`: RH, with open inputs `WeilCriterion` (Weil 1952, classical), `ArchIntegrable` of
  convolution squares (classical), `EvenSectorPositive` (receipt 210: the mode rides exactly zero) and `OddSectorPositive`
  (receipt 210: numerical 15× margin). With `h = 0` the Schur complement is the even block itself, so the seam
  `schur_closure_yields_lemmaL` carries all of RH's content.

**The thesis's RH Lean, ported (2026-10-24, `lean/OAI/Thesis/RHProof/`, 29 files).** Copied from
`thesis_final/14_number_theory/rh_proof/lean/` (read-only) with imports `RHProof.X → OAI.Thesis.RHProof.X`; 24 files
byte-identical otherwise; every thesis `axiom` kept as written. SpherePacking is not a dependency here: `LPBridge`, `CKMRV32`
dropped unused imports; `BW32Rootless`, `MagicFunction32` now use Mathlib's versions of the SpherePacking facts; `CKMRV`'s
six re-exports are named sorries citing their SpherePacking theorems (no RH route uses them). `wiring_report.sh` now
traces the thesis targets and lists non-standard axioms as `[AXIOM a]`; CLOSED requires no non-standard axiom. Thesis
routes, Lean-traced: `riemann_hypothesis` rests on 7 axioms (`weil_is_lee_yang_partition_holds`,
`schur_closure_yields_lemmaL`, `weil_is_lee_yang_partition`, `LemmaL`, `WeilPositivity`, `theorem_P`, `theorem_R`);
`rh_via_lee_yang_schur`, `rh_via_lp`, `rh_via_transport`, `rh_of_lemmaL` take their open step as a hypothesis plus the
Lemma-L axioms; `riemann_hypothesis_via_gram` rests on 18 axioms (CCM/Gram/prolate and the QuartetForcing receipts).
`WeilParity` (above) proves `weil_is_lee_yang_partition`'s content concretely with `h = 0`; the content of
`schur_closure_yields_lemmaL` is `EvenSectorPositive ∧ OddSectorPositive`.

**The archimedean place, joined (2026-10-24, `ArchimedeanJoin`, standard axioms, no sorry).** One Γ-factor,
`Γ(¼ + it/2)` (the factor of `Γ_ℝ(½ + it)` in `completedRiemannZeta`), carries all the archimedean objects:
* its modulus is the thesis's throat measure (Lemma A; `Throat` proves its Fourier side `1/√cosh` positive-definite);
* its phase is the Riemann–Siegel `θ` (Gram points at `θ = nπ`): `gammaArg_polar`;
* its log-derivative is the Weil archimedean weight.

`riemannSiegelTheta_hasDerivAt`: `θ'(t) = ½ Re ψ(¼ + it/2) − ½ log π` (off the `arg` branch cut). `archWeight_eq`: the
Weil weight is `2θ' + log π`. **`weil_eq_phase`**: `W(g) = poles − primes + (1/π) ∫ Re ĝ(r) θ'(r) dr`, given Fourier
inversion at `0` (`CosineInversion`, classical, named) and integrability. So `WeilParity`'s open even-sector
positivity reads: the poles plus the Riemann–Siegel phase velocity (the smooth zero density `θ'/π`) dominate the primes
on even test functions.

**The Brandt tower in its own form (2026-10-24, `Bridge/BrandtTower.lean`, standard axioms except one named input).**
The thesis's Brandt object (`lean_rh_final/RHClose/HeckeLOperator`, `InvoluteQToP`, `BrandtVPhotonSplit`) in the
Bridge: Hecke matrices `T n` on `Fin H`, Eichler weights with `T n i j · w_j = T n j i · w_i`, the photon law
`T n 𝟙 = σ₁(n) 𝟙`, and **Ramanujan stated correctly on the cusp space** (`⟪w, 𝟙⟫ = 0 → ‖⟪w, T ℓ w⟫‖ ≤ 2√ℓ ⟪w, w⟫`;
the thesis's `deligne_bound` with `hcusp : True` proves `False`). Proved: every `T n` is self-adjoint for the Eichler
inner product (`ip_mulVec_left`); the exact photon/cusp split of every pairing (`ip_mulVec_split`:
`⟪v, T n v⟫ = σ₁(n)‖⟪𝟙, v⟫‖²/⟪𝟙, 𝟙⟫ + ⟪v^c, T n v^c⟫`); the pairing bound at a prime (`pairing_bound_prime`).
**`cusp_bound_all` proved (2026-10-24, Sonnet pass): Deligne at every `n ≥ 1` coprime to `p` from Ramanujan at the
primes**, through `chebyshev_vec_bound` (symmetric operator with numerical radius `≤ 2c` ⇒ a Hecke-recursive sequence
has `‖x_k‖ ≤ (k+1)c^k‖x_0‖`, via `LinearMap.IsSymmetric.eigenvectorBasis`), the transport of the Eichler metric to
Mathlib's Euclidean space (`toE`, `Op`, conjugation by `diag(√w_i)`), cusp-space invariance (`Op_mapsTo_K`),
`prime_pow_norm_bound`, and multiplicativity (`cusp_norm_bound`). So `pairing_bound` is sorry-free: the whole module is
on standard axioms. Indices are positive (`0 < n`): at `n = 0` the fields do not constrain `T 0`, counterexample on
record in the Sonnet report. No
`BrandtTower` term is constructed (needs the supersingular module), and no CM vector is tied to `L(η, s)` (Deuring's
window stays `LevelOf.cm_window`). **Reading (2026-10-24):** every Brandt object is a forward (`L`) object with
Deligne control; OpenAI's slot needs a short dual (`1/L`-type) probe with a sieve low bound. The level signal as
probe through S1 already exists (`CMLevels`, `HalfConnect`, 2026-10-20) with `WindowBound` as its input, and
`HARD_LOOK_2026-10-20.md` shows that input is RH-strength. So the Brandt bit supplies level data, not the low bound.

**Full Bridge sweep (2026-10-24; four agents read all 119 Bridge files and the 29 ported thesis files; notes
`side-session-notes/local_98df055e…/agent_sweep_{0..3}.md`).** Nothing in the tree supplies any of the 16 provider-less
open inputs (`PhotonSplitAt/ThreeAt/ZeroAt/ZeroRange/MotiveHalf`, `ProbeBoundsAt`, `TailSubordinate`, `TailGolden`,
`RenormalizedTower.LocallyZeroFree`, `HilbertPolya.LemmaA`, `WeilCriterion`, `ArchIntegrable`, `Even/OddSectorPositive`,
`CKMRVd32`, `throat_identification`); among themselves they are nested (e.g. `TailSubordinate ⟹ TailEventually ⟺
TailGolden ⟺ hstrip` on `photonLevels`). Wired from the sweep:
* **`noCommonZero_descB` removed** from the main chain: `DescentBMotive.noCommonZeroAt_mono`,
  `noCommonZero_descB_of_half`, `beta_le_descB_of`; the ½ chain's high bound takes `β ≤ θ_B` as a hypothesis
  (`half_patches.py`), supplied on the motive route from `NoCommonZeroAt (½)`. `riemannHypothesis_half_motive` now has
  **18 sorry leaves** plus `NoCommonZeroAt (½)`.
* `PhotonLevelsRH.riemannHypothesis_of_photonLevels_golden`, `_subordinate`: the level hypotheses discharged.
* **`MarginWalls` (standard axioms): 11 of the 18 leaves are false as stated**, refuted against the leaves' own statements:
  the nine source margins (OpenAI's high and floor margins are tight at `8999/48000`; any lower threshold breaks them;
  the balanced bin at `δ = 0`) and `source_gram_power_{descA,descB}` (the left side is `Z^{8999/24000}` at every
  boundary). With `HalfEulerWalls` (6), **17 of the 18 leaves are refuted in Lean**; the 18th,
  `source_compensated_gram_sqrt_half`, is false by exact arithmetic (left `≥ Z^{17/96}`, right `√3·Z^{−3/16}`). The
  chain's remaining leaves are OpenAI's geometry-tuned bounds below the boundary they were tuned for: completing the
  chain needs per-boundary geometry and a larger theta gain, not proofs of these statements.
* **`ThesisAxiomCheck`: two thesis axioms prove `False`.** `GraphRH.deligne_bound` (it bounds every real `lam`) and
  `GramPoints.gramPoint_exists_unique` (the thesis's θ uses the principal `arg`, so `θ(t) < 0` for `t > 2π`). The
  second makes `RHProof.Main.riemann_hypothesis_via_gram` vacuous as formalized. (Sweep 3 also reports
  `LeeYang.lee_yang_circle_theorem` inconsistent; not re-checked.)

## 4. What is not constructed

- **The photon levels are constructed** (`Bridge/PhotonLevelCM.lean`, 2026-10-22, standard axioms):
  `photonLevel j : PhotonLevel photonTargetEta0` for every `j ≥ 1`, at `q = 3j`, window `N = j`, `C = 576`, with
  `θ_S(t) = 36 θ_b(t/√j) θ_b(t√j)` (`theta_level`) and the weight-2 law from the target's weight-1 law
  (`levelCoeff_fricke`, i.e. from OpenAI's `HeckeTheta.pair`). `photonLevels k = photonLevel (k+1)`, with
  `photonLevels_N`, `photonLevels_q` (both → ∞).
  The level hypotheses are discharged: `photonLevels_coeff_bound` (`‖S_k(n)‖ ≤ 600 n^{3/2}`, uniform in k, from the
  lattice-point count `sum_card_fiber_le`), `photonLevels_N`, `photonLevels_q`. `LevelContinuation photonLevels` is proved
  (`PhotonContinuation`: Δ and the far tails entire via `tail_mellin`; `D_k → 0` locally uniformly on `0 < Re s < 4`;
  `TailOpenAI.LevelContinuation` now asks for that strip, which is all `tail_above_openai` uses). Still open for route B:
  the tail clause on the strip only. Before 2026-10-22 no `PhotonLevel` term existed (Lean check `TraceTerms.lean`).
- No `PhotonSignalTower`, `PhotonTower`, `SymmetricLevelTower` or `HilbertPolya.Tower` satisfying the RH hypotheses is
  constructed. `LevelTower.levelTower` builds a `PhotonSignalTower` *from* given levels; `PoleCheck.constTower` builds a
  `RenormalizedTower` (the constant one, which is zero-free iff RH).

## 5. Supporting results (proved, standard axioms; not RH reductions themselves)

Per-prime and per-level structure: `GraphRH`, `LeeYangPrimes.level_euler_sites_nonzero`, `WilsonPencil` (QED Wilson kernel
= Hecke pencil at 2; metric positive iff Ramanujan; photon = indefinite direction), `BowenLanford` (level determinant =
product of pencils; every function of `2^{−s}` is `2πi/log 2`-periodic, so no tower of them reaches ζ or `regL η₀`).
Archimedean: `Throat`, `Archimedean`. Probe-side exact identities: `ProbeBraid`, `ContractProbe`, `ContractHigh`,
`PrincipalPhoton`, `JoinUp`, `PhotonPrincipalSplit`, `CrossBlockPhoton`, `GramPhotonSplit`. Walls/exponents (OpenAI's
architecture): `EndpointTheta`, `GeneralRowNorm`, `SplitWall`, `Ceiling`, `TeethFit`, `TeethContour`, `FieldWall`.

The thirteen modules this file never named before 2026-10-24 night (headers read that night; all sorry-free and standard
axioms except where said):
* `CMStripLevel` (460 lines, Oct 20): the strip levels' definitions and level-wise facts (theta functions, completed function,
  Fricke identity, why the dual vanishes on the window); scope note: trivial-character levels have `D = S` on the window and
  the dual carries `p^{1−σ}`, so they do not reach ζ. The convergence itself is `CMStrip.strip_tendsto`.
* `DualCancel` (192, Oct 20): which CM vectors can have their dual cancelled. Real-character obstruction: a cancelled dual
  means no weight on any real character, so ζ and `ζ_K` must come from the photon (Eisenstein) sector; complex characters
  (`ψ² ≠ 1`) cancel, measured exactly at `p = 5003, 20021, 50021`.
* `PhotonTargetEta0` (578), `PhotonLevelBound` (224), `PhotonFrontAny` (171) (Oct 20): the ζ tower's target is the `ℤ[ω]`
  theta at `Q = 3` with `L_b = L(η₀)` (OpenAI's trivial character), its functional equation from OpenAI's `h_feq`; the strong
  front `‖R − L_b‖ ≤ ‖1/Γ‖·(window tail + e^{−c√q})` and `photon_zero_pinned`, then at every scale (`scale 3 < 1`) and on
  OpenAI's `LFunction η₀` (`photon_zero_pinned_eta0`).
* `LowContour` (360, Oct 20): OpenAI's `27/80` contour is the motive factor `(1 − R)⁻¹`; `coordR_bound_sharp` (their `R`
  bound fails below `27/80`); `residualClosed_low_bound` for `z.re ≥ 7/40`; `∏(1 − R)⁻¹ = L(λ̄η⁶, 6x + 6z − 4)`.
* `LowPhotonCauchy` (85, Oct 20): the photon split inside OpenAI's low Cauchy–Schwarz step (`lowSeparatedIntegrand_photon_cauchy`),
  sorry-free (an earlier line here said "1 sorry": that was the word "sorry-free" in its docstring). The Gram step that
  follows it is in `LowPhotonBound`.
* `DeBruijnLadder` (65, Oct 20): OpenAI's `7/8` as the zero strip `|Re ρ − ½| ≤ 3/8`, the input of the thesis's
  `LambdaWeld.lambda_le_of_zeros_near_line` (`Λ ≤ 9/128` in the thesis normalisation); the ladder `θ ↦ (θ − ½)²/2`.
* `HalfLinesBeta` (49), `HalfLinesEuler` (404), `HalfLinesRows` (286), `HalfLinesSelected` (539) (Oct 21–22): the parts of
  the generated ½ chain that survive: OpenAI's first-region Euler bounds, free-row contour moves and selected local factors
  re-proved on `Re x ≥ ½` with the margin carried by the tail `FirstTail`; `betaLine = max β (51/100)` for the energy
  certificate. The chain's 19 leaves are refuted or redundant (§8, Oct 21–23).
* `Constant232` (75, no header): OpenAI's `unramifiedClosed_open_region_bound` restated at `41999/48000` with constant `232·Q^{−17/10}`
  (`hw ≥ 9/10`, `hz ≥ 4/25`), imported by nothing (an orphan of the in-place boundary edit).

**Read in full 2026-10-24 night (Tom: "how about you look at those 13 and tell me").** Who consumes them: `CMStripLevel` is
imported by `CMStrip` and `BrandtProbe`, so it is the `StripLevel` structure the whole forward route (§7.9,
`brandt_rows_zeroFree_iff`) stands on, not a side module; `DualCancel` by `PhotonSector`; `PhotonTargetEta0` by
`PrincipalPhoton`, `PhotonLevelCM`, `PhotonFrontAny`; `PhotonFrontAny` by `PhotonLevelSignal`, `ConnectPhoton` (the ζ
tower's front, §7.9 last paragraph); `LowContour` by `DescentBGlobal`, `HalfEuler`, and its continuation to `Re z > 7/40`
rests on the named Prop `MotiveContinuation` (Hecke's theorem for `L(λ̄η⁶, ·)`, not formalised); `DeBruijnLadder` by
`HalfFill`; `HalfLinesBeta` by the ~60 `HalfLinesEnergy` modules and `HalfLinesEuler/Rows/Selected` by `TupleBound`,
`SourceTransport`, `WGrowth` (the ½ chain whose 19 leaves are refuted, §8); `LowPhotonCauchy` by `LowPhotonBound`,
`ProbeBraid`, `LowPhotonTime`. **None of the thirteen contains the √5 / pentagonal / projection work.** In the Bridge that
strand is `FifthFrequency`, `Chirality`, `Boundary0874`, `GoldenEndpoint`, `GoldenPhase` (bit 13), `FieldWall`
(`golden_only`: `ℚ(ζ₅)`, `z₀ = 1/10` gives `σ₀ ≥ 11/12`; `all_three`: √2, √3, √5 together in `ℚ(ζ₁₂₀)` gives `143/144`,
worse; both numbers are under-estimates, since `FieldWall` uses the penalty `(M − 1)/2` retracted on 10-21 for
`(M + ℓ − 1)/2`, §8; the ordering by `z₀ = 1/n` is unaffected) and the golden ladder `TailEventually.TailGolden` / `PhotonLevelsRH.riemannHypothesis_of_photonLevels_golden`
(box heights `φⁿ` suffice by nesting: a bookkeeping use of φ, not arithmetic). The Sage behind it is in
`thesis_final/16_riemann_hypothesis/review_checks_2026-10-19/openai_quasi_rh/` (`wick_zeta5.sage`, `golden_*.sage`,
`coxeter_sheets.py`), recorded in the gap note §4h–4j.

## 6. How to work here

1. Start: `git log --since=<two days ago> --reverse` on `thesis-bridge`, then this file. Re-run the trace scripts if the
   tree changed.
2. Work in OpenAI's Lean plus `lean/OAI/Bridge` only. New results bolt onto a socket in §2; say which one.
3. Build every Bridge module together; `#print axioms`; report sorries and non-standard axioms by name. Then run
      `lean/scripts/wiring_report.sh` (Lean-generated: for each RH / ζ ≠ 0 / β ≤ θ theorem, its sorry leaves and open inputs;
   **2026-10-24 night: 126 targets, 5 closed** (`TailOpenAI.beta_le`, `HalfLines.le_betaLine`, three thesis zero-free-region
   theorems), 29 with sorry leaves, 28 distinct `[OPEN …]` predicates; the `Discharged` theorems appear with
   `ArchIntegrable` and `TailTheta` gone: `riemannHypothesis_of_sectors'` needs exactly `WeilCriterion`, `EvenSectorPositive`,
   `OddSectorPositive`; `beta_le_of_probe_bounds'` needs exactly `ProbeBoundsAt` over the exclusion sets containing a fixed
   one. Run it under **zsh**, with every Bridge and `RHProof` module built first: `find OAI/Bridge OAI/Thesis/RHProof -name
   '*.lean' | sed 's|/|.|g; s|\.lean$||' | xargs lake build` (zsh does not word-split an unquoted variable; the report's
   own run script needs the `.olean`s of everything it imports).
4. A theorem is "wired" only when its hypotheses are actually supplied, not when its module imports compile.
4a. **Slice, do not copy (Tom, 2026-10-24).** Keep OpenAI's S1, S2, S5. Do not generate another parametric copy of
   their chain (`gen_half.py`, `gen_photon_high.py` were that; their leaves are refuted). A new probe must be built from
   the thesis's bits in OpenAI's shape (§7.3). A failing step becomes a named input with a docstring, never a new
   "RH from X" spine. Read the bit's full Lean cluster before mapping it (§7.1 lists the files).
5. Commit at the end of every working step (message ends with the session model's `Co-Authored-By` line); never push to
   `origin`; no git worktrees; never delete without Tom's word; `thesis_final/` is read-only from here.
6. **The map records negatives (Tom, 2026-10-24 night).** Every route tried and failed, every scratch numerical test and
   its number, every certificate that holds only on unproved inputs, and every correction goes into §8 the day it happens,
   with a pointer to its record (Lean module, `research/sage_*/RESULTS.md`, `research/notes/*.md`, side-session note). A
   result recorded only in a transcript, scratchpad or side-session note is not recorded. Before proposing a route, read §8.

## 7. The slice: the thesis's bits in OpenAI's structure (2026-10-24)

### 7.0 The instruction

Tom, 2026-10-24, in his words as far as they go: the Bridge has "not had the balls to slice up OpenAI's proof"; he does
not want OpenAI's probe used; "the bridge and thesis bit should be connected, all the bits together should be enough
to prove RH, but the structure, how they fit, I was hoping to emulate using the OpenAI"; "integrate the bits, but
not the equality to ½ seriously"; "on its own if needed"; "all of the convergence and analytical work has been
pencilled in Sage the last few days" (2026-10-20 to 23, §7.4). So: OpenAI's architecture (contract → signal →
continuation, §1–§2) is the template; the components are his; the target boundary is whatever the bits give.

### 7.1 OpenAI's slot, precisely

The contract `ForceHalf.PrimitiveContractAt θ c ω σ` asks, for every primitive η, for a masked χ, an Euler correction
`H` (`‖H − 1‖ ≤ ½` on `Re s > θ`), and a probe `J : ℝ → ℂ` with
* **low bound** `J = O(x^{θ+c+ω})` as `x → ∞`, **independent of β**;
* **high bound** `J − signal χ H c = O(x^{β+c−σ})`, which may use `β` (the family's zero supremum).
`signal χ H c x = x^c · mellinInv(−2)(amplitude(−·)) x` with `amplitude = H · (1/L(χ)) · gaussian`: the signal is the
Gaussian-smoothed inverse Mellin transform of **`1/L`**. Zeros of `L` are its poles; the Gaussian `e^{(s−5/6)²}` makes
the signal at `x` see only zeros of height `≲ √log x`. S2 (`Continuation.nonzero_of_regularized_signal`) turns "signal
small" into "no zero"; S1 (`ForceHalf.beta_le_of_probe_at`) turns the contract into `β ≤ θ`; S5 is reciprocal growth.

How OpenAI fills it: `J = F.probe η` is a **short dual object**: Dirichlet polynomials in dual variables (Poisson /
sextic reciprocity, lengths `X = Z^{l_x}, Y = Z^{l_y}` with `l_x + l_y + ℓ ≤ 1`), summed over a **row family** of
sextic characters whose L-functions are in the same Hecke family. The low bound is Cauchy–Schwarz × a Gram bound
(large sieve, orthogonality of the rows) × a row count, all unconditional (`lowSeparatedIntegral`,
`actual_additive_gram_bound`). The high bound is the exact identity probe = principal row + other rows
(`ProbeBraid`, `PrincipalPhoton`: the principal row *is* the signal), with the other rows bounded through `β` by
contour shifts. The theta gain `z₀ = 1/6` is the pole of the sextic row series (`PhotonGainTest.gain_is_pole`), and any
n-th-power detector inside this probe is floored (`sextic_floor` 13/15, cubic 6/7, `quadratic_floor` 3/5;
`photon_free` at gain 1, but then the low clause is the signal itself, `photon_low_iff_photonSignal`).

So a replacement probe needs three things: (i) a family of rows whose L-functions lie in OpenAI's `Character` family;
(ii) a duality identity, probe = signal + rows, whose row terms are controlled by `β`; (iii) an unconditional bound
(sieve, positivity, Deligne) on the short dual sums.

### 7.2 Inventory of the bits

Each bit: where it is (thesis Lean → Bridge Lean), what is proved, what is hypothesis, the Sage behind it, and which
of (i)–(iii) it can supply. "Forward" means it produces coefficients of `L`; "inverse" means `1/L`.

1. **Photon/cusp exact split (Brandt).** Thesis: `RHClose/BrandtVPhotonSplit.lean` (`trace_mul_eq_photon_add_complement`,
   `packetEnergy_eq_photon_add_cusp`, standard axioms, rank-one identity at each finite level), `BrandtVPhoton`
   (mass-weighted photon `eichlerNormalization M *ᵥ 𝟙`), `HeckeLOperator.HeckeTower`, `InvoluteQToP` (Eichler metric,
   level involution). Bridge: `GramPhotonSplit` (abstract inner-product form, `low_exponent_of_split`),
   `PhotonPrincipalSplit` (OpenAI's sixth-power residue classes), **`BrandtTower` (2026-10-24: the matrix form itself,
   §3)**. Role: (iii), as Gram structure. Where it has already changed a number: the `b/12` removal in OpenAI's low side
   (`PhotonGeometry`, `riemannZeta_ne_zero_of_seven_eighths_lt_re_photon` at 41500/48000, conditional on
   `photon_time_split`). Caveat (`GramPhotonSplit` l.16, `photon_split_step1.md`): OpenAI's exceptional block is not
   rank-one per class; the long-dual loss is not removable by one line (`LongDualObstruction.line_removal_floor`).
   Forward.

2. **Deligne / Ramanujan.** Thesis: a hypothesis on the cusp space in every split module
   (`MovingBrandtVariance`, `RicciPhotonProjection`: `packetPhoton ⬝ᵥ w = 0 → |w ⬝ᵥ V_q w| ≤ 2√q |w|²`); proved by
   certificate only at `(p, q) = (167, 2)` (`SharpRamanujan167`, `native_decide`); three axioms inconsistent
   (`RHProof.GraphRH.deligne_bound` with `hcusp : True`; `RHviaGlobalTemperedness.deligne_ramanujan`;
   `OnoSaad.ramanujan_from_trace`). Bridge: field `CMWindow.Level.deligne` (`|λ_f(n)| ≤ d(n)√n`),
   `GraphRH.deligne_sq_le` → `level_graphRH` (Ramanujan at one prime ⇒ the level's Ihara factor zero-free on Re s > ½),
   `BrandtTower.ramanujan` (correct statement) → `pairing_bound_prime`; named input `cusp_bound_all` (all n from the
   primes). Role: (iii), forward coefficient bounds only. It is local: `BowenLanford.not_tower_of_periodic` shows no
   tower of one-prime determinants reaches ζ or `regL η₀`.

3. **Deuring's CM window.** Bridge: `CMWindow.LevelOf.cm_window` (`S(n) = c·a_η(n)` for `n < N ≈ p/|D|`), input field.
   Sage: `TWISTED_CM_RESULTS.md` (exact for cubic ring class η at p = 1013…50021; first failing prime is the first prime
   ≥ p/|D|), `OMEGA_CELL_RESULTS.md` (the ω cell: `B(n)_ωω = Σ_{d|n} χ₋₃(d)` for n < p/3; Brandt entries see only
   `η = χ∘N` unless the CM vector is twisted). Role: (ii), the identity that ties a level to `L(η, s)`. Rows (i):
   the class-group twists `P_{η'}` are ring class characters of ℚ(ω), i.e. OpenAI's `Character`s (finite order, modulus
   `(c)`), so a row family exists; their cross pairings vanish on the window by character orthogonality. Forward.

4. **Fricke / Krein involution (the level's duality).** Bridge: `CMStrip.StripLevel.fricke`
   (`θ_S(1/y) = −y² θ_D(y)`, `D(n) = ⟪P_η, B(n) W P_η⟫`, `dual_window : D n = 0` for `n < N`),
   `PhotonLevelCM.levelCoeff_fricke` (proved for the constructed photon levels), `PhotonLevel.fricke`. Sage:
   `STRIP_RESULTS.md`, `PHOTON_RESULTS.md` (A-independence of the split Mellin integral to 1e−16 at ε = −1; exactly one
   Frobenius-fixed CM point and sign pass). Role: (ii). This is the one exact finite-level duality the bits have, the
   analogue of OpenAI's Poisson/reciprocity step, and the candidate for a dual short-sum probe (§7.3). Forward.
   **Added 2026-10-24 night (§7.13 indexes it):** the dual is also the carrier of the archimedean place. Bridge:
   `PhotonLevelSignal.norm_F_sub_R_le` (the dual correction is `L(η₀, s−1)` times the conductor power `∝ q^{1−s}`),
   `PhotonRenorm` (subtracts it), `Window.inverse_window` (the coefficients of `1/L(η)` on the window), `HalfConnect`
   (`1/R_k → 1/L(η)`). Sage: thesis `70_poisson_dual_is_fricke` (the Poisson dual IS the Fricke partner, exact at 167),
   `277` (W1: the level-p scattering correction is its own conductor divergence `−(log p)/π`), `211`; Bridge
   `photon_renorm.sage`, `afe_test.sage`; today `forward_zeros` T2 (the η level's zero count has conductor 108, the trivial
   row's conductor p). Role: (ii) and the archimedean side of (iii).

5. **Ward / Grassmann (the inverse object).** Bridge: `WardGrassmann` (`R_P(s) = ∏_{p≤P}(1−p^{−s})·exp(li(P^{1−s}))`,
   entire, zero at s = 1; RH from `WardConvergence`), `Corner` (`WardConvergence ↔ WardBounded`; every finite Ward
   product zero-free on Re s > 0), `PaymentPhoton.paid_nonneg` (the July close's payment step, reference). Thesis:
   `PhotonWardCentering` (subtract the photon eigenvalue from the T₁ coefficient; `WardCenteredMatch` shows it does not
   give the covariance invariants), `OrientationPhotonClip`. Sage: `grassmann_ward/RESULTS.md` (raw ζ blows up as
   `10^{168}` at σ = .55; with the counterterm `R_P → 1/ζ` to 4 digits at P = 10⁷, σ = .55). Role: the only **inverse**
   bit. It is a full inversion: bounded iff RH. Truncating at `P = x^{l}` does not make a short probe (the product's
   bound on Re s = θ is `exp(P^{1−θ}/log P)`, polynomial in x only for `P ≲ (log x)^{1/(1−θ)}`, and then the high bound
   needs `P ≳ x`). Not a probe.

6. **The ch9 motive.** Bridge: `MotiveHecke` (Hecke's continuation **proved** on OpenAI's
   `primitiveAngularHeckeInput_proved`), `motiveClauseAt_iff` (clause 1′ ↔ `NoCommonZeroAt θ`), `MotiveSpine`
   (clause 1′ proved for θ ≥ 2/3), `EulerHalf.strict_clause_fails`. Sage: `euler_half/motive.sage`, `common.sage`
   (motive = `L(3.7.b.a, 6s)`, critical line Re s = 7/12; no common zero with ζ_K at 328 zeros). Role: fills OpenAI's
   Euler clause; does not touch the probe. The `2/3` wall is this L-function.

7. **Throat / archimedean.** Bridge: `Throat` (Fourier side `1/√cosh` positive definite), `ArchimedeanJoin`
   (`Γ(¼ + it/2)`: modulus = throat measure, phase = Riemann–Siegel θ, log-derivative = Weil weight;
   `weil_eq_phase`), `JacobiTower` (`jacobi_throat` open, classical Gauss quadrature; the one non-circular `sorry`
   per `HARD_LOOK`). Sage: `prolate_gate127/RESULTS.md`. Role: the Γ-factor of S2's continuation; not a probe.

8. **Lee–Yang / Weil positivity.** Bridge: `WeilParity` (Weil distribution on the prime side; `weil_parity_split`;
   the thesis's axiom `weil_is_lee_yang_partition` holds with `h ≡ 0`, so its content is empty; RH ⟺
   `EvenSectorPositive ∧ OddSectorPositive`, 0 providers), ported thesis `RHProof` (7 axioms on `riemann_hypothesis`;
   two inconsistent, `ThesisAxiomCheck`). Role: a different detector (the explicit formula, `L'/L`), not OpenAI's.
   HalfFill's Casimir remark: the forced contract at θ puts zeros at `Re s(1−s) ≥ ¼ − (θ−½)²`, the thesis's
   `CasimirFloor` at ½.

9. **The constructed photon levels.** Bridge: `PhotonLevelCM.photonLevel j` (`θ_S = 36 θ_b(t/√j) θ_b(t√j)`, all
   fields proved), `PhotonContinuation` (`LevelContinuation` proved), `PhotonLightUp` (`L(η₀)` zero-free on the strip
   **iff** the levels are eventually zero-free on compacts; narrowed by OpenAI to `½ < Re s ≤ 41999/48000`),
   `PhotonCollective` (`∫ C_j(1+2ix) j^{y−1} dj = |Λ_b(½+y+ix)|²`, exact; non-vanishing of moments ⟺ strip RH for
   `L(η₀)`), `PhotonRenorm` (`L_* = L(η₀)·E`, Ward factors `E_ℓ = photon_ℓ/W_ℓ` proved). Sage: `wigner/RESULTS.md`
   (identities to 1e−25; level zeros lock onto Re s = ½ to 1e−13 by j = 32), `PHOTON_RESULTS.md`,
   `LARGE_LEVELS_RESULTS.md` (wall at ½ flat, `N^{0.001}` over 40× in N; tightened bounds grow as `N^δ`). Role:
   Hurwitz-type routes; every input RH-equivalent (`HARD_LOOK`). The level signal through S1 **already exists**:
   `CMLevels.riemannHypothesis_of_levels`, `HalfConnect` (2026-10-20), input `WindowBound`, which at accessible levels
   is RH up to height `≈ √log p` (`WINDOW_BOUND_RESULTS.md`: "no numerical content at accessible levels").

10. **The detector sequence cubic → hexagonal → golden → quasicrystal.** Bridge: `PhotonGainTest` (gain `1/n`,
    exact floors, `photon_free`), `GoldenPhase`, `GoldenEndpoint`, `FifthFrequency`, `EndpointTheta`, `Ceiling`
    (583/832 with OpenAI's constants), `TeethFit`/`TeethContour` (31/36 low-side wall after the z_a correction; **retracted 2026-10-21, see §8: the true low-side wall is 13/15**,
    ch16 §4u), `HalfRepair.floor_cubic` (6/7). Sage: `photon_gain/lp.py`, `theta_star_sage` (θ* = 0.87496),
    `gain_lp.sage`, `ceil_lp.sage`, `fricke2.sage` (golden levels 23, 67, 107, 167, 191, 199; Fricke-odd golden planes
    at 107, 167, 191; no 6π pattern in the Hecke angles). Role: proves the sequence cannot lower θ *inside OpenAI's
    probe*; any symbol-based detector has gain `1/n`.

11. **The icosian ring (E₈, H₄, ℚ(√5)).** Read 2026-10-24 (`research/notes/2026-10-24_icosian_strand.md`; 136 thesis files,
    none in the Bridge, one 72-line Lean file of `decide` facts). The object: the maximal order `𝕀` of `(−1,−1)_{ℚ(√5)}`,
    class number one, whose 120 units are the 600-cell / `H₄` roots, and which **is** the E₈ lattice under the FKN twisted
    form `(a,b)_τ` (receipt 84 derives the E₈ Cartan matrix; `icosian_cm_chemical_bridge.sage`: Gram even unimodular,
    multiplicatively closed; the untwisted form gives det 625 and is not E₈). **Proved / exact:** `B_{167,∞} ⊗ ℚ(√5) ≅
    (−1,−1)_{ℚ(√5)}` (receipt 136, 81/81; 167 inert, the local invariant doubles to 0); the golden pair's `T₂` factor is an
    icosian norm, `Nrd(1 − uα) = 1 − au + 2u²` for the norm-2 icosian `α = (a + i − φj − 2k)/2`, `a = φ − 1`, with
    `600 = 5·120` norm-2 elements against `N(2) + 1 = 5` at the inert prime 2; `x² + x − 1 | charpoly B₂(167)`; the
    CM field `ℚ(α)` has discriminant `5²·41` and its two charge planes reduce to the supersingular cells 132 and 151 at 167.
    **External theorem (Moody–Weiss, via the CCT copy, which is not Tom's text):** `#{x ∈ 𝕀 : nr x = a} = 120 Σ_{𝔟 | a} N𝔟`.
    **Not built:** any Brandt or Hecke matrix for the level-(167) order in `(−1,−1)_{ℚ(√5)}` (the Eichler-order
    identification is open, index ideal (167) exact); any Hilbert-modular transfer; `PSL₂(O_{167,∞})` on `H⁵` ("the object
    nobody has built", Turok write-up). Receipt 235 (Galois action on the E₈ orbit) has no saved output; script 125's
    twisted-form scan was never recorded. **Role against §7.1:** a forward object, like bits 1–4, now over `ℚ(√5)`. Its
    rows would be characters of CM extensions of `ℚ(√5)`, outside OpenAI's `ℚ(ω)` family, so it cannot enter their contract
    as rows (i); it could only enter a re-instantiation of the architecture over `ℚ(√5)`, which bit 10 already prices (a
    quintic theta detector is worse, and `ℚ(√5)` supports only `n = 2`). **The exact fact worth keeping:** by Moody–Weiss
    the theta series of `𝕀` is pure photon (class number one, so the level-1 Brandt module over `ℚ(√5)` is its Eisenstein
    line alone): `Θ_𝕀` has Mellin transform `120·ζ_{ℚ(√5)}(s)ζ_{ℚ(√5)}(s−1)`-type with `ζ_{ℚ(√5)} = ζ·L(χ₅)`. That is the
    rank-8 twin of the hexagonal lattice's `ζ·L(χ₋₃) = L(η₀)` (OpenAI's photon target): the icosian ring is the E₈ photon,
    carrying ζ through the golden field as `ℤ[ω]` carries it through the hexagonal one. A hint, not a probe: it is the
    photon line, where bit 5's full inversion lives. The cusp content appears only at level (167), which is the unbuilt
    object. Sage first step if pursued: Brandt matrices of the level-(167) Eichler order in `(−1,−1)_{ℚ(√5)}` (Sage's
    `QuaternionAlgebra` over number fields, or Magma), check that its photon line is `ζ_{ℚ(√5)}` with the level's Ward
    factor and whether its cusp eigenvalues at (2) are the predicted `−a − 3` (receipt 136).

12. **The Grassmann / charpoly determinant** (read 2026-10-24 late, `research/notes/2026-10-24_grassmann_determinant_cluster.md`;
    partial coverage, list of unread passages in the note). Exact and proved, all per prime or formal: the Witten-index
    identity `det(I − uB)·Σ h_k u^k = 1` (Ch13 l.3713; "the finite-spectrum form of ζ·Σμ = 1", with three recorded
    obstructions to an exact Möbius map and the verdict "a symmetric-function identity, not a realisation of μ"); the
    Berezin integral `e^{Γ₀(z)} = z^{122}e^{−z}det(zI − B)` (Ch10 §10.1.1b); the quadratic pencil and the change of variable
    (Ch11 §11.5.1, receipts 163–164; Bridge `BowenLanford.pencil_det`, `level_det_split`); the Bowen–Lanford directed Euler
    product `1/det(I − uB) = ∏_γ (1 − u^{|γ|})^{−1}` (receipt 170; Bridge `trace_pow_eq_sum_orbits`); **the per-prime
    factorisation `det(I − uB_q + qu²I) = (1−u)(1−qu)·∏_f(1 − a_f(q)u + qu²)` at every q ≠ p** (Ch13 l.89, Jacquet–Langlands,
    checked at six primes): photon factor = the local factor of ζ(s)ζ(s−1), cusp factor = the local factors of the L(f);
    `localSeries_mul_pencil` and `heckeL_photon_zeta` (thesis Lean, no axioms). The Ward counterterm `R_P` and `Corner`'s
    equivalence (`WardBounded ⟺ RH`) are Bridge-side; the thesis never writes `R_P`. **Role against §7.1:** the inverse
    object exists at finite level and per prime (fermionic = Möbius-signed exterior powers; coefficients = Newton identities
    in the Hecke traces, Eichler–Selberg, Deligne-bounded), and ζ(s)ζ(s−1) sits on its photon line locally. What would carry
    across primes is the Hasse–Weil product over all ℓ, "which converges only where its Euler product does"
    (`BowenLanford` header); its cited "thesis receipt 193" is an unsaved, unchecked ch14 script whose follow-up records
    that the product diverged at s = ½ (second pass, addendum 4). The ledger's H-283 (Gross trace formula + Serre
    equidistribution): "the level tower is zero-free by construction". L(η) does not appear as a factor of any Brandt determinant; the weights `w_f = |⟨P_η, f⟩|²`
    appear nowhere in this strand. **What it needs, in the thesis's words (Ch13 l.89):** (i) the product over all finite
    places, (ii) the ramified place, (iii) `Γ_ℂ(s)`, (iv) the continuation and functional equation "which is where the
    global zeros live". Items (iii)–(iv) are the archimedean piece (bit 7): Tom, 2026-10-24 late, "and the archimedean to
    supply that".

13. **The quasicrystal pentagonal** (Tom, 2026-10-24 late: "you're missing the quasicrystal pentagonal"; the fourth stage of
    cubic → hexagonal → golden → quasicrystal). **Correction (Tom): this was done in the Bridge on 2026-10-20, against OpenAI's
    probe** (gap note §4h–4j; `Bridge/FifthFrequency`, `Chirality`, `GoldenEndpoint`, `Boundary0874`, `GoldenPhase`; scripts
    `coxeter_sheets.py`, `wick_zeta5.sage`, `golden_cert.sage`, `golden_*_exact.sage`, `single_copy.py`). Results, all
    recorded there: (i) **frustration** — OpenAI's α = 5/6 is forced by sextic characters being blind to sixth powers; a
    pentagonal step would give α = 4/5 < 0.808 (what 0.874 needs), but `FifthFrequency.gauss_fifth_frequency` (standard
    axioms) proves the fifth-power shift leaves the residual sextic phase χ_a(p), so no family is blind to both,
    gcd(5, 6) = 1; "a mixed construction, keeping the hexagonal cubic theta for the signal while drawing the amplification
    from a 5-fold structure … no such construction exists"; (ii) **the projection** — E₈ is both the rank-4 ℤ[ω] lattice
    and the icosian ring, Coxeter order 30 = lcm(5, 6), Elser–Sloane parallel {1, 11, 19, 29} / perpendicular {7, 13, 17, 23}
    exponents swapped by √5 → −√5, which is the thesis's Wick as an exact quarter-turn on ℚ(ζ₅) with square CPT
    (`wick_zeta5.sage`: the orbit-a pair {1/φ, −φ} are the ζ₅ periods; σ₂ is Frobenius at 2): "E₈ is therefore the right
    container"; the test of whether the Coxeter phase or the Elser–Sloane side predicts the sextic sheet is **negative**
    (271 split primes, z = −1.15; fixing the sheet needs (p/a)₆ as input); (iii) **the golden certificate** — with
    α = φ/2 = cos(π/5), c_M = 1/φ as inputs OpenAI's endpoint holds at 8741/10000 (`GoldenEndpoint.golden_certificate`,
    standard axioms) and OpenAI's inputs fail there; the inputs are hypotheses about two moment estimates (Lemma marked
    charged φ times, amplification slope cos(π/5)), not proved; exact over ℚ(√5) the golden boundary is 0.873993 (a degree-8
    algebraic number, not a φ-expression); (iv) **the double copy** — a perfect single copy moves the boundary by 0.001.
    Verdict then: "the Wick rotation is the engine of OpenAI's row count, not a missing part; what is missing is two
    quantitative estimates, α ≤ 0.808 and c_M ≥ 0.634, and none of the thesis's Wick identities moves either number."
    **What was not done then and runs now:** the pentagonal objects as *rows in the Weil form* (not as amplification), and
    the thesis's own quasicrystal (cut-and-project) material read in full. Where that material is in the thesis: Where it is in
    the thesis (hit counts): `04_substrate/chapter.md` (31; the E₈ → H₄ fold `M_φ = φP∥ + φ̄P⊥`, receipts 65, 214, 215,
    `E8_H4_INVOLUTION_MIRROR_2026-09-19.md`), `14_number_theory/README.md` (27), `Refs/notes/Coxeter Pairs, Ammann Patterns
    and Penrose-like Tilings.md`, `Refs/notes/Conformal Quasicrystals and Holography.md`, `RHClose/verification/
    September06Chapter4…md` (44), the Turok correspondence (Boyle–Mygdalas 2026 "spacetime quasicrystals", external, and
    Tom's letters), `agents.md` (10); the CCT copy (421, external). Reader launched 2026-10-24 late (own content first).
    Working hypothesis to be checked against the reading, not asserted: the quasicrystal is the cut-and-project structure
    of the level itself — the rank-4 Brandt Hom lattice as the periodic superspace, the CM order as the physical slice, the
    Deuring window `N = p/|D|` as the acceptance window (inside it the η row is `6a_η(n)` exactly, outside it "homs outside
    the CM lattice"), the Fricke dual as the perpendicular-space side — and, globally, Dyson's reading of RH: the zeros form a
    quasicrystal (pure-point measure whose Fourier transform is the pure-point prime comb), i.e. the Weil form's two sides
    are a dual pair of pure-point measures. Test launched with the reading: the joint Weil window form with each pentagonal
    row added (golden pair `f₆` at 167, the icosian photon line `ζ_{ℚ(√5)} = ζ·L(χ₅)`, the golden-census CM points of receipt
    141), near-band deficit against the pole at N = 46, 185, 463 (`research/sage_2026-10-24/pentagonal_rows/`).
    **Read (2026-10-24 late; `research/notes/2026-10-24_quasicrystal_strand.md`).** The thesis has two different quasicrystals
    and never joins them: (A) the geometric Elser–Sloane fold `E₈ → H₄ ⊕ φH₄` with the icosian unit `M_φ = φP∥ + φ̄P⊥`
    (receipt 65, exact in ℚ(√5); charpoly `(x² − x − 1)⁴`; the involution mirror `Q = ρ₁ρ₂` of order five, receipts 214–215,
    with "no induced action on the Brandt directed orbits … or Heegner points"; the window and neighbour rule "not yet
    specified", `W_Vor = R_⊥(Vor(E₈))` audited 2026-10-02 as a candidate only), and (B) the arithmetic "comma / prime
    quasicrystal" of `14_number_theory` (S-unit log lags in `(0, U]`; `|S| = 2` polylog bound proven; "RH ⟺ C(S) = exp(o(k))"
    open; BRS route ruled out; Franel–Landau door "pending exact bookkeeping"). The working hypothesis above (Deuring
    window = acceptance window, Fricke dual = perpendicular side, Dyson's zeros-as-quasicrystal) is **not in the thesis**: no
    passage links any quasicrystal to the Deuring window or the Fricke dual, and Tom's text never states Dyson's conjecture
    or a Meyer-set reading. The thesis's own test of pentagonal frustration against the comb was negative (proof.md H-261:
    "the knife does not feel the rank"); the triangular→pentagonal switch at 167 was retracted (Ch5 §5.4.4b); `G_∥ ≻ 0` under
    the golden cut does "not alone identify `G_∥` with the Weil kernel" (§14.10.3). Lean formalises none of it (integer
    `decide` facts, docstrings). Retractions since Sept 6 are listed in the note. What the strand supplies to the slice is
    Tom's cascade in his words (triangles(3) → hexagons(6) → golden spiral(5, φ); "the golden pair … carries the matter and the
    root number −1") and the exact fold; what it needs is the window/neighbour rule, a Brandt map, and `C(S)`.
    **Pentagonal rows in the joint Weil form (run finished 2026-10-24 night; `research/sage_2026-10-24/pentagonal_rows/RESULTS.md`).**
    Inputs checked (Dokchitser residuals ≤ 3e−17 with ε = −1 for the golden pair f₆ of level 167, both embeddings, each with a
    central zero, L′(1) = 0.8196, 1.1167 matching receipt 141; ζ_{ℚ(√5)} residual 5e−20; the golden-census D = −15, −43, −120,
    −163 have 2-torsion class groups, so their rows are genus products of Dirichlet L-functions, 4 with poles; explicit formula
    checked to 1.8e−15 on all 13 objects; Brandt window identity S_χ(n) = 2h·a_χ(n) exact up to p/|D| at p = 5039, 20021,
    50021). **None of the three pays the η rows' near-band deficit through a pole**: the η deficit −0.0205 / −0.387 / −0.359
    (N = 46, 185, 463) stays −0.0204 / −0.351 / −0.340 with any number of poles, on either span. (a) the golden pair and (c) the
    census rows do make the joint near block positive on the 6-function thesis span at every N (+3.39, +2.85; +8.96, +11.31),
    but with their own pole-free near blocks, and much of (a)'s contribution is its shifted Γ-kernel (positive everywhere,
    k(0) = +0.288), not Brandt arithmetic; on the 16-cosine span a residual deficit (−4e−5, −3e−5, all three −1.8e−5 at N = 463)
    sits on directions orthogonal to M₀ that no pole multiple can reach. (b) the icosian photon line pays nothing and worsens
    the deficit (−0.450 → −0.496), its comb outweighing its pole. In the thesis's hpay split (A) the cosine span is unpayable
    in every configuration (5–6 negative directions). Windows are short (L ≤ 6.14) and zeros below height 40 decide every
    number. Verdict for the slice: the pentagonal objects enter the Weil form as more rows, not as a payer of the cubic rows.

### 7.3 The finding, and the probe that would fit

* The bits that are proved are **forward** objects with Deligne control (1–4, 9), one **inverse** object that is a
  full inversion (5), one Euler-clause filler (6), and two detectors of a different shape (7, 8). OpenAI's slot wants
  a short dual inverse-type object with a sieve low bound. None of the bits is that today. The level signal as probe
  (bit 9 through S1) is built and its input is RH-strength. So, as of 2026-10-24, the bits fill (ii) (window, Fricke)
  and supply level data; they do not fill the low bound, and no boundary below 41999/48000 follows from them. The
  41500/48000 theorem (bit 1 inside OpenAI's probe) is the only place a bit has moved a number, and it is conditional
  on `photon_time_split`, whose (B) clause may be unprovable as stated (`LowPhotonRowSpan.photon_split_trivial`; open:
  `dim L_σ`).
* **The probe that would have OpenAI's shape and Tom's content** (not built; design in Sage first):
  rows = the class-group twists `P_{η'}`, `η' ∈ Pic(O_c)^∨`, at a Brandt level `p` (bit 3; their L-functions are in
  OpenAI's family, so their zeros are `≤ β`); duality = the level's Fricke identity, i.e. the split Mellin integral
  (AFE) `Λ(s; A) = Σ_n S(n)(√p/2πn)^s Γ(s, 2πnA/√p) − ε Σ_n D(n)(√p/2πn)^{2−s} Γ(2−s, 2πn/(A√p))` (bit 4; exact,
  A-independent), whose two sums have length `≈ √p`, short against the window `N ≈ p/|D|`; the probe `J` = the
  dual-side short sum of the Möbius-inverted level data, with the principal row `η' = η` carrying the signal; the low
  bound = positivity + Deligne on the Brandt cusp space over the row family (bits 1, 2: `BrandtTower.pairing_bound`
  over `η'`, with the photon term dropping for nonprincipal rows by `Σ_x η'(x) = 0`). **What is not known:** whether
  the dual short sums of the *inverted* level data admit any unconditional bound; the forward/inverse mismatch is the
  obstacle (`OMEGA_CELL_RESULTS.md`: "it gives L, not 1/L"; the operator Möbius inverse has weight-2 Euler factors,
  not `1/L(η)`'s). The Sage test to run first: at p = 5003, 20021 with D = −108, compute the AFE dual sums of the
  level's Dirichlet inverse over the row family and measure their growth against `x^{½}` and against the window.
* **The classical glue that is missing** (non-circular, no boundary moved): a `BrandtTower` term (the supersingular
  module: FLT's `SSLevelDatum`, Lean 4.33, unfinished in the thesis); `JacobiTower.jacobi_throat`.
  `BrandtTower.cusp_bound_all` was proved 2026-10-24 (§3).

* **Built 2026-10-24, `Bridge/BrandtProbe.lean`** (compiles; standard axioms except the named inputs): `RowFamily B η`
  (rows = class-group twists of the CM vector, with `window`, `orth`, `photon_free` as fields, each exact in Sage);
  `rows_pairing_bound`, `row_pairing_bound_nonprincipal` (pure cusp for nonprincipal rows), `rows_short_sum_trivial`
  (the Deligne pointwise bound a sieve must beat), all three on standard axioms now that `cusp_bound_all` is proved;
  named inputs `RowSieve` (Deshouillers–Iwaniec in row form),
  `DualRow` (the Fricke dual per row), `brandt_low_bound`, `brandt_high_bound` (the two contract clauses, exponents as
  parameters). Running: the Sage test of §7.5 step 1 (`research/sage_2026-10-24/brandt_rows/`).

### 7.4 The Sage behind the bits (2026-10-20 to 23)

All in `research/side_sessions/` (snapshot 2026-10-24) and `research/scratchpads/`:
`local_5eddc4d7…/prolate_gate127/` (levels: `afe_test.sage`, `tighten.sage`, `window_bound.sage`, `photon_renorm*.sage`,
`photon_xi_*.sage`, `twisted_cm.sage`, `omega_cell*.sage`; results `STRIP_`, `TIGHTEN_`, `LARGE_LEVELS_`, `WINDOW_BOUND_`,
`PHOTON_`, `TWISTED_CM_`, `OMEGA_CELL_RESULTS.md`, `RESULTS.md` for the throat gate), `grassmann_ward/` (`grassnorm*.py`),
`wigner/` (`check*.py`, `sweep.py`), `photon_gain/lp.py`, `theta_star_sage/`, `photon_split_step1.md`,
`HARD_LOOK_2026-10-20.md`; `local_98df055e…/euler_half/` (`motive.sage`, `common.sage`, `kernel_time*.py`,
`kernel_psd.py`, `kernel_inertia.py`); scratchpads `73ff28ee…` (trace scripts, `fricke*.sage`, `golden.sage`,
`full_lp.sage`), `dd43365a…` (`gain_lp.sage`, `ceil_lp.sage`, `half_loop.py`), `e2f0d14e…` (ch16 LPs).
Every convergence statement there is finite-window numerics at heights where RH is already verified; the Lean
equivalences (`PhotonLightUp`, `PhotonCollective`, `CMStrip.strip_tendsto`) say exactly what they measure.

### 7.5 Synthesis: how this should close, in broad strokes (2026-10-24)

Labels: **proved** (Lean, standard axioms), **measured** (Sage, finite windows), **potential** (a known theorem or a
plausible estimate not yet in the tree), **hint** (a structural coincidence worth testing), **obstacle** (shown in Lean
or Sage). The picture is OpenAI's three-part shape with the thesis's parts in the three slots.

**The shape.** `β ≤ θ` follows from a probe `J` with a β-free low bound and a β-controlled high bound to the signal
`1/L` (S1), and `ζ ≠ 0` follows from the signal being small (S2). OpenAI's machine is one instance. The thesis's
instance should be: level `p` → a finite self-adjoint Brandt system (bits 1, 2) → a CM row family whose pairings are
`L(η', s)` on the window (bit 3) → the level's own Fricke duality turns the window into two short sums (bit 4) → the
inverse (`1/L`) side is the Ward-renormalized Grassmann product on the photon line (bit 5), with the photon pole
cancelled by Ward centering → the Euler clause is the motive (bit 6) → the Γ-factor is the throat (bit 7). The
boundary `θ` the system reaches is then set by two exponents: how far the Fricke dual sums are short against the window
(`√p` against `p/|D|`, a factor `|D|^{-1}p^{-1/2}`), and what positivity + Deligne give on the cusp space over the
row family. Nothing says that exponent is ½; it is what the bits give, and it is the number to compute.

**What fits together already (proved or exact).**
* Photon = principal row = Eisenstein. OpenAI's principal row is the photon target's L-function at `6z`
  (`PrincipalPhoton.principalRowIntegral_eq_photon`); the Brandt photon line carries `ζ(s)ζ(s−1)` with the level's Ward
  factor (`HeckeLOperator.heckeL_photon_zeta`); the level's Ward factors at 2 and 3 are exactly the photon polynomial
  over the Hecke polynomial (`PhotonRenorm.E_eq_photon_div_ward`, `ward_one : ward a p 1 = 0`). Same object in all three
  places: the pole at `s = 1`, which the Ward counterterm `exp(li(P^{1−s}))` turns into a zero (`WardGrassmann`) and
  which `PhotonWardCentering` subtracts as the T₁ coefficient. **Hint:** Ward centering on the Brandt tower and the
  Grassmann counterterm are the same subtraction; the identity is not written down. It would be the first identity
  joining bits 1 and 5.
* The exact split is one identity in three coats: `trace_mul_eq_photon_add_complement` (thesis),
  `GramPhotonSplit.inner_eq_photon_add_cusp` (Bridge, OpenAI's Gram), `BrandtTower.ip_mulVec_split` (Bridge, matrix).
* The level's duality is exact and short: Fricke at `ε = −1`, A-independence to 1e−16, dual coefficients zero on the
  window; the AFE sums have length `≈ √p` inside a window `≈ p/|D|` (measured, `STRIP_RESULTS.md`; Lean
  `StripLevel`). This is the thesis's analogue of OpenAI's Poisson step and it is already finite-level exact.
* Clause 1 of any probe at every `θ ≥ 2/3` is free (`MotiveSpine`); below, it is `NoCommonZeroAt θ` between `L(η)` and
  the motive `L(ψ_η θ_{−6}, 6s−3)` (`MotiveHecke`), measured safe for η₀ at 328 zeros.
* The archimedean place is one Γ-factor: throat modulus, Riemann–Siegel phase, Weil weight (`ArchimedeanJoin`).

**Potentials (known mathematics not yet in the tree, each a candidate for the low bound).**
* **Gross–Waldspurger positivity.** The level weights `w_f = |⟪P_η, f⟫|²/‖f‖²` are nonnegative and are central values
  `L(f ⊗ η, 1)` up to explicit factors; only one root number appears. **Measured exactly on 2026-10-18** (thesis
  `review_checks_2026-10-18/defect_picture/cm_touch.sage`, Ch7 Link 14b): for all 149 fundamental `|D| ≤ 2000` inert
  at 167 and 197, Gross's vector `e_D` has zero component on every root-number `−1` orbit (the golden pair at 167, the
  electron line and the quintic at 197), and the cross-level touch map is nonzero only on Eisenstein and root-number
  `+1` blocks. This makes `𝒮_p(s) = Σ_f w_f L(f, s)` a positive
  combination with a common Γ-factor and sign. Potential: positivity arguments on such combinations (Weil-type, or the
  thesis's Lee–Yang sectors, bit 8) that the Bridge has not tried on the level's own `𝒮_p`.
* **The spectral large sieve over the Brandt eigenbasis** (Deshouillers–Iwaniec; Iwaniec's "Topics", for holomorphic
  weight-2 forms of level `p`): `Σ_f |Σ_{n≤N} a_n λ_f(n)|² ≪ (p + N)^{1+ε} Σ|a_n|²` with harmonic weights. On the Brandt
  module this is literally `‖Σ_n a_n B(n) v‖²` over the cusp space. It is the exact analogue of OpenAI's large sieve, it
  is a theorem, and it bounds *forward* short sums over the row family. Potential: the low bound of a Fricke-dual probe
  is a forward short sum (the AFE's dual side is `Σ D(n)…` with `D` forward coefficients), so this sieve may be the
  missing (iii). Not yet matched variable by variable.
* **Convexity/subconvexity in the level** for `L(f, s)` on the centre line (`p^{1/4+ε}`, DFI `p^{1/4−δ}`): bounds the
  cusp part of a *single* pairing's Mellin transform at `x ≈ N`, giving `x · p^{1/4+ε}` against the trivial `x^{3/2}`.
  This is the one estimate that already beats the trivial bound on a forward level object by a power.
* **Complex time.** Shifting the Gaussian centre to `5/6 + iT` is the signal of `L(η, s + iT)` and un-hides the zeros at
  height `T` (`TIGHTEN_RESULTS.md`: exponent climbs 0.26 → 0.48 toward ½ as windows widen; `LowPhotonTimeKernel`: the
  time integral is a congruence, same kernel on every line). Potential: a probe whose low bound is taken *after* the
  time integral sees only the exceptional kernel's top few directions (`kernel_time_decay.py`: outside the top 5
  directions `≤ 1.6%`). This is the mechanism inside `photon_time_split`'s (A2).
* **The collective over dilations.** `∫ C_j(1+2ix) j^{y−1} dj = |Λ_b(½+y+ix)|²` is exact (`PhotonCollective`). A
  zero off the line is a vanishing moment of a *sign-changing* integrand (`check2.py`: `C_j` changes sign in `j`).
  Potential: a positivity statement on the connected levels over `j` would be the thesis's "levels collectively" RH;
  no mechanism forces the sign yet.

**Hints (coincidences to test before believing).**
* OpenAI's sextic gain `1/6` is the pole of `L(η₀, 6z)`; the motive is `L(3.7.b.a, 6s)` with critical line `7/12`;
  `6` is the unit group of ℤ[ω] and the mass `Σ_f w_f = 6`. The same `6` sits in OpenAI's detector, in the Euler
  clause's wall, and in the Brandt mass. Whether one object explains all three is untested.
* The level's weight-2 critical line is `Re s = 1`, the target's is `½`; between the un-hidden zeros the level signal's
  exponent climbs toward 1 (`PHOTON_RESULTS.md`). The renormalization `R = F + X^{2−2s}Γ(2−s)/Γ(s) L_*(2−s)` removes
  exactly that dual. A probe built on `R` rather than `F` has its "high bound" error already identified as the dual
  term, with explicit `X^{2−2σ}` growth: a place where `β` could enter a high bound honestly.
* The golden levels (23, 67, 107, 167, 191, 199; Fricke-odd golden planes at 107, 167, 191) carry `det = e^{iπ}` at
  `q = 2` and `q = P` exactly, and Sato–Tate noise in between (`fricke2.sage`, `GoldenPhase`). If the quasicrystal
  sequence has a place in the probe it is in the choice of levels, not in the detector (bit 10 forbids the latter).
* HalfFill's Casimir reading: the forced contract at `θ` is `Re s(1−s) ≥ ¼ − (θ−½)²`; at ½ it is the thesis's
  `CasimirFloor`. OpenAI's `β ≤ θ` is a Casimir statement about the whole Hecke family. Any probe gives a Casimir
  level; the thesis's Casimir machinery (`Oscillator`, `A†A = −∂²_w + ¼`) was built for ½ only.

**Obstacles (shown).**
* Forward vs inverse (`OMEGA_CELL_RESULTS.md`, §7.3): the Brandt operator inverse has weight-2 Euler factors, not
  `1/L(η)`'s. A probe must either stay forward (then the Fricke dual side is the only place smallness can be certified)
  or invert only on the photon line (bit 5), where it is a full inversion.
* A full inversion is RH-equivalent (`Corner`), and truncating the Euler product does not make it short (§7.2 bit 5).
* Window bounds at accessible levels measure known low zeros (`WINDOW_BOUND_RESULTS.md`, `HARD_LOOK`): a flat wall at ½
  over `N = 46…1851` is not evidence about high zeros. Any closing argument must be level-uniform by structure, not by
  measurement.
* Inside OpenAI's probe the detector swap is capped (`PhotonGainTest`), the ½ chain's leaves are refuted
  (`MarginWalls`, `HalfEulerWalls`), and the low-side wall is 13/15 (`GeneralRowNorm.long_dual_breaks_row_norm`; the 31/36 of ch16 §4u was retracted on 2026-10-21, §8).
* Deligne is local; nothing in the tree transports a per-prime bound to a global zero statement (`BowenLanford`,
  `HARD_LOOK`). The transport has to be the probe identity itself.

**What to do first, in order.**
1. Sage, one afternoon: at `p = 5003, 20021`, `D = −108`, build the row family `P_{η'}` (all characters of `Pic(O_6)`),
   the AFE dual sums per row, and measure (a) the growth of the dual sums against `x^{½}` on the window, (b) the
   spectral-large-sieve ratio `Σ_f w_f |Σ a_n λ_f(n)|² / ((p+N) Σ|a_n|²)` for the actual `a_n`. If (a) is flat and (b)
   bounded, the probe in §7.3 has a low bound to aim at and a boundary `θ(p, D)` to compute.
2. Lean: `BrandtTower.cusp_bound_all`; then `BrandtTower` with a row family and `pairing_bound` summed over rows (the
   spectral form of the sieve), stated against `ForceHalf.PrimitiveContractAt` with the Fricke dual as `J`. Failing
   clauses become named inputs with the measured numbers in their docstrings.
3. The Ward identity joining bits 1 and 5 (photon eigenvalue subtraction = Grassmann counterterm), as an exact identity
   of Dirichlet series on the photon line.
4. Do not touch the ½ chain, `WindowBound`, or any tower-existence sorry; they are RH restated.

**Step 1 measured (2026-10-24 evening, `research/sage_2026-10-24/brandt_rows/RESULTS.md`, p = 5003, 20021, 50021,
D = −108).** Exact: the row family at these levels is exactly the three characters of `Pic(O_6) ≅ ℤ/3`; `G_η(n) = 6a_η(n)`
for every `n ≤ N` (not only primes), cross pairings zero on the window, every identity failing first at `⌈p/108⌉`; the
trivial row is `ζ_{ℚ(ω)}(s)(1 + 2·4^{−s})(1 − 3^{−s} + 3·9^{−s})` on the window (the class-sum theta of disc −108, not
`L(η₀)`; both factors have zeros on Re s = ½); photon weight `216/(p−1)` on the trivial row and exactly 0 on `η, η̄`;
the Deligne ratio never above 0.4995 (trivial row, n = 4) over n ≤ 214,419; Fricke sign `ε = −1`, A-independence to 1e−14.
**Forward dual side:** the `η` rows' Fricke dual short sums are `0.0065, 0.0027, 0.0015` of the window-vanishing Deligne
bound at the three levels (≈ `p^{−0.64}`), and *decrease* across the window, because the dual coefficients vanish there
exactly, not by cancellation. **Inverse side: there is no object.** The Dirichlet inverse of a row's coefficients has no
functional equation, so it has no dual short sum; the smoothed inverse sum of the `η` row *is* OpenAI's signal for
`1/L(η)` (agreeing to 3e−5 at p = 50021), i.e. the quantity to be bounded, not a probe. **Sieve:** with the three rows'
own weights the constant in the `(p+K)` normalization is ≤ 0.078 but, `n^{−1/2}`-normalized, grows like `0.73·K^{0.54}`
(the trivial row drives it); three rows is not a family average. **Reading:** the probe of §7.3 as designed has a
forward low side that is small for a structural reason (window vanishing) and no inverse object at all; so it does not
supply the low clause, and the measurement confirms the forward/inverse obstacle of §7.3 at the level of numbers. What
is missing is the step that produced OpenAI's `1/L`: in their probe the Mellin transform of the row sums is a *ratio*
`ζ_F(6z)·L(w,χ_u)/L(x,ηχ̄_u)` (gap note §4a), the denominator coming from a Möbius-type weighting over the dual variable
(the free rows `u`). The Brandt analogue would be a Möbius-weighted combination over a *second* family of rows (a dual
variable), not the character twists alone. In the thesis's bits that weighting is the Grassmann/Ward one (bit 5): the
"Ward identity joining bits 1 and 5" of §7.5 is now the concrete next design question, not a hint.

**Correction (Tom, 2026-10-24 night: "where they vanish is the zeros").** The reading above treated the window vanishing
of the dual coefficients as a triviality. It is the mechanism. For the η rows `D(n) = 0` for `n < N`, so by Fricke
`θ_S(t) = −t^{−2} θ_D(1/t)` is exponentially small for `t ≤ 1`, and the level's completed function
`Λ_p(s) = ∫_1^∞ θ_S t^{s−1} dt − ∫_1^∞ θ_D t^{1−s} dt` equals the **forward** smoothed sum
`Σ_n 6a_η(n) (√p/2πn)^s Γ(s, 2πn/√p)` up to `O(e^{−c√p})` (measured: `|F − L| = 6.8e−5, 1.3e−8, 1.8e−12` at
`s = 0.55`, p = 5003, 20021, 50021, `STRIP_RESULTS.md`; proved as `CMStrip.strip_tendsto`). Hence, inside the level's
front, **the zeros of `L(η, s)` are the zeros of a forward short sum** of length `≈ √p` with smooth weights, and no
inverse object is needed anywhere. The slot of §7.1 was OpenAI's way of making an inverse appear; the level does not need
it. What is needed instead is a zero-free region `Re s > θ` for the forward object `𝒮_p(s) = Σ_f w_f L(f, s)`, uniform
in `p` within the front: a positive combination (Gross–Waldspurger, `w_f ≥ 0`, one root number) of entire weight-2
L-functions with a common Γ-factor, whose theta `θ_S^c` decays at both ends of `(0, ∞)`. That is the thesis's `hzf`
(`CMStrip.LFunction_ne_zero_of_strip_levels`), and it is a statement positivity can address: Pólya's criterion / the
Laguerre–Pólya class for the Mellin transform of `θ_S^c`, the Lee–Yang sectors of bit 8 applied to the level's own
partition function, the Krein structure of the Fricke pair `(S, D)`. **O5 is reframed:** not a Möbius-weighted dual
variable, but the positivity structure of `θ_S^c` for the η rows. Sage test launched 2026-10-24 night
(`research/sage_2026-10-24/forward_zeros/`): the zeros of `Λ_p` within the front for the η rows at the three levels;
whether `θ_S^c(t)` is of one sign and log-concave on `(0, ∞)`; whether `Λ_p(1 + it)` is the Fourier transform of a
positive function (Pólya); the Lee–Yang partition `Z(z) = g(z²) + z h(z²)` of the level's cusp coefficients.

**Step 2 measured (2026-10-24 night, `research/sage_2026-10-24/forward_zeros/RESULTS.md`, p = 5003, 20021, 50021).**
Exact/structural: `η̄` is the same row as `η`; the Fricke relation is `θ_S(1/y) = +y²θ_D(y)` with `D` as stored (same as
rows_afe's ε = −1); the η row is **not self-dual**: `Λ_S(s) = Λ_D(2 − s)` with `D ≠ S` (window vanishing), so `Λ(1+it)`
is not real; the trivial row is self-dual. **Positivity:** `θ_S^c > 0` on all of `(0, ∞)` for every row and level; log
θ concave in `u = log t` for every row (second derivative ≤ −0.911 for η, level-independent). **Zeros in
`0 < Re s < 2`, `0 < Im s ≤ 40`:** trivial row 65/74/80 zeros, **every one exactly on `Re s = 1`**, counts equal to the
conductor-p zero-count formula (66.3, 75.1, 81.0); Pólya holds for it (φ even, positive, log-concave; Turán to k = 300,
Laguerre on (0, 40]). η row 39/40/41 zeros, none on or near `Re s = 1`, counts equal to `L(η)`'s (41 to height 40);
inside the front (height 3.1, 9.7 at 20021, 50021) the zeros are at `½ + iγ_η` to 2.2e−7, 4.8e−8; outside the front
`Re ρ ∈ [0.39, 0.72] → [0.40, 0.58]`, moving to `½ + iγ_η` as p grows (offset at γ₁: 9e−4, 2e−7, 3.5e−11). **Hermite–Biehler:**
for η, `‖Λ_D(s)‖ < ‖Λ_S(s)‖` on `Re s > 1` (ratio maxima 0.956, 0.942, 0.934), `A = Re Λ(1+it)` and `B = Im Λ(1+it)`
have only real zeros, interlacing, Turán and Laguerre hold: the Fricke pair is a Hermite–Biehler pair with all zeros of
`Λ_S` on `Re s < 1`. **Lee–Yang fails** for every row and cutoff: the η coefficients on the window are supported on
`n ≡ 1 mod 6`, so the even part `g ≡ 0` (the mirror of the thesis's `h ≡ 0`); zeros pile up near `|z| = 1` on both sides;
no ratio bound. **Reading (corrected 2026-10-24 late):** domination of the Fricke pair is a true property only right of the level's
line `Re s = 1` (on the line `‖Λ_D‖ = ‖Λ_S‖` exactly), and reflected across any other line it is equivalent to the zero
statement; so it is **not** a finite-level mechanism for `θ < 1`. The measured facts stand: positivity, log-concavity,
the trivial row's zeros all on its line, the η zeros pinned to `½ + iγ` inside the front. Lean: `Bridge/BrandtProbe/HermiteBiehler.lean`
(standard axioms): `HBDominant L θ`, `F_ne_zero_of_HB`, **`LFunction_ne_zero_of_HB`**: levels eventually dominated right
of `θ ≥ ½` ⇒ `L(η) ≠ 0` on `Re s > θ`. This is the thesis's de Branges / Krein material (bits 4, 7; `RHProof/Sonin.lean`
axioms) landing on a concrete object. Sage running: the domination region `σ_HB(p) = inf{σ : ‖Λ_D‖ < ‖Λ_S‖ on Re s > σ}`
inside and outside the front, and its trend in p.

**HB region measured (2026-10-24 late, `research/sage_2026-10-24/hb_region/RESULTS.md`).** Confirms the correction: the Fricke
pair is dominated exactly on `Re s > 1` at all three levels and every height cap; `r = 1` on `Re s = 1` to 1e−12; `r > 1`
on `½ ≤ σ < 1` (minima 1.047, 1.061, 1.071); gate `Λ_S(s) = Λ_D(2 − s)` to 1e−10 over 200,800 points. Inside the front
`r(σ + it) ≈ (p/108)^{1−σ}·|Λ_η(2 − σ + it)/Λ_η(σ + it)|` to 3.5e−6 (slope 0.450 in p at σ = 0.55): the window makes
the ratio a known function of `L(η)`. The reflected pair `|Λ_S(2c − s̄)|/|Λ_S(s)|` is dominated on `Re s > c` exactly
when the zeros of `Λ_S` lie in `Re s ≤ c` (c = 0.72, 0.69, 0.59 at T = 40; 0.50 inside the front), the Phragmén–Lindelöf
equivalence, measured. Trivial row: `D = S`, `r ≡ 1`. **So HB is data, not a mechanism; the open input stands.**

**The two pieces not yet used on the forward route (Tom, 2026-10-24 late): the Grassmann / charpoly determinant and the
archimedean throat.** They are the two sides of one finite-level Weil form: the prime side is the fermionic determinant
over the cusp space (exterior powers ↔ Möbius; Witten-index identity `det(I − uB)·Σ h_k u^k = 1`; coefficients = Newton
identities in the Hecke traces, Eichler–Selberg, Deligne-bounded), the archimedean side is the Γ-factor whose phase is
the Riemann–Siegel θ (`ArchimedeanJoin`) and whose velocity is the only positive supply against the prime comb when
there is no pole (nonprincipal η). The thesis's payment route (`Payment.farBand_nonneg`, open near-band payment) is this
form for ζ. Readers launched on both clusters; the finite-level Weil form of a Brandt level is the next statement to write,
checked first against the restatement test that caught HB.

**The two pieces read (2026-10-24 late; `research/notes/2026-10-24_grassmann_determinant_cluster.md` with three addenda,
`2026-10-24_archimedean_payment_cluster.md`).** Determinant side: every finite-level identity is exact and the per-prime
factorisation puts ζ(s)ζ(s−1) on the photon line locally; every transfer into the strip in the thesis is an axiom or a Prop;
the ledger records "the level tower is zero-free by construction … the zeros sit in the Eisenstein/photon channel with
coefficient σ₁(m), identical at every level" and "Deligne … is structurally silent on the Eisenstein mode". Archimedean side:
`ArchKernel` is sorry-free (the kernel's unique root τ₀, strict monotonicity, far band ≥ 0); the ∀-window payment socket
"was FALSE"; "NO band split with separately-nonneg pieces can close ∀g"; `stability` now routes through
`EichlerSelbergHypothesis` and is flagged circular; **the pole is handled in the Bridge** (`PaymentPhoton.paid_nonneg`,
`PhotonRenorm`: the photon pole becomes a zero; Tom: "we had the pole stuff done already"); for pole-free targets "No
theorem covers M₀ = 0 windows" (measured positive: 142 `W(g₋) = 0.164` with `M₀ = 0`; 210 odd sector 15× margin).
**The join, written (`Bridge/BrandtProbe/WeilWindow.lean`, statements):** the pole-free Weil form of `L(η)` with the Brandt
row as its prime side: `vonMangoldtOf a a' = (a·log) ⋆ a'` (the Grassmann/Möbius inverse is `a'`), `vonMangoldtOf_window`
and `primeTermOf_window` (locality: a test function supported in `|u| < log N` sees only `n < N`, where the row equals
`6·a_η`), `brandt_primeTerm_window` (the Brandt level supplies the prime comb exactly on its window), `archTermOf k`,
`weilOf`, `WeilCriterionOf` (Weil 1952 for the target, named), `WindowPositive`, `L_ne_zero_of_windows`. **Status:** a
decomposition of the open input, not a mechanism: window positivity at every N is Weil's criterion; its far band is the
archimedean kernel's (proved), its near band for the pole-free η form is the open piece, with no payer identified.

**The one formulation in the Oct 19–24 record that is not a restatement (found 2026-10-24 night in the Oct 21
transcript; never built, never tested).** Weil's form with the pole removed, `Q_L(g) = arch(g) − comb(g)`, is under GRH
`Σ_γ |φ̂(γ)|² − [pole squares]`: a Hermitian form on any finite span of window test functions with **exactly one negative
square for ζ** (the pole, Tom's "one ghost, pole-paid") and **none for the pole-free rows L(η), L(η̄)**. An off-line zero
pair adds an indefinite rank-2 piece. So RH is: the integer `κ(Q_ζ | span) = 1` for every window span (Tom, 10-21: "κ = 1
is conserved as the window grows", his 2D Navier–Stokes). Why this is different from the four restatements: the Bridge
already has a *finite-level, proved* Π₁ structure with the same ghost. `WilsonPencil`: the Hecke pencil metric on the
Brandt module at a prime `q` is positive on the cusp space (Ramanujan, Deligne) and negative on the photon (eigenvalue
`q + 1 > 2√q`), inertia `(H − 1, 0, 1)`. A Gram matrix of vectors in a Pontryagin space Π₁ has at most one negative square.
So **if `Q_ζ` on a window span were the pencil-Gram matrix of vectors `v_g` in the level's Brandt module**, `κ ≤ 1` would
follow at every window from Deligne, with no reference to the zeros: a genuine level-to-global mechanism. The obstacle is
known from bit 12 (W1): the level aspect carries the comb but not the archimedean term, so `v_g` would need the
weight/archimedean component (`Throat`, `JacobiTower`). Numerical test launched 2026-10-24 night
(`research/sage_2026-10-24/pontryagin_index/`): κ of the full pole-free forms `Q_ζ`, `Q_η`, `Q_η̄`, `Q_ζ + Q_η + Q_η̄` on the
thesis and cosine spans at N = 46, 185, 463 (expected 1, 0, 0, 1), its stability under comb truncation at the window and
under growing bases, the pencil-metric inertia on `BrandtModule(p)` at q = 2, 3, and a direct Gram comparison
`v_g = Σ_{n<N} A_g(log n) n^{−1/2} B(n) P`. Result to be entered in §8.

### 7.6 Before the clone: 2026-10-16 to 20

* **Oct 16.** Nothing in either repository.
* **Oct 17–18 (night).** Eleven chapter evaluations, `new-physics/chapter{4..13,15}_evaluation.md` (untracked), with
  their recomputation scripts in `new-physics/checks/` (84 files): full reads, exact recomputation in pure Python, LMFDB
  cross-checks, a 91-prime Brandt scan. No evaluation of Ch14 (the RH proof) or Ch16 exists. RH-relevant verdicts:
  Ch13's "universe-internal RH" is the Ramanujan–Petersson bound at level 167 (Ihara's equivalence, Deligne's bound), a
  statement about 15 vertices; Deligne margins `max λ²/4q` = 0.8708 (167), 0.9782 (349); the golden primes
  {23, 67, 107, 167, 191, 199, 251, 383, 461, 499}; the mod-12 "alignment" breaks above 280. Ch9: Hecke operators T₅,
  T₇ at 167 built from the classical modular polynomials; the "Yang–Mills mass gap" is that graph's spectral gap. Every
  finite number in those chapters recomputed correctly.
* **Oct 18 (commit `155d7905c`, thesis).** Ch5 §5.5.7: `Tr U_p = h(ℚ(√−p))` for `p ≡ 7 mod 8` (half for `5 mod 8`), exact
  at 167, 197, 263, 349 (Deuring: the Frobenius-fixed cells are the reductions of the level's own CM points), and the
  cross-level splitting table (ℚ(√−197) and ℚ(√−349) split at 167, so the electron's and tau's CM points reach the vacuum
  as Heegner points, not cells). Ch7 Link 14b: the cell/derivative split (the Gross-vector result quoted in §7.5). The
  receipts are `09_strong…/review_checks_2026-10-18/defect_picture/` (README: the electron as a defect on the 167 vacuum;
  the declared α saddle on `B(167;197)` fails at 137.0241; class number of the level-197 Eichler order in the 167 algebra
  is `2740 = 2²·5·137`, not decisive). `m24_k3/` (the C4 constant `B₃ = (8√3π/3)·L(6.4.a.a, 2)` and M24 class 6A; forced by
  level 6, no geometric 6A action) is QCD, not RH. For the slice these are bit 3 (Deuring) and the positivity potential
  of §7.5, measured on the thesis's own levels.
* **Oct 19.** `openai-math` cloned and OpenAI's `Nonvanishing` built (7,061 jobs, 36 min); `QuasiRiemannCheck.lean`
  restates both comparator challenges, standard axioms; import scan of 2,924 modules clean. Gap note §§1–4b
  (`thesis_final/16_riemann_hypothesis/OPENAI_QUASI_RH_GAP_2026-10-19.md`, scripts in
  `review_checks_2026-10-19/openai_quasi_rh/`): the slot (7/8 hard-coded in three of the four inputs of
  `nonzero_of_common_signal`; `Socket.lean` makes it θ); `σ₀ = 11/12 − ℓ/4` with `ℓ = 1/6` capped by the high-side row
  count; `push_boundary.py`: 0.8750 → 0.8672 at density-hypothesis strength, three constraints failing together; the
  sequence table (cubic → hexagonal → involution → flipping primes → perfect squares → Ward → Krein → golden/quintic)
  against OpenAI's directories; the degree-n theta template (stage I `1 − 1/(4n)`, floor `1 − 1/n`: quintic is worse,
  `n = 2` has nothing to average, so `n = 3` is this probe's best case); longer theta rows (`low_side_lp.py`,
  `combined_lp.py`: 31/36 in the current design; with the marked moment averaged over slot primes the wall moves to the
  high side, where it needs better-than-density-hypothesis zero counts, i.e. is circular).
* **Oct 20.** Ch16 notes 4c–4u and about forty Bridge commits: the walls (`Ceiling`, `TeethFit`, `FieldWall`, 583/832,
  31/36), the architecture forced to ½ (`ForceHalf`, `HalfFill`), the motive as the Euler wall (`MotiveEuler`,
  `MotiveLocal`), the towers and levels (`CMWindow`, `CMStrip`, `PhotonRenorm`, `PhotonSector`, `HilbertPolya`,
  `JacobiTower`, `Throat`), the braid and principal photon (`ProbeBraid`, `PrincipalPhoton`, `GramPhotonSplit`), and the
  first in-place edit of OpenAI's boundary to 41999/48000 (`08ed419de`). All indexed in §3 and §7.2; the Sage in §7.4.

### 7.7 Where everything is after the merge of 2026-10-24, and what was never carried

**Two repositories, one checkout.** `new-physics` (the thesis; branch `master` = `openai-quasi-rh-gap`, 18 commits
ahead of `origin/master`, never pushed from here) contains `openai-math/` (this repository; branch `thesis-bridge`,
local only, no remote of its own; `origin` is `github.com/openai/math` and is never pushed to). `new-physics` ignores
`openai-math/` through `.git/info/exclude`, so the thesis repository cannot see the Bridge: its only pointer is
`thesis_final/16_riemann_hypothesis/OPENAI_BRIDGE_WHERE.md` → this file. `lean/.mcp.json` (the lean-lsp server entry) is tracked
from today; the old "never commit it" clause is gone from `CLAUDE.md` and §6.

**Merged today (2026-10-24).**
* `new-physics` `07703bc21`: the eleven chapter evaluations and `checks/` (Oct 17–18), `thesis_final/review_checks_2026-10-18/`,
  the `m24_k3` and `u_term_masters` receipts, three `openai_quasi_rh` files left out on Oct 20, `research_tools/env.sh`
  and the two macOS patches. `master` fast-forwarded; the sparse checkout needed `git add --sparse`.
* `openai-math` `c92d77623`: `Bridge/BrandtTower.lean`, §7, the two reader reports in `research/notes/`.
* Verified empty of unique content, so nothing to merge: branch `theta-48000` (ancestor of `thesis-bridge`), branch
  `thesis-bridge-snapshot` (`955db9400`, one squash; no file it has is missing from `thesis-bridge`), the dangling commit
  `1a9f7b4dd` (Oct 22; its kept twin `ba2d10248` has 451 more lines, nothing fewer), the directory
  `new-physics/openai-math-theta48000/` (an Oct 20 copy; its four differing Bridge files are the Oct 20 blobs
  `f9303bfa9`, `8085f8a63`, `cef83fd2f`, `80197a2d7`; left on disk, excluded from git), and the side-session notes
  (every file copied except one `.pyc`; `local_8d24fecf…` is an unrelated business project and is not copied).
  Scratchpads of sessions other than `e2f0d14e…`, `73ff28ee…`, `dd43365a…` are empty on disk.

**What the Bridge never read (the answer to "how much was not brought over").** Of the thesis files committed in the
week Oct 17–24 (966), the Bridge names 69; the rest is QCD (`09_strong…`, 784 files) and the Oct 19 scripts it copied
under Bridge names. The gap is older and larger: the thesis corpus imported on 2026-10-11 and written in August–October,
of which the Bridge used only `lean_rh_final/RHClose` (a few dozen modules), `14_number_theory/rh_proof/lean` (ported),
`proof.md`'s ledger, and the Sep notes read for §7.2. Never read, by folder (files): `experiments/sage` (725),
`16_riemann_hypothesis/sage` (464), `16_riemann_hypothesis/lean_rh_final` beyond RHClose (11,318 in all), `lean_clean`
(728), `lean_flt_base` (761, the Lean 4.33 supersingular carrier), `lean/Framework` (239), `notes/Turok Correspondance`
(283, notebooks 84–136; of these `8_letter_to_send.md` is read, 2026-11-16, `intake/raw/plans_2026-11-16/turok_letter/`:
no door or open statement is supplied by it), `11_qm_brandt_arithmetic/sage` (222), `07_mass_spectrum/sage` (91), `05_brandt_hamiltonian/sage`
(55), `14_number_theory/sage` (48), `Refs/notes` and `Refs/papers`. The icosian strand (§7.2 bit 11) lives entirely in
that unread part. Tom's reading of this (2026-10-24): "all that work should have been carrying; no wonder we can't figure
it out." The standing fix is §6 rule 4a and the inventory of §7.2: before any new Bridge step, the relevant thesis
folder above is read in full, not grepped.

### 7.8 Responsibility, and the re-examination (2026-10-24)

The scattering in §7.7 and the unread corpus are the Claude sessions' doing, this one included: each session kept its
own notes where it found convenient, built on OpenAI's side because that was where the Lean compiled, and treated the
thesis as "stale prose" (§0, now struck). Tom's words: "that's on you, Claude; you need to bring this all together and
re-examine." The rules in §6 (4a, 5) and `CLAUDE.md` are changed accordingly.

**The re-examination.** Every unread folder of §7.7 is read in full against the slot criteria of §7.1 — (i) rows in
OpenAI's Hecke family, (ii) a duality identity, (iii) an unconditional bound on short dual sums — and against the
forward/inverse distinction of §7.3. Each folder yields an entry in §7.2 (object; proved / measured / reading;
forward or inverse; which slot it could fill) and a note in `research/notes/`. Order, by likely bearing on the probe:
1. the icosian strand — **done 2026-10-24**, §7.2 bit 11 and `research/notes/2026-10-24_icosian_strand.md`;
2. `16_riemann_hypothesis/sage` (464) and `experiments/sage` (725): the RH Sage corpus;
3. `11_qm_brandt_arithmetic/sage` (222), `05_brandt_hamiltonian/sage` (55), `07_mass_spectrum/sage` (91),
   `14_number_theory/sage` (48): the Brandt-side Sage;
4. `lean_rh_final` beyond `RHClose` (the 42 RH doors, the 118 terminals of `rh_terminals_2026-09-27.txt`), `lean_clean`,
   `lean_flt_base` (the Lean 4.33 supersingular carrier), `lean/Framework`;
5. `Refs/notes`, `Refs/papers`, `notes/` (the Sep bridges: Hartnoll, Turok, packing cascade).
What is found that fits (i)–(iii) is built in Lean as a component of the probe of §7.3; what does not fit is recorded as
such, once, so no session re-reads it from zero.

### 7.9 Put together (2026-10-24, evening): the assembled chain, link by link

One chain, OpenAI's shape, Tom's parts. Each link carries its status. Read this before anything else in §7.

```
  level p  ──►  BrandtTower (T n, Eichler weights, photon law, Ramanujan on the cusp space)        structure; term not built
      │
      ├─► T n self-adjoint; photon eigenvector σ₁(n); exact split ⟪v,T v⟫ = photon + ⟪v^c,T v^c⟫  PROVED
      ├─► Ramanujan at primes  ⇒  ‖⟪w,T n w⟫‖ ≤ d(n)√n ⟪w,w⟫ on the cusp space, all n ≥ 1       PROVED (today)
      │
  level operator T p (involution, commutes, multiplicative at p, fixes the photon)                fields (Tom, 10-24)
      ├─► Deligne at EVERY n ≥ 1 on the cusp space; pairing bound at every n                        PROVED
      ├─► spectral form at every n: a Brandt cusp vector of mass 6 is a CMWindow.Level              PROVED
      │
  rows = class-group twists P_{η'} (RowFamily)                                                    structure
      ├─► Deuring window  ⟪P_r, T n P_r⟫ = c·a_{η_r}(n), n < p/|D|                                exact in Sage; field
      ├─► orthogonality of rows; nonprincipal rows photon-free (Gross)                            exact in Sage; field
      ├─► every row: pairing ≤ photon + d(n)√n·cuspMass                                           PROVED
      ├─► trivial bound on short sums over rows (what a sieve must beat)                          PROVED
      │
      ├─► RowSieve: Σ_r |Σ_{n<K} a_n ⟪P_r^c,T n P_r^c⟫|² ≤ C(p+K)^{1+ε}‖a‖²Σ cuspMass²            OPEN (Deshouillers–Iwaniec: a theorem to match)
      ├─► DualRow: the level's Fricke identity, D(n)=0 on the window, two sums of length √p         exact in Sage; structure
      │
  THE FORWARD ROUTE (Tom, 10-24: "where they vanish is the zeros"; no inverse object needed)
      ├─► the principal row is a CMStrip.StripLevel η (window, dual, Fricke)                        PROVED
      ├─► F_k → L(η) locally uniformly on Re s > ½ (strip_tendsto)                                  PROVED
      ├─► zeros of L(η) right of θ ⟷ limit points of the forward levels' zeros (Hurwitz both ways)  PROVED
      ├─► brandt_rows_zeroFree_iff: L(η) zero-free on Re s > θ  ⟺  forward Brandt levels eventually
      │     zero-free on compacts of Re s > θ                                                       PROVED
      ├─► the fronts (Oct 20, PROVED): every level zero is within ε_p of a zero of L(η) or above the √q front
      │     (FrontStrip.strip_zero_pinned, StrongFrontExp.strip_zero_pinned_exp, Front.zero_free_below_front);
      │     OpenAI's region carried onto the levels (ConnectPhoton)
      ├─► Hermite–Biehler (HermiteBiehler.lean, PROVED but VACUOUS below 1: ‖Λ_D‖ = ‖Λ_S‖ on Re s = 1 by
      │     the Fricke identity and real coefficients; reflecting across θ instead is equivalent to the
      │     zero statement by Phragmén–Lindelöf — a restatement, not a mechanism; correction 10-24 late)
      ├─► Weil-window decomposition (WeilWindow.lean, statements; Grassmann prime side = the row's von Mangoldt
      │     coefficients, local to the window; archimedean side = L(η)'s Γ-factor): far band paid by the kernel
      │     (ArchKernel, PROVED); near band for the pole-free form: OPEN, no payer; Weil's criterion named
      ├─► the archimedean side is ON the level, carried by the Fricke dual (§7.13; corrected 10-24 night): the dual
      │     correction is L at the reflected argument times the conductor power q^{1−s} (PhotonLevelSignal.norm_F_sub_R_le,
      │     PROVED), the η row's D vanishing below N turns q into q/N = |D| (forward_zeros T2: conductor-108 zero
      │     count), thesis W1 (sage/277) measured the scattering channel's conductor divergence −(log p)/π. What is
      │     not proved: that the dual's contribution to the η level's own explicit formula is exactly that shift
      │     plus a remainder positive on every window                                                    DATA + Lean pieces
                  ├─► THE TERMINAL ASSEMBLY (10-25 ~01:25, KappaRH.lean): riemannHypothesis_of_kappaOne — RH follows from a
      │     symmetric photon tower (PreTower data) at every level of which the level's own finite-height window
      │     form, ghost removed, has no negative plane on a resolving span (KappaOne). Every link proved; the two
      │     inputs are the tower data and KappaOne at every level (per level a Gram-signature check, for all
      │     levels RH)                                                                            PROVED (inputs named)
      ├─► THE LEVEL'S OWN EXPLICIT FORMULA, IN LEAN (10-24 night, §7.10 L3a–L3c): the argument principle on a
      │     rectangle (ArgumentPrinciple, Mathlib only), the edges of Λ_S (right = the von Mangoldt series = Λ_η on
      │     the window; left = the dual's log-derivative, conductor q/N₀ = |D|), the finite-height formula
      │     2πi Σ_ρ m_ρ h(ρ) = edges, and Qlevel = its zero sum, ≥ 0 when the zeros are on the line. Per-level
      │     certificate for the symmetric levels: κ ≤ 1 on a resolving span ⇒ visible zeros on the line
      │     (VisibleZeros, PhotonLevelExplicit: visible_on_line_of_κ); the left edge unconditional (LeftEdge)   PROVED
      ├─► the measured face of the input (Oct 20 data, entered 10-24 night, §7.12.5): finite-level zeros off the line
      │     are collided close pairs (global L zero next to a local Ward zero) above the front, separating back onto
      │     the line as p grows (12/16 → 14/16 → 16/16 identified at p = 5003, 20021, 50021)              DATA
      ├─► the conserved index (Oct 21 reading, stated 10-24 night, §7.12.6): RH ⟺ κ(arch − comb | span) = 1 on every
      │     window span; the level is a proved Π₁ space with the same ghost (WilsonPencil: cusp positive by Deligne,
      │     photon the one negative direction); a pencil-Gram realisation of the window form would give κ ≤ 1 from
      │     Deligne alone. Tested 10-24 night (pontryagin_index/): κ as RH predicts everywhere, pencil Π₁ confirmed,
      │     but no Gram correspondence between the two; the archimedean term is absent on the level side (W1)   TESTED, NEG
      │     (2026-11-14: the recipe tested was quadratic in the window, so the NEG is for that recipe only; §8 2026-11-14)
      └─► THE OPEN INPUT (unchanged): the forward levels are eventually zero-free on compacts of Re s > θ,
            uniformly in the level. Inside the front this equals L(η)'s zero-freeness (pinning), so a closing
            theorem must come from the structure shared by all levels (θ_S^c > 0 and log-concave at every
            level, the exact window, the Fricke pair, uniform coefficient bounds) and not from L(η).
            No candidate measured or proved today supplies it; none contradicts it.                      OPEN
  (the inverse-probe route below is kept for the record; its two clauses are not needed on the forward route)
  probe J from the dual short sums                                                                 shape only
      ├─► brandt_low_bound:  J = O(x^{θ+c+ω})                 OPEN — Sage (7.5): forward side small, inverse object absent
      ├─► brandt_high_bound: J − signal(η,1,c) = O(x^{β+c−σ}) through the window                   OPEN
      │
  S1  ForceHalf.beta_le_of_probe_at:  contract at θ  ⇒  β ≤ θ                                     PROVED (OpenAI + Bridge)
  S2  Continuation.nonzero_of_regularized_signal: small signal ⇒ L(χ,ρ) ≠ 0                        PROVED (OpenAI)
  S5  reciprocal growth                                                                            PROVED (OpenAI)
```

Around the chain, the other parts and where they sit:
* **Photon line = principal row = Eisenstein.** OpenAI's principal row is `L(η₀, 6z)` (`PrincipalPhoton`); the Brandt
  photon line carries `ζ(s)ζ(s−1)` with the level's Ward factor; the icosian ring is the rank-8 photon carrying
  `ζ_{ℚ(√5)} = ζ·L(χ₅)` (bit 11). The pole at `s = 1` is what Ward centering subtracts and what the Grassmann counterterm
  cancels (bit 5): the same subtraction in three coats, identity not yet written.
* **The Euler clause** is the ch9 motive: free for `θ ≥ 2/3`, `NoCommonZeroAt θ` below (`MotiveHecke`, proved continuation).
* **The Γ-factor** is the throat (`ArchimedeanJoin`): modulus, Riemann–Siegel phase, Weil weight in one function.
* **Positivity** for the sieve's weights: `w_f ≥ 0` (Gross–Waldspurger), one root number only; measured exactly on
  2026-10-18 at 167/197 for all 149 `|D| ≤ 2000`.
* **The detector** stays OpenAI's shape, not their sextic symbol: bit 10 proves any symbol detector is floored; the rows
  here are characters of CM orders, the duality is Fricke, not Poisson on sextic phases.

What decides the boundary: the two OPEN clauses. The low one is a sieve exponent against a dual length; the Sage run of
§7.5 step 1 (`research/sage_2026-10-24/brandt_rows/`) is the first measurement of it anyone has made. The high one is
OpenAI's `fixed_high_bound` mechanism on the window's complement, not yet written for the level. Everything above those
two lines is proved or exact. Everything below them is OpenAI's, proved. That is the whole picture; nothing else is
needed for `β ≤ θ(p, D)`, and `ζ ≠ 0` on `Re s > θ(p, D)` follows by S2.

### 7.10 The checklist: proving the chain in Lean (2026-10-24)

Two tracks. **Track O** lives in `openai-math/lean/OAI/Bridge/` and bolts onto OpenAI's sockets. **Track C** lives in
`new-physics/brandt_bridge/` (Mathlib only, toolchain `v4.34.1`, Mathlib `d13f23b7`, same as `openai-math/lean` so the
cache is shared): the thesis's parts on a clean modern toolchain, independent of OpenAI's tree. Every item is a Lean
statement already written down (file, name); "fill" means prove it without changing the statement; agents follow
`research/notes/AGENT_BRIEF_LEAN.md`. Status marks: [x] done, [ ] open, [~] in progress, [S] needs the Sage result,
[T] a theorem from the literature to formalize, [D] design decision for Tom.

**Done.**
- [x] O0.1 `BrandtTower`: structure, Eichler inner product, self-adjointness (`ip_mulVec_left`).
- [x] O0.2 exact split `ip_mulVec_split`; `pairing_bound_prime`.
- [x] O0.3 `cusp_bound_all`, `cusp_norm_bound`, `pairing_bound` (Deligne at every `n ≥ 1` from Ramanujan at primes).
- [x] O0.4 `BrandtProbe`: `RowFamily`, `rows_pairing_bound`, `row_pairing_bound_nonprincipal`, `rows_short_sum_trivial`.

**Track O, fillable now (statements in place, Sonnet work).**
- [x] O1 `Bridge/BrandtProbe/Contract.lean`: O1.1 `probePair_of_clauses`; O1.2 `beta_le_of_clauses`;
      O1.3 `rows_short_sum_of_sieve`; O1.4 `rows_pairing_total`. Proved 2026-10-24 (Sonnet), standard axioms. So the
      chain's top is closed: the two clauses for every primitive η at some θ give `β ≤ θ` (O1.2).
- [x] O2 `Bridge/BrandtProbe/Spectral.lean`: O2.1 `exists_cusp_spectral_data` (joint eigenbasis of the commuting
      self-adjoint family on the cusp space); O2.2 `exists_level` (a `CMWindow.Level` from a cusp vector of mass 6).
      Proved 2026-10-24 (Sonnet), standard axioms. Reusable: `OAI.exists_joint_basis` (joint orthonormal eigenbasis
      for any symmetric pairwise-commuting family on a finite-dimensional complex inner product space; Mathlib's
      `directSum_isInternal_of_pairwise_commute` restricted to the nonzero joint eigenspaces), `eigen_all` (a joint
      eigenvector at the primes is an eigenvector of every `T n`, by `T_rec` and `T_mul`). With O2.2 every
      `CMWindow`/`CMStrip` theorem applies to Brandt rows, in particular `strip_tendsto`.
- [x] O3 `Bridge/BrandtProbe/Window.lean`: O3.1 `inverse_window` (Dirichlet inversion is local below `N`);
      O3.2 `inverse_window_bound_poly` (polynomial bound on a Dirichlet inverse, exponent `k + 2 + t` with
      `C/m < 2^t`). Proved 2026-10-24 (Sonnet), standard axioms. The first O3.2 statement (`n^{k+2}`, constant free)
      was false; the Sonnet pass gave the counterexample `a = δ₁ + Cδ₂`, `a'(2^j) = (−C)^j`, and the statement was
      replaced by the true one.
- [x] O4 `Bridge/BrandtProbe/Dual.lean`: O4.1 `row_coeff_bound`; O4.2 `row_mellin_eq_completed` (the split Mellin
      integral per row, from `ThetaAux.mellin_theta_split`). Proved 2026-10-24 (Sonnet), standard axioms.

**Track O, after the Sage result (`research/sage_2026-10-24/brandt_rows/RESULTS.md`).**
- [x] O5.1–O5.4 `Bridge/BrandtProbe/ForwardZeros.lean` (proved 2026-10-24 night, Sonnet, standard axioms; L(η) is entire
      for nonprincipal η, `LFunction_entire_nonprincipal`, so no side conditions at 1, 2): limits of forward-level zeros
      are zeros of `L(η)`; every zero of `L(η)` in `Re s > ½` is lit by level zeros; `L(η)` zero-free on `Re s > θ` iff
      the forward levels are eventually zero-free on compacts of `Re s > θ` (θ ≥ ½). With these, the chain's open input
      is exactly the finite-level forward statement, in Lean.
- [D] O5 **reframed (Tom, 2026-10-24 night): no inverse object is needed.** With the dual vanishing on the window the
      level's completed function is the forward smoothed sum up to `e^{−c√p}`, so the target is a zero-free region for
      the forward `𝒮_p` within the front, uniform in `p` (`hzf`), from positivity (`w_f ≥ 0`, one root number, `θ_S^c`
      decaying at both ends). Sage test running (`forward_zeros/`). The earlier reading follows for the record:
      **The Sage of §7.5 says the character-twist rows alone give no inverse object**
      (the inverse sum is the signal itself); `J` needs a Möbius-weighted dual variable, the Brandt analogue of OpenAI's
      free rows `u`, i.e. the Grassmann/Ward weighting (bit 5) over a second row family. Design decision for Tom: which
      second family (the Hecke orbit of the CM vector under `T n` for `n` in a window? the class-group translates at a
      second order `O_c'`? the Grassmann product over primes `ℓ ≤ P` applied to the row vectors, `∏(1 − T ℓ ℓ^{−s})`,
      which is the operator `1/𝔅_P` and on the photon line the Ward product?). Until then `brandt_low_bound` stays a
      named input and O6 cannot be decomposed.
- [x] **Level fields added (Tom, 2026-10-24 night)** to `BrandtTower` in both trees: `level_prime`, `T_level_sq`,
      `T_level_comm`, `T_level_mul`, `photon_level`; `DualRow.dual_bound` added. Everything rebuilt.
- [x] O0.5–O0.8 `Bridge/BrandtProbe/LevelFull.lean` (proved 2026-10-24 night, Sonnet, standard axioms): the involution
      preserves the Eichler norm; Deligne at every `n ≥ 1` (`cusp_bound_full`); the photon eigenvalue at every `n` in
      `[0, σ₁(n)]`; `pairing_bound_full`; `exists_cusp_spectral_data_full`, `exists_level_full`. Reusable:
      `exists_level_decomp` (`n = p^k m`), `Op_mapsTo_K_pos`, `eigen_all_full`.
- [x] O2.3, O5.5 `Bridge/BrandtProbe/StripRow.lean` (proved 2026-10-24 night, Sonnet; **standard axioms end to end** once
      O0.8 landed): `normFiberCoeff_zero`; the principal row of a row family for nonprincipal
      η is a `CMStrip.StripLevel η` (`exists_stripLevel_principal`); **over a family of Brandt levels, `L(η)` is zero-free
      on `Re s > θ` iff the forward Brandt levels are eventually zero-free on compacts of `Re s > θ`**
      (`brandt_rows_zeroFree_iff`): the chain's open input, on the thesis's own object, in Lean.
- [S] O6 `brandt_high_bound`: window (O3) + tail of the Gaussian kernel beyond `N` + `strip_tendsto` (O2.2) + OpenAI's
      `fixed_high_bound` mechanism through `β`. Decompose once O5 fixes `J`.
- [x] O7 **closed negative** (`brandt_lp`, §7.12.12: θ = 1 under Deshouillers–Iwaniec; the dimension wall `(1+s)/2`; the window and the dual exclude each other; `brandt_low_bound`'s sorry is RH-strength). Original: [T] O7 `RowSieve`: the spectral large sieve for weight-2 level-`p` forms in Brandt normalization
      (Deshouillers–Iwaniec). Not in Mathlib. Two routes: (a) formalize the theorem (large); (b) a per-level exact
      certificate (the sieve constant at fixed `p` is the top eigenvalue of a finite Gram matrix: Sage certificate +
      `norm_num`/interval arithmetic in Lean, as the thesis did for Ramanujan at 167). [D] which route.
- [D] O8 a `BrandtTower` term: the supersingular module at `p` (FLT's `SSLevelDatum`, Lean 4.33 in
      `thesis_final/16_riemann_hypothesis/lean_flt_base/`), or the explicit matrices at one level from Sage with
      `decide`-checked Hecke relations (`B167` has only `T₂`; all `T n` up to the window are needed).

**Track C (clean toolchain).**
- [x] C1 `brandt_bridge/BrandtBridge/BrandtTower.lean`: verbatim port (`import Mathlib`); built 2026-10-24 (8,926 jobs),
      every theorem on standard axioms, no sorry. The Brandt chain's tower now stands without OpenAI's tree.
- [x] C2 (2026-10-24, Sonnet, no sorry, standard axioms: `Target.lean`, `Theta.lean` = the whole `ThetaAux` section
      with `mellin_theta_split`, `BrandtProbe.lean` with the row family, sieve, dual, clauses, O1.3–4 and O4) port
      `BrandtProbe` with an abstract target: replace OpenAI's `Character`/`signal`/`beta` by a structure
      `Target` (a Dirichlet series with coefficients, its `LSeries`, a zero supremum) so the row family, sieve and
      clauses are stated against Mathlib's `LSeries`/`riemannZeta`/`DirichletCharacter.LFunction`.
- [x] C3 **reframed to the forward route, done** (2026-10-24 night, two Sonnets; `lake build` 8,936 jobs, no sorry,
      standard axioms). C3b's abstract target needs five fields only: Mathlib's `WeakFEPair`, `IsStrongFEPair` (replaces
      nonprincipality), `theta_eq` (`6⁻¹·pair.f τ = Σ a n e^{−πnτ}`), `L`, `L_eq` (`L = π^s Γ(s)⁻¹ Λ(s)/6` on `Re s > 0`).
      For a Brandt level that is not an OpenAI η someone must supply the strong pair with that `f`. Original wording: C3a **done** (Hurwitz ported; generic `ne_zero_of_locally_zeroFree_limit` for any `L` with `L 2 ≠ 0`;
      `riemannHypothesis_of_zeta_ne_zero` reproved from Mathlib's `riemannZeta_one_sub`, no OpenAI dependency); C3b the strip-level layer against an abstract `StripTarget` built on Mathlib's
      `StrongFEPair` (the only η-facts `strip_tendsto` uses are the coefficient sequence, the L-function, the theta pair
      and nonprincipality), with `strip_tendsto` as the goal. The S1/S2 port is not needed on the forward route.
      **Scope note:** the strip levels need η of order ≥ 3, so the Brandt forward route proves zero-freeness for the cubic
      `L(η)`, not for ζ; ζ's forward route is the photon-renormalized levels (`photonLevels_strip_zeroFree_iff`), same
      shape of open input.
- [x] C4 (2026-10-24 night, Sonnet, no sorry): `Level.lean` (OpenAI's `CMWindow.Level` fields), `Spectral.lean`,
      `LevelFull.lean`, `Window.lean` ported; `lake build` 8,933 jobs, standard axioms.
- [x] O5.6 `Bridge/BrandtProbe/HermiteBiehler.lean` (standard axioms) **but vacuous below 1** (correction 2026-10-24 late:
      `‖Λ_D‖ = ‖Λ_S‖` on `Re s = 1`; reflection across θ is equivalent to the zero statement). Not a mechanism.
- [x] O5.7 Sage `hb_region/` done: HB is data, not a mechanism (ratio = 1 on the level's line; reflected pair ⟺ zero
      location). The inside-front ratio is `(p/108)^{1−σ}` times the `L(η)` ratio. **The real open item: a theorem about all levels at once, from their shared
      structure, excluding zeros right of θ inside the front without using L(η).** No candidate yet.
- [x] C6 (2026-10-24 night, Sonnet, no sorry; `lake build` 8,939 jobs): `ForwardZeros`, `StripRow` and `HermiteBiehler` on
      the clean toolchain against `StripTarget` (extra hypotheses: `T.L 2 ≠ 0`, principal row photon-free; `T.a 0 = 0`
      proved from the strong pair). **The clean forward route is complete modulo the same open input:** Brandt tower →
      rows → strip level → `strip_tendsto` → Hurwitz → `brandt_rows_zeroFree_iff`, and `L_ne_zero_of_HB`, all Mathlib only.
- [ ] C5 `JacobiTower.jacobi_throat` and `ArchimedeanJoin` ported (Mathlib has the digamma and Γ facts used).

**Track K (the conserved index, 2026-10-24 night; §7.12.6).**
- [x] K1 Sage `pontryagin_index/` (2026-10-24, done): κ as RH predicts on every span (ζ 1, η 0, ζ_H 1), 60-digit confirmed;
      pencil inertia `(H − 1, 0, 1)` at four levels; **the pencil-Gram comparison (F) shows no correspondence** (§7.12.6).
- [ ] K2 Lean, **not justified by K1 as it stands**; only if a different level vector (K3) reproduces the form: `Q_ζ` on a window span as the pencil-Gram matrix of level vectors,
      stated as the single named input; `κ ≤ 1` from `WilsonPencil` + Sylvester (finite linear algebra, provable);
      `RiemannHypothesis` from `κ = 1 on all windows` (Weil's criterion in Pontryagin form; the direction "κ ≤ 1 ⇒ no
      off-line pair" needs the rank-2 indefinite lemma, elementary).
- [~] K3 the weight-aspect form **closed negative** (Sage `weight_aspect/`, §7.12.10: the pencil is the Eichler–Selberg
      weight kernel exactly, weight 1 is not in it, no combination over k ≥ 2 gives `arch108`, golden levels no better than
      controls) **but reopened in the dual-side form** (correction, §7.12.10): the η level's own function has L(η)'s zero
      density (conductor `p/N = 108`), the dual's vanishing window supplying `−log N`. Running: `level_explicit/` (the
      level's own explicit formula with `comb_D`; the Gram with the dual component). K2 reopens if (E) shows a correspondence.

**Track L (the dual side in Lean, 2026-10-24 ~21:50; Tom: "integrate and test in Lean").**
- [x] L1 `BrandtProbe/DualConductor.lean` (Sonnet, ~3 min; no sorry, standard axioms, compiled by the parent):
      `theta_dual_fricke`, `completed_swap`/`completed_swap_gen`, `completed_dual_eq_LSeries` (Re s < −½), `F_eq_dual_LSeries`,
      `LSeries_dual_factor`, **`F_eq_conductor_form`** (the factor `((q/N₀)/4π²)^{1−s}`: the conductor is `q/N₀`),
      `gamma_pair_shift`, `window_le_N₀`. The open item named in the docstring only: the properties of `1 + R(2−s)`.
- [x] L2 `ScatteringChannel.lean` (Sonnet, ~2 min; no sorry, standard axioms): W1's `δ_p^±` as definition, `Dscat_ge`,
      **`delta_residual_le`** (`|δ_p^± + log p/π| ≤ 3 log p/(π√p)`, p ≥ 4), `delta_tendsto`, sum and difference channels.
- [ ] L3 the explicit formula for a non-self-dual Fricke pair as a Lean statement over the level's zeros (residue theorem on
      `Λ_S`, `Λ_S'/Λ_S` on both half-planes via `completed_swap`), `comb_D = log N₀·ĥ(0)/2π + comb_D^{rem}`; then the named
      input `comb_D^{rem} = Γ-correction + comb_η(1−s)` (measured to 1e−9; not a theorem). Fix or scope the `0 ≤ β`
      hypothesis of `TowerProbe.visible_zero_le` (the level has zeros at Re s ≈ −8).
- [ ] **L3 proper (Tom, 2026-10-24 ~23:50: "so build L3 the residue theorem in Lean"), launched in three parts.**
            **L3a done** (`Bridge/ArgumentPrinciple.lean`, Opus, 40 min of a 90-min budget; 524 lines, `import Mathlib` only; nine
      theorems, no sorry, standard axioms, compiled by the parent; commit `1baec33b0`). **The argument principle on a
      rectangle is in Lean.** `rectIntegral f z w` is Mathlib's four-edge boundary expression (so Mathlib's Cauchy theorems
      apply unchanged); `rectIntegral_inv_sub` (`∮ (s−ρ)⁻¹ = 2πi`, edge by edge with FTC for `log`, the two half-plane jumps
      giving πi each); `rectIntegral_mul_inv_sub` (`∮ h/(s−ρ) = 2πi·h(ρ)`, Cauchy off `{ρ}` applied to `dslope h ρ`);
      `finite_zeros_of_isCompact`, `finite_zeros_rect`; `exists_factor_of_finite_divisor` (the factorisation
      `f = ∏(s−u)^{order}·g`, `g` analytic zero-free, from Mathlib's `MeromorphicOn.extract_zeros_poles` plus the identity
      theorem); `rectIntegral_mul_logDeriv_of_factor` (`∮ h·logDeriv f = 2πi Σ_{ρᵢ ∈ R°} mᵢ h(ρᵢ)`, zeros outside R contributing
      0); **`rectIntegral_mul_logDeriv_entire`** and `two_pi_I_inv_mul_rectIntegral_mul_logDeriv_entire` (f entire, `∃ s, f s ≠ 0`,
      `f ≠ 0` on the boundary, h differentiable on the rectangle ⇒ the boundary integral is `2πi Σ_ρ analyticOrderNatAt f ρ ·
      h ρ` over the finite zero set in the rectangle). What Mathlib had: Cauchy–Goursat on rectangles, `dslope`, `logDeriv_*`,
      `MeromorphicOn.divisor` and `extract_zeros_poles`; what it lacked: any residue theorem or argument principle on a
      rectangle and `∮ (s−ρ)⁻¹` on a rectangle. Reusable: `rectIntegral_add/sum/const_mul/congr`.
            **L3b done** (`BrandtProbe/LevelExplicitEdges.lean`, Sonnet, 14 min; no sorry, standard axioms, compiled by the parent):
      `Lam_differentiable`, `Lam_analyticOnNhd`, `Lam_ne_zero_of_large_re` (for `Re s ≥ 7/2`, via `CMWindow.Level.LSeries_ne_zero`),
      `Lam_not_identically_zero`; **`logDeriv_Lam_right`** (`Re s > 9/2`: `log(√q/2π) + logDeriv Γ s − LSeries(vonMangoldtOf
      levelArith levelInv) s`); **`logDeriv_Lam_left_swap`** (for every `s`, no hypotheses: `logDeriv Λ_S s = −logDeriv Λ_D (2−s)`)
      and **`logDeriv_Lam_left`** (`Re s < −½`: `log(√q/2π) − log((q/N₀)/4π²) − logDeriv Γ(2−s) − logDeriv(1+R)(2−s)`, the `ψ(s)`
      terms cancelling; cross-checked against `completed_dual_eq_LSeries`); **`zeros_finite_in_rect`** (no hypotheses on the
      box; accumulation point + identity theorem); **`exists_rect_boundary_zero_free`** (a `T ∈ [T₀, T₀+1]` with `Λ_S ≠ 0` on
      `Im s = ±T`); `hEdge` and its integrability on zero-free horizontal segments. No size bound. **L3c done** (`BrandtProbe/LevelExplicit.lean`, Sonnet, 5 min; 14 theorems, no sorry, standard axioms, compiled by the
      parent; commit `6ba77d4c5`). **The finite-height explicit formula for the level is a Lean theorem:**
      `level_explicit_formula` (`2πi Σ_{ρ ∈ zerosIn} m_ρ h(ρ) = rectIntegral (h · logDeriv Λ_S)` over `[a, b] × [−T, T]`,
      boundary zero-free, h differentiable), `rectIntegral_Lam_edges` (the four edges with Lean-checked signs: bottom `+`,
      top `−`, right `+i∫`, left `−i∫`), **`level_explicit_formula_edges`** (`9/2 < b`: right edge `i∫ h(b+iy)[log(√q/2π) +
      logDeriv Γ − LSeries Λ_a] dy`, left edge `−i∫ h(a+iy)(−logDeriv Λ_D(2−(a+iy))) dy`, plus `hEdge(−T) − hEdge(T)`),
      `level_explicit_formula_edges_conductor` (left edge in the conductor form), the `_simple` forms; **the level's
      finite-height window form** `hPair Φ Ψ s := conj(Φ(conj((s−1)/i)))·Ψ((s−1)/i)` centred on `Re s = 1`,
      `Qlevel := (2πi)⁻¹ rectIntegral (hPair · logDeriv Λ_S)`, **`Qlevel_eq_zero_sum`** (`= Σ_{ρ} m_ρ conj(Φ(conj γ_ρ))Ψ(γ_ρ)`,
      the finite-level `Σ conj(φ̂(γ))ψ̂(γ)`), **`Qlevel_self_re_nonneg`** (zeros on the line ⇒ `Qlevel(Φ,Φ) ≥ 0`), `Qlevel_edges`.
      One explicit assumption kept, `hleft` (`Λ_S ≠ 0` on `Re s = a`; the right edge is automatic). `Λ_S` is not forced into
      `LevelZeroSum` (its zeros pair `s ↔ 2 − s`). **L3e** (Sonnet running, `LeftEdge.lean`): `‖R(w)‖ < 1` for `Re w` large ⇒
      `Λ_S ≠ 0` on `Re s ≤ A`, discharging `hleft`; the formula then needs only the zero-free horizontal `T` that
      `exists_rect_boundary_zero_free` supplies. **L3d** (Sonnet running, `PhotonLevelExplicit.lean`): the same for the
      symmetric photon levels `Ξ_k` centred at ½ (`sym`/`real_coeffs` give the `1 − s̄` pairing), built as a `LevelZeroSum` on a
      span, and **`visible_on_line_of_κ`**: κ ≤ 1 of the level's finite-height window form on a resolving span ⇒ every zero
            below the height is on the line — the per-level certificate, with its hypotheses named.
      **L3e done** (`BrandtProbe/LeftEdge.lean`, Sonnet, 4 min; 13 theorems, no sorry, standard axioms; commit `3448c999e`):
      `exists_first_D` (a first nonzero dual index exists, else Λ_S ≡ 0), `norm_R_le` (`‖R(w)‖ ≤ C·(N₀/(N₀+1))^{Re w − 3}`),
      `R_tendsto_zero`, `exists_R_lt_one`, **`Lam_ne_zero_of_small_re`** (`Λ_S ≠ 0` on `Re s ≤ Aleft L`, `Aleft ≤ −1`, from
      `Λ_S(s) = −(√q/2π)^{2−s}Γ(2−s) D(N₀) N₀^{−(2−s)}(1 + R(2−s))`), `hleft_of_le`, **`level_explicit_formula_edges_unconditional`**
      and **`exists_level_explicit_formula`**: for `a ≤ Aleft`, `b > 9/2`, every `T₀ ≥ 0` has a `T ∈ [T₀, T₀+1]` with the
      finite-height explicit formula for every differentiable `h`. **The level's explicit formula has no remaining
      assumption.**
      **L3d done** (`Bridge/PhotonLevelExplicit.lean`, Sonnet, 4.5 min; 12 theorems, no sorry, standard axioms; commit
      `c710d6e54`): `evAt`, `hPairHalf` centred at ½ with **`hPairHalf_partner`** (`= conj(evAt Φ (1−s̄))·evAt Ψ s`, exactly
      `LevelZeroSum.explicit`'s term), `QΞ`, `zerosΞ`, **`QΞ_eq_zero_sum`**, `QΞ_self_re_nonneg`; `comb`, `evLin`, `QΞV_eq_zero_sum`;
      **`levelZeroSumΞ … P hres : LevelZeroSum (T.Ξ k) T₀ (Fin m → ℂ)`** with `Q u v := QΞ(comb u, comb v) − conj(P u)·P v`,
      `vis := zerosΞ`, `tail := 0`, `ε := 0`; **`visible_on_line_of_κ`**, hypotheses exactly: `Ξ_k` entire and not identically
      zero, `a ≤ b`, `0 ≤ T₀`, `Ξ_k ≠ 0` on the rectangle's boundary, the span's `Φᵢ` entire, simple zeros in the rectangle,
      every zero with `|Im| < T₀` inside the strip `[a, b]` (`hstrip`), a ghost functional `P` with `{ev_ρ} ∪ {P}` linearly
      independent (`hres`), and `hκ`: the ghosted form `QΞ − P*P` has no negative plane; conclusion: every zero with `|Im| < T₀`
      has `Re = ½`. Two findings that changed the statement: (i) `LevelZeroSum` cannot encode "no pole" (its `resolves` field
      needs an independent pole functional), so the ghost `P` is explicit data and `hκ` is on the ghosted form — this is
      meaningful: PSD of `QΞ` on the span (RH for the visible zeros) gives the ghosted form exactly one negative square and
      no negative plane, while an off-line pair plus `P` gives a negative plane; (ii) the tower's `analytic` field already
      makes `Ξ_k` pole-free (route (ii), `hent`); the Sage `Ξ_p = ½[Λ_R(s) + Λ_R(1−s)]` has simple poles at 0 and 1, for which
      `s(s−1)Ξ` would add a rank-2 indefinite piece `h(0) + h(1)`, not formalised. **Per-level checkability (from
      `PHOTON_RESULTS.md`)**: `hbd`, `hsimple`, `hstrip` are checkable up to the front (`a = −½, b = 3/2, T₀ = 20` is the 16/16
      box at 50021); `hres` is a rank condition needing `m ≥ #zeros + 1`; `hκ` is a Gram-signature test on `QΞ − P*P`.
      **Build:** `OAI/Bridge/All.lean` (aggregator of every Bridge module, 970 imports; the first version put the module
      docstring before the imports and failed to parse, corrected) builds together with OpenAI's trunk: `lake build
      OAI.Bridge.All` (result in `scripts/build_all_aggregator_2026-10-24_night.log` after the correction).
- [x] L4 port L1–L2 to `brandt_bridge/` (Mathlib only). *(see below)*
- [x] L5 **the Π₁ structure in Lean (Tom, ~22:20: "so try it in Lean"; Sonnet, 2.5 min; no sorry, standard axioms, compiled by
      the parent; commit `2db91a448`).** `Bridge/PontryaginPencil.lean`: `pen ℓ u v = 4ℓ·ip u v − ip(Tℓu, Tℓv)` sesquilinear
      Hermitian (`pen_conj`, `pen_self_re`); `pen_cusp_nonneg` (from `cusp_norm_bound`, `d(ℓ) = 2`, `ip_self_re_eq`);
      `T_photon` (`Tℓ·𝟙 = (ℓ+1)𝟙`, needs `ℓ` prime); `pen_photon` (`(pen ℓ 𝟙 𝟙).re = −(ℓ−1)²·mass`), `pen_photon_neg`;
      `NegPlane`/`NegPlaneG`/`NoNegPlane`; **`pen_noNegPlane`** (the witness `(ip 𝟙 v, −ip 𝟙 u)` lands the plane in the cusp
      hyperplane); **`gram_noNegPlane`** (over any ℂ-module, with the necessary `f 0 0 = 0`: the agent found the statement
      false without it, `f ≡ −1`, `vec = 0`), `gram_noNegPlane_brandt`, `pen_gram_noNegPlane`; `matForm`,
      **`le_one_negEigen_of_noNegPlane`**, **`card_negEigen_le_one`** (a Hermitian matrix whose form has no negative plane has
      at most one negative eigenvalue; from `mulVec_eigenvectorBasis` and orthonormality). Original brief:
      the pencil form `pen ℓ u v = 4ℓ·ip u v − ip(Tℓu, Tℓv)` on the Brandt module; `pen_cusp_nonneg` (from `cusp_norm_bound`,
      Deligne), `pen_photon_neg` (`−(ℓ−1)²·mass`), **`pen_noNegPlane`** (no 2-dimensional subspace is negative definite: the
      module with the pencil form is a Pontryagin space with one negative square), and **`gram_noNegPlane`** (the Gram form
      of any finite family of vectors inherits it, so any pencil-Gram matrix has at most one negative eigenvalue). What is
      not claimed, stated in the docstring: that the window form of L(η) is such a Gram. The natural recipes are measured
      false (`pontryagin_index` F, `gram_dual`), and the bare existential "∃ vectors with this Gram" is equivalent to
      positive-semidefiniteness by Cholesky (any PSD matrix is a Gram matrix in any inner-product space of enough
            dimension; the Brandt module at level p has H ≈ p/12 ≥ the span dimension), so it would be a restatement of
      `WindowPositive`, not an input. The content, if any, is in a specific recipe; none has survived.
- [~] L6 **the pencil into the gaps (Tom, ~22:30: "shove it into our gaps and see").** Lean half done (Sonnet, ~5 min; no sorry,
      standard axioms, compiled by the parent): `Bridge/PencilGaps.lean`. **What the pencil/Eichler structure reaches, as
      theorems:** `windowPositive_of_eichlerGram` and `_pol` (the window form as an Eichler Gram, diagonal or polarised, ⇒
      `WindowPositive`), composed to `L_ne_zero_of_windows_of_eichlerGram` (a tower of levels `B N`, Gram at each level,
      `WeilCriterionOf` kept as hypothesis); `even/oddSectorPositive_of_eichlerGram` and `_pol`, composed to
      `riemannHypothesis_of_eichlerGram_sectors` (`WeilCriterion`, `ArchIntegrable` kept); `poleFreeForm_noNegPlane_of_pencilGram`
      and `pencilGram_card_negEigen_le_one` (any pencil-Gram matrix is Hermitian with ≤ 1 negative eigenvalue: κ ≤ 1 from
      Deligne, Gram as hypothesis); `cusp_hecke_contraction` (`‖(2√ℓ)⁻¹ Tℓ w‖ ≤ ‖w‖` on the cusp space), `brandtTower` as a
      `HilbertPolya.Tower` with `brandt_coefficient_bound`. **The honest finding, proved in Lean (`*_iff_exists_eichlerGram`,
      `exists_vec_ip_self`):** the diagonal Gram hypothesis is *equivalent* to the positivity it concludes (any nonnegative
      real is an Eichler square of a vector), so the diagonal theorems carry no information beyond `WindowPositive` /
      `EvenSectorPositive`; the polarised Gram (`weilOf (conv g h) = ip (v g) (v h)` for all pairs) is the non-vacuous form
      and nothing in the repo supplies such a `v` (the measured recipes fail, `gram_dual`). `LemmaA` is not instantiated: its
      bounded-vector clause holds for any vectors and its unitary bound is Eichler self-adjointness, so the contraction is
      not an input of it; its second clause (the limit equals OpenAI's signal) is about the zeros of L(η). The docstring
      table over all 28 open inputs: the pencil reaches `WindowPositive`, `EvenSectorPositive`, `OddSectorPositive` (as above)
      and `LemmaA` partially; the other 22 are growth, zero location, analytic continuation or Weil's theorem for the limit,
      which no finite-level positivity reaches. Opus gap sweep (`research/notes/2026-10-24_pencil_into_gaps.md`) running. Original brief: Sonnet: `Bridge/PencilGaps.lean`,
      for each open input the strongest true implication from the Eichler/pencil structure with the Gram hypothesis explicit
      (`windowPositive_of_eichlerGram` → `L_ne_zero_of_windows`; `even/oddSectorPositive_of_eichlerGram` →
      `riemannHypothesis_of_sectors`; `poleFreeForm_noNegPlane_of_pencilGram`; `cusp_hecke_contraction` toward `LemmaA`), and
      a docstring table over all 28 open inputs. Opus: `research/notes/2026-10-24_pencil_into_gaps.md`, per input what the
      Π₁ structure plus the dual-conductor identity gives, whether the remainder is a restatement, and the finite-level
      check that would decide it; ranked targets; specifically whether `κ(Q_level | windows below the front) ≤ 1` is
            `TowerZeros.visible_on_line` and provable from Π₁ + the explicit formula once L3 is in Lean.
- [ ] L7 **"look for a v" (Tom, ~22:45; Opus running, `research/sage_2026-10-24/find_v/`).** The polarised Gram `Q(g,h) =
      [v_g, v_h]` is a **Krein–Langer realisation**: `v_g = ĝ(A)e₀` for a generator `A` with `[e₀, e^{itA}e₀] = K(t)`, the
      pole-free Weil kernel on the window (stationary form of `Q`). Hilbert-space realisation ⟺ K positive-definite on the
      window (Weil); Π₁ realisation ⟺ K has one negative square (Krein–Langer; measured for ζ, `pontryagin_index`). The
      Brandt module with the pencil form is Π₁ (`PontryaginPencil`), its Fricke W is pencil-isometric and commutes with the
      Hecke flow, and the thesis already built the one-parameter group `U(t) = e^{−iS₂t}` of the Eichler-symmetrised Brandt
      Hamiltonian (`RHClose/BrandtUnitary.lean`, 2026-09-05, Tom: "I had hand delivered an operator that works"; `Ch 05`:
      `H = 3I − B₂` the hopping Laplacian). The test: (A) the matrix coefficient `⟨P_η, e^{itH_ℓ}P_η⟩` and log-weighted
      Hecke generators against `K_η` on the window (expected Plancherel-shaped, H-283); (B) the generator the window
      demands, fitted on the Hecke-orbit span `V_N` as a spectral measure with atoms initialised at L(η)'s zeros, and the
      decisive question **whether `A_fit` commutes with the Hecke operators / lies in the Hecke algebra on `V_N`**; (C) the
            Π₁ version for `K_{Z₀}` with the pencil metric (one negative atom = the photon?); (D) how W acts on `A_fit`.
- [x] L8 **Krein–Langer in Lean (Tom, ~22:55: "put it in Lean please"; Sonnet, 27 min; 45 declarations, no sorry, standard
      axioms, compiled by the parent in 22 s).** Proved: `ham ℓ`, `ham_selfAdjoint_ip`, `ham_photon`, `ham_cusp_bounds` (the
      mass gap at every level and prime, directly from the `ramanujan` field); `T_comm_prime` (every `T ℓ`, ℓ prime ∤ p,
      commutes with every `T n`, n > 0, by `Nat.recOnPosPrimePosCoprime` from `T_mul`, `T_rec`); `hamTower : HilbertPolya.Tower`,
      `flow ℓ t` its evolution, `flow_add`, `flow_zero`, `flow_comm_T`, `flow_comm_W` (via `Commute.exp_left`),
      `flow_coefficient_bound`; the transported `flowV` on `Fin H → ℂ`: `ip`-isometric, a group, commuting with `T n` and
      `W`, pencil-isometric at every ℓ′ > 0, and **`flowV_photon`: `e^{itH_ℓ}` fixes the photon** (the stationary phase);
      `W_sq`, `W_ip_isometry`, `W_pen_isometry`; **`kernelMat_stationary`** (semigroup law only), **`kernel_card_negEigen_le_one`**
      (any pencil-isometric family's kernel matrix has ≤ 1 negative eigenvalue; no group law needed, it is the pencil Gram
      of `U(tᵢ)e₀`), `kernel_posSemidef` (Eichler), and the four `brandtFlow_*` instantiations for the actual Brandt flow;
      `EichlerRealisation`, `PencilRealisation`, `windowPositive_of_eichlerRealisation`, `pencilRealisation_card_negEigen_le_one`,
      `eichlerRealisation_posSemidef`. Notes: `T 0` is unconstrained by the structure, so commutation statements carry
      `n > 0`; `NormedSpace.exp_add_of_commute` fails typeclass search on `E →L[ℂ] E`, worked around with
      `exp_add_of_commute_of_mem_ball`. The thesis's `BrandtUnitary` facts at 167 now hold at every level. Original brief: `Bridge/KreinLanger.lean`: the
      Hamiltonian `ham ℓ = (ℓ+1)·1 − T ℓ` (`ip`-self-adjoint; photon stationary `ham ℓ 𝟙 = 0`; cusp spectrum in
      `[(√ℓ−1)², (√ℓ+1)²]`, the mass gap at every level and prime, porting `BrandtUnitary`'s 167 facts); the flow `e^{it·ham}`
      as `HilbertPolya.Tower.evolution`, commuting with every `T n` and with `W = T p`; `W` `ip`-unitary and pencil-isometric;
      **`kernel_card_negEigen_le_one`**: the kernel matrix `[U(tᵢ)e₀, U(tⱼ)e₀]` of a pencil-isometric group is Hermitian with
      ≤ 1 negative eigenvalue (stationarity + `pencilGram_card_negEigen_le_one`), and `kernel_posSemidef` for the Eichler
      metric; `EichlerRealisation`/`PencilRealisation` of a window form and the theorems realisation ⇒ `WindowPositive`,
      realisation ⇒ κ ≤ 1 on every finite family of test functions. Not claimed: the converse (Krein–Langer's hard
            theorem) and the existence of a Hecke-built generator (under test, L7).
- [x] L6 (analysis half) **the gap sweep landed** (`research/notes/2026-10-24_pencil_into_gaps.md`, 412 lines). Findings: the
      pencil is Deligne at one prime read as a sign, so it bites only on "κ negative squares" statements; **Sylvester
      embedding: any Hermitian m×m matrix with ≤ 1 negative and ≤ H−1 positive eigenvalues is a `pen ℓ` Gram of Brandt
      vectors, so "X is a pencil Gram" ⟺ κ(X) ≤ 1 and every bare transfer restates its input** (sharpens L5's Cholesky
      remark); the pencil is local and blind to weight 1, so every analytic gap (OpenAI contract and splits, Ward, Tail*,
      PhotonWall, LemmaA, the LocallyZeroFree fields) keeps its input unchanged. **Where it works exactly, at one prime:**
      the pencil Gram of the ℓ-power Hecke orbit is the local Weil form with weight `4ℓ − λ² = 4ℓ sin²θ`, the photon as the
      pole; pole-paid positivity and κ = 0 on the Fricke-odd sector hold locally; all provable now (L9). **Data facts:**
      `TowerZeros.visible_on_line` is vacuous at every accessible level (visible height ≤ 1.39/1.62/1.76 at N = 46/185/463
      against the η level's lowest zero at height 2.821; the 5003 level has a zero at `0.500584 + 2.82093i`, just right of
      the line; the far-left zeros break its `strip` field); `SymmetricLevels.visible_on_line` **passes below the front**
      at 5003 and 20021 (off-line zeros only at 11.25 vs front 5.2, 15.70 vs 10.5). For the symmetric levels, `κ(Q_level |
      narrow windows) ≤ 1` is `visible_on_line` once L3 is in Lean (span separating the visible zeros, zeros above H small
      on it); for the non-self-dual η level it is not (off-line zeros at every finite p even under GRH). **Ranked targets:**
      (1) `SymmetricLevelTower.visible_on_line`, per level a finite statement: `offline_pair_negPlane` (finite Sylvester:
      an off-line pair forces a second negative square) then `visible_on_line_of_noNegPlane` against a named
      `LevelZeroSum` (L10); (2) the Weil sectors / `WindowPositive`: `pen_add_photon_nonneg`, `pen_frickeOdd_nonneg`,
      `pen_orbit_eq`, then the one untested parity-respecting recipe `FrickeParityGram` (L9; expected false for the W1
      reason); (3) the forward-route input via L3: `logDeriv_F_conductor` from `F_eq_conductor_form`, then L3 proper and the
      named remainder identity, which is **not RH-strength** (a statement about the dual coefficients beyond N₀ that holds
      in the limit from `strip_tendsto` and L(η)'s functional equation; F-type). Free items: `TailTheta` (dischargeable),
      `ArchIntegrable` (true for test functions), `LevelContinuation` (already closed for `photonLevels`). Cautions: the Lean
      `photonLevels` are lattice thetas, not `BrandtTower` terms, so `pen_*` does not apply to them as built; the cached
      5003/20021 photon data are the CM(−108) Brandt rows, not the Lean `photonLevels`.
- [x] L9 `Bridge/LocalWeil.lean` (Sonnet, 23 min; 10 theorems, no sorry, standard axioms, compiled by the parent; commit
      `6f1660d61`). **The local Weil correspondence, exact at every level p and prime ℓ ∤ p:** `pen_add_photon_nonneg`
      (pole-paid positivity: `0 ≤ pen(u,u) + (ℓ−1)²‖ip(𝟙,u)‖²/mass`, cross terms photon/cusp vanish), `pen_frickeOdd_nonneg`
      (`T p u = −u ⇒ ip(𝟙,u) = 0 ⇒ pen(u,u) ≥ 0`: the Fricke-odd sector has no ghost), `pen_photonFree_nonneg`, `pen_row_nonneg`
      and `pen_row_hecke_nonneg` (nonprincipal rows of a `RowFamily` and their Hecke images), the Hecke relation
      **`T_pow_mul_T_pow`** (`T(ℓ^j)T(ℓ^k) = Σ_{i≤min} ℓ^i T(ℓ^{j+k−2i})`, by induction from `T_rec`; `T_sq_eq`, all `T(ℓ^j)`
      commute), **`pen_orbit_eq`** (the pencil Gram of the ℓ-power Hecke orbit is the explicit local Weil form
      `Σ_i ℓ^i (3ℓ·ip(v, T(ℓ^{j+k−2i})v) − ip(v, T(ℓ²)T(ℓ^{j+k−2i})v))`; the sweep's constant `3ℓ` and index set verified,
      no correction needed), `orbitGram_posSemidef_of_photonFree` (the cusp space is T-stable: `ip_photon_orbit`), and
      `orbitGram_card_negEigen_le_one` for any v. **The recipe as a definition:** `OddWindowPositive`, `orbitVec`,
      `FrickeParityGram a' k F ℓ N` (a Fricke-odd row, a positive scalar, an orbit length with `ℓ^j < N`, coefficient maps
      left existential, and `weilOf (etaCoeff η) a' k (conv g h) = c·pen(orbitVec g, orbitVec h)` for odd window test
      functions), and **`oddSectorPositive_windows_of_frickeParityGram`** (the recipe ⇒ the odd-sector window form is ≥ 0,
      via `orbitVec_frickeOdd` and `pen_frickeOdd_nonneg`). Whether the recipe holds at 5003/20021 is a numerical question
      (transcendental arch integrals), not a `decide`; it has not been run.
- [x] L10 `Bridge/VisibleZeros.lean` (Sonnet, 22 min; 5 theorems, no sorry, standard axioms, compiled by the parent; commit
      `4de86cded`). **`offline_pair_negPlane`**: an off-line zero pair in a one-ghost form forces a second negative square
      (dual vectors for finitely many independent functionals on any ℂ-module, `exists_dual_vectors`, via
      `Submodule.exists_le_ker_of_lt_top`; the plane `x e₀ + y(e_a − e_b)` has `Q = −|x|² − 2|y|²`); `no_offline_of_noNegPlane`.
      **`LevelZeroSum`** (the shape of L3's output on a span), corrected by the agent in three places: the Weil term is
      `conj(ev(1 − s̄) u)·ev(s) v` (the first-draft `conj(ev s u) ev s v` is positive for every zero and cannot produce the
      rank-2 piece), a field `vis_complete` (every zero below H is listed; zeros simple), and **`tail_psd` replaced by a
      relative bound `tail ≤ ε·(Σ normSq(ev) + normSq(pole))`, `ε < 1`** — `tail_psd` made the theorem false (counterexample
      in the docstring: a positive-definite tail of size 10 swamps the off-line pair). **`visible_on_line_of_noNegPlane`**
      (`hpartner : Ξ s = 0 → Ξ(1 − s̄) = 0`, `Z : LevelZeroSum`, κ ≤ 1 ⇒ every zero below H has `Re s = ½`) and its tower form
      `visible_on_line_of_noNegPlane_tower` with `hpartner` from `zero_quadruple`, not using `T.visible_on_line`. **What L3
      must now deliver for a symmetric level on a span:** the explicit formula in that pairing form, simple visible zeros,
      completeness below H, and the tail bound with ε < 1 (a norm bound against the visible part, which is where the
      front enters).
- [x] L11 `Bridge/FreeItems.lean` (Sonnet, 31 min incl. a 26-min `lake build` of imports; no sorry, standard axioms, compiled
      by the parent). **Two open inputs of the wiring report discharged:** `archIntegrable_of_isTest : IsTest f → ArchIntegrable f`
      (the digamma bound was already in the tree, `Ostmann.sharp_digamma_strip`, giving `|archWeight r| ≤ (59 + |γ|) +
      log(|r|/2 + 2)`; the cosine transform of a test function is a Schwartz Fourier transform, decaying like `(1+|r|)⁻³`) and
      `archIntegrable_conv : IsTest g → ArchIntegrable (conv g g)`, exactly the `harch` hypothesis of `WeilParity`'s
      `weilPositive_of_sectors` / `riemannHypothesis_of_sectors`; `tailTheta_of_firstTail (FirstTail eps S) (67/100 ≤ θ) :
      TailTheta θ S` and `exists_sourceExclusions_tailTheta (2/3 < θ) (SourceExclusions S') : ∃ S ⊇ S', SourceExclusions S ∧
      TailTheta θ S`, discharging the `hS`, `hT` hypotheses of `ProbeOnly.contract_of_probe_bounds` (`TailTheta θ S` is not
      true of every S: it needs the primes of norm < 4 inside S; the chain's sets have them). And `logDeriv_F_conductor`
      exactly as stated (via `logDeriv_congr_nhds`, `logDeriv_const_mul`, `logDeriv_fun_mul`), the conductor term
            `−log((q/N₀)/4π²)` of the η level's own explicit formula. **Follow-up done: `Bridge/Discharged.lean`** (Sonnet, 2.5 min;
      10 theorems, no sorry, standard axioms, compiled by the parent; commit `001c1b3d8`): `weilPositive_of_sectors'
      (EvenSectorPositive) (OddSectorPositive) : WeilPositive`; `riemannHypothesis_of_sectors' (WeilCriterion) (Even) (Odd) :
      RiemannHypothesis`; `riemannHypothesis_of_eichlerGram_sectors'` (WeilCriterion + the two polarised Eichler Grams);
      `contract_of_probe_bounds' (2/3 < θ ≤ 1) (SourceExclusions S') (hp : ∀ S hS, S' ⊆ S → ProbeBoundsAt θ c S hS) :
      UniformCommonProbeAt θ c`, `zeta_ne_zero_of_probe_bounds'` (θ ≤ 41999/48000), **`beta_le_of_probe_bounds' : β ≤ θ`**, the
      `_exists'` forms, and the `FirstTail` forms at 67/100 ≤ θ. **The chain's open inputs after the discharge, as Lean states
      them:** RH side `WeilCriterion`, `EvenSectorPositive`, `OddSectorPositive` (or the two Gram identities); ζ side
      `ProbeBoundsAt θ c S hS` for all `SourceExclusions` sets containing a fixed `S'`. `ArchIntegrable` and `TailTheta` no
      longer appear on any chain.
- [x] L3 (prime side; Sonnet, 9 min; 12 theorems, no sorry, standard axioms, compiled by the parent; commit `df0607c93`):
      `BrandtProbe/LevelLogDeriv.lean`. `levelArith` (the level's coefficients as an `ArithmeticFunction`, `levelArith 1 = 6`
      derived), `levelInv` its Dirichlet inverse (Mathlib `dirichletInverse`), `LSeriesSummable_levelInverse` (any inverse
      converges absolutely for `Re s > 9/2`, via `inverse_window_bound_of_le`), `LSeries_mul_inverse`,
      `logDeriv_LSeries_eq_neg_vonMangoldtOf` (generic), **`logDeriv_F_eq_vonMangoldt`** (`logDeriv L.F s = −LSeries
      (vonMangoldtOf a a') s`, `Re s > 5/2` with the inverse's summability, unconditional for `Re s > 9/2`),
      `vonMangoldt_level_sub_eta_window` (`(Λ_a − Λ_η) n = 0` for `n < N`), **`logDeriv_F_eq_vonMangoldt_window`**
      (`logDeriv L.F s = −Σ_{n<N} Λ_η(n) n^{−s} − LSeries(Λ_a·1_{n≥N}) s`) and the difference form (sign: `logDeriv F + LSeries Λ_η
      = −LSeries (Λ_a − Λ_η)`; the brief had a plus, corrected by the agent); on the dual side the structural
      `logDeriv_LSeries_dual : logDeriv (LSeries D) w = −log N₀ + logDeriv (1 + R) w` (`Re w > 5/2`), the von Mangoldt form
      not stated because `1 + R` lives on the frequencies `log(n/N₀)` where `ArithmeticFunction` has no convolution. **So
      both prime sides of the level's own explicit formula are now Lean: right half-plane = the level's von Mangoldt
      series = `Λ_η` on the window; left half-plane = `−log((q/N₀)/4π²) − logDeriv Γ(2−s) − logDeriv Γ(s) − logDeriv(1+R)(2−s)`
      (`FreeItems`).** What remains for L3 proper: the residue theorem on `Λ_S` over a rectangle (not in Mathlib) joining
      them to the `LevelZeroSum` of L10, and the tail bound against the visible part.
- [x] L4 (Sonnet, 3 min): `brandt_bridge/BrandtBridge/{PontryaginPencil,DualConductor}.lean` ported against the clean
      `StripTarget`, every theorem, no sorry, standard axioms; root imports added by the parent; `lake build` 8,941 jobs
      (`new-physics` commit `5abe19458`). The clean forward route now carries the Π₁ structure and the dual conductor.
- [ ] wiring report re-run under zsh in the background (`lean/scripts/wiring_report_run_2026-10-24_night.log`) to confirm the
      status of every RH / ζ ≠ 0 / β ≤ θ theorem after tonight's seven new Bridge files.
- [x] L12 **the terminal assembly (Tom, 2026-10-25 ~01:20: "so update live proof and prove RH"; Sonnet, 2.5 min; 9
      declarations, no sorry, standard axioms, compiled by the parent; commit `89ab47f47`; in `All.lean`).** Done as specified,
      with one deviation: `QΞ`, `zerosΞ`, `visible_on_line_of_κ` take a `SymmetricLevelTower` (which already has
      `visible_on_line`), so the file restates them for a bare function `f` (`QΞf`, `zerosΞf`, `visible_on_line_of_κf`, equal to
      the originals by `rfl` when `T.Ξ k = f`); `PreTower` has every tower field but `visible_on_line`, plus `entire` (the
      `analytic` field gives differentiability only on `U`) and `nonzero`, and `PreTower.partner`; `0 ≤ H k` is not needed (a
      negative height makes the statement vacuous). **`riemannHypothesis_of_kappaOne (P : PreTower) (hκ : ∀ k, KappaOne P k) :
      RiemannHypothesis := riemannHypothesis_of_symmetricLevels (toTower_of_kappa P hκ)`.** No concrete `PreTower` exists in the
      tree (`symmetricLevelTower_exists` is the sorry; `photonLevels` are `PhotonLevel`s), so none was faked. Original brief: `Bridge/KappaRH.lean`:
      `PreTower` (a `SymmetricLevelTower` without its `visible_on_line` field, plus entire/nonzero), `KappaOne P k` (the exact
      hypotheses of `visible_on_line_of_κ` at height `H k`: boundary zero-free, simple zeros, zeros inside the strip, a
      resolving span with ghost functional, **no negative plane of the ghosted finite-height window form**),
      `visible_on_line_of_kappaOne`, `toTower_of_kappa`, and **`riemannHypothesis_of_kappaOne (P) (∀ k, KappaOne P k) : RiemannHypothesis`**
      through `SymmetricLevels.riemannHypothesis_of_symmetricLevels`. The statement in words: **RH follows from "at every
      level the level's own finite-height window form, ghost removed, has at most one negative square on a resolving span."**
      Not a new spine: it removes the `visible_on_line` field from the existing symmetric-level chain and replaces it by the
      finite κ condition that tonight's L3/L10 proved sufficient. Its two inputs are the `PreTower` data (the symmetrised
      renormalised photon levels; `symmetricLevelTower_exists` is the tree's sorry for it) and `KappaOne` at every level: per
      level a Gram-signature check, for all levels RH. **I cannot prove RH; this file states exactly what would.**
- [–] L7 the Sage search for `v` **stopped on Tom's word** (~23:00: "you're fucking around with Sage and pencils, we've done
      that, put it in Lean and test"); its Krein–Langer framing is carried by L8 in Lean.
- [ ] K2′ **the corrected Gram candidate (2026-10-24 ~22:05; Tom: "nothing to stitch and close").** `pontryagin_index` F used
      the Hecke orbit of `P_η` at frequency `log n`; `level_explicit` E added the dual orbit at `log n ≥ log N`, outside every
      window, so it was identically zero. `level_explicit` B shows the dual side enters the explicit formula at the
      frequencies `log(m/N₀)`, m > N₀, which ARE inside a window of support `(log N)/2` for `N₀ ≤ m ≤ N₀ e^{R}`. Test running
      (`research/sage_2026-10-24/gram_dual/`, cached data only): `v_g = Σ_{n<N} A_g(log n) n^{−1/2} B(n)P_η + σ Σ_{N₀≤m} A_g(log(m/N₀))
      (m/N₀)^{−1/2} B(m) W P_η`, its Eichler and pencil Grams against `Q_η` (and the photon version against `Q_{Z₀}`), with the
      wrong-frequency control. **Result (2026-10-24 20:00 EDT; `research/sage_2026-10-24/gram_dual/tables.md`, `RESULTS.md`; 31 s single-threaded on cached
data): negative, the Gram route is closed for the dual as well.** At p = 5003 and 20021, both spans, Eichler and pencil
(q = 2, 3) metrics: the distance of the bilinear Gram with the dual orbit at `log(m/N₀)` to `Q_η` is 0.88–1.00 (best fit at
σ ≈ 0.001, i.e. the dual part is fitted away), to `Arch_108` 0.98–1.00, while the direct part alone matches `−Comb_η` at
0.28–0.30 (Eichler) / 0.47–0.56 (pencil) exactly as `pontryagin_index` F did; the dual part is 100–900 times the norm of the
direct part and indefinite (inertias (3,0,3), (8,0,8), (10,0,6)); the frequency `log(m/N)` instead of `log(m/N₀)`, the
`P_η̄` variant and the `W P_η` variant agree; the wrong-frequency control reproduces `pontryagin_index` F (A = 0) and the
random-phase control is no worse than the true phases. The photon version against `Q_{Z₀}` behaves the same. The literal
(non-bilinear) Gram with a dual part is not computable from the cache (needs `G(m m')` for `m, m' ≥ 186`). So the
Fricke-dual orbit is the archimedean carrier in the level's *explicit formula* (as a log-derivative, §7.12.10) but not in
Gram form: no vectors in the Brandt module with the Eichler or pencil metric reproduce the window form's archimedean
term. K2 stays closed; the pencil Π₁ space and the window form's Π₁ structure share index and ghost and nothing else
measurable. **Agent's final report adds (RESULTS.md):** `W P_η = phase·P_η̄` exactly (phase 1 at 5003, ω at 20021) and
`⟪P_η, B(m)WP_η⟫ = D(m)` to 1.4e−14; the `A_ii` weights are supported on `|t| < log N`, not `(log N)/2`, so the brief's dual
range was a truncation (the full range `m < N₀N` was also run, cache-cut); one positive signal: in the bilinear forms the
dual orbit does carry a near-mirror direction (lowest eigenvector of the best-fit photon form has mirror cosine
0.98–0.99 against 0.84–0.88 for the control; for `P₀` 0.95–0.98 with the right sign) but with 3–10 negative directions and
`d` vs `Q_{Z₀}` 0.42–0.96; the true (non-bilinear) Gram with a dual part is computable from the cache only for Eichler at
5003 with `m ≤ 86` (0.822 / 0.870), and no pencil Gram with a dual part is computable without regenerating the Brandt
θ-data beyond NMAX; `pontryagin_index` F's literal distances span 0.43–1.00 (the 0.95–1.00 quoted above was the P₀/Peta
literal rows only). Two departures of the candidate from the explicit formula, flagged by the agent and being rerun:
the formula weights the dual by the log-derivative coefficients `c̃_D` with `(m/N₀)^{−3/2}` at centre ½, while the
candidate carried `D(m)` itself with `(m/N₀)^{−1/2}`. **Rerun with the log-derivative weights (`gram_dual/RESULTS.md` §F,
36 s): still negative.** Direct part now exactly `½Comb_η` (c_S = Λ_η on the window to 1.2e−15). P_η's exact `c̃_D` is not
computable from the cache (the expansion by number of factors `m/m₀` does not converge: order sums reach 10⁷²); the
one-factor term, two orders, and a binned all-orders sum were run. Where computable, `d(Q_η)` = 0.983–1.000 at σ = ±1 and
0.858–0.994 at the best σ, at most 0.041 below the direct part alone; `d(Arch_108) ≥ 0.957`; mirror cosine of the
best-fit lowest eigenvector 0.04–0.24. For `P₀` against `Q_{Z₀}` (exact): best d 0.435–0.836, the dual moving it ≤ 0.03,
3–10 negative directions. For the photon (exact): best d 0.770 / 0.380 / 0.931 / 0.879 (thesis 5003 / thesis 20021 /
cosine 5003 / cosine 20021) at large σ (−30 to −1000); the thesis-20021 fit is the only case anywhere with a single
negative direction, (5, 0, 1), mirror cosine 0.995, `d(−Pole) = 0.162`, and still `d = 0.38` from `Q_{Z₀}`. Verdict
unchanged: the dual orbit, with either weighting, is not the archimedean carrier in Gram form.

**Not on the list, on purpose:** the ½ chain's leaves, `WindowBound`, the tower-existence sorries (RH restated; §7.3).

### 7.11 If RH were true: how the pieces fit (Tom's question, 2026-10-24 late)

Assume RH, for ζ and for the cubic `L(η)`. Then every open input written today is true at once, and the pieces read as one
object seen from different sides. The object is the family of Brandt levels with its CM rows: at level `p` the Hecke
matrices on the supersingular cells, the Eichler metric, the photon line, the η-twisted CM vector, its Fricke dual, and
the Γ-factor of the Mellin side.

* **The photon line carries ζ.** Per prime the Eisenstein factor of the Brandt pencil is the local factor of `ζ(s)ζ(s−1)`
  (exact); over all primes the photon line of the Hecke operator series is `ζ(s)ζ(s−1)` on `Re s > 2` (proved); the Ward
  counterterm, equivalently the photon renormalization of the levels, turns the pole at 1 into a zero (proved) and the
  renormalized tower lands on `L(η₀) = ζ·L(χ₋₃)` (proved). Under RH the Ward-renormalized Grassmann product converges to
  `1/ζ` locally uniformly on `Re s > ½` (Corner: this is equivalent to RH), and the photon levels are eventually zero-free
  on every compact of the strip (`photonLevels_strip_zeroFree_iff`). The icosian ring is the same photon line over `ℚ(√5)`.
* **The cusp side carries the Hecke family.** Deligne (proved from Ramanujan at the primes, for every index, in the tower)
  puts every local cusp factor's zeros on the local circle; Gross–Waldspurger positivity makes the CM vector's spectral
  weights nonnegative with one root number (measured exactly at 167/197). Under RH for the weight-2 family, the full
  determinant over all primes `∏_f L(f,s)^{−1}` is zero-free right of the weight-2 line; this is GRH for the level's forms,
  a statement the Brandt chain does not need.
* **The CM row is `L(η)` on the window.** Deuring's window is exact (`G_η(n) = 6a_η(n)` for every `n < p/|D|`); the dual
  vanishes there; so the level's completed function is the forward smoothed sum up to `e^{−c√p}`, and `F_p → L(η)` locally
  uniformly on `Re s > ½` (proved). Under RH for `L(η)`: inside the front the level's zeros sit at `½ + iγ_η` (measured to
  1e−7), the forward levels are eventually zero-free on every compact right of ½ (`brandt_rows_zeroFree_iff`, proved as an
  equivalence), the reflected pair `|Λ_S(1 − s̄)|/|Λ_S(s)|` is dominated right of ½ inside the front (measured: the
  Phragmén–Lindelöf equivalence), and the non-self-dual Fricke pair is Hermite–Biehler across the level's own line
  (measured exactly: ratio 1 on `Re s = 1`, zeros left of it).
* **The Weil form on the window is nonnegative.** Under RH for `L(η)`, Weil's criterion gives `W_η(g ⋆ g̃) ≥ 0` for every
  test `g`; for `g` supported in `|u| < log N` the prime comb is the Brandt row's von Mangoldt coefficients exactly
  (`brandt_primeTerm_window`, proved), the archimedean side is `L(η)`'s Γ-factor whose weight is the Riemann–Siegel phase
  velocity (proved for ζ's factor), the far band is paid by the kernel beyond `τ₀` (proved), and the near band, which has
  no pole to pay it for a nonprincipal η, is positive because RH says so (measured: receipts 142, 210). The Lee–Yang
  partition has no odd part (`h ≡ 0`, proved) and the parity sectors are both positive (the two named inputs of
  `WeilParity`); the Grassmann/Möbius side is the Dirichlet inverse `a'` that enters the comb.
* **The archimedean place is one Γ-factor.** Its modulus is the throat measure, its phase the Riemann–Siegel θ, its
  log-derivative the Weil weight (proved); the dilation flow is unitary exactly on `Re s = ½` (proved); the Jacobi tower of
  the throat converges to the throat coefficient (open, classical). Under RH the smooth zero density `θ′/π` accounts for all
  zeros up to the bounded `S(T)`.
* **The collective of levels factors.** `∫ C_j(1 + 2ix) j^{y−1} dj = |Λ_b(½ + y + ix)|²` (proved); under RH no moment with
  `0 < y < ½` vanishes (equivalent to RH, proved as an equivalence).

**What RH would make true, and what it would not supply.** Every statement above that is marked "equivalent" or "measured"
becomes a theorem if RH holds; that is why they are all consistent with every measurement at three levels and why no
measurement today contradicted anything. What RH does *not* supply is a derivation of any one of them from the structure
that is uniform in the level: positivity and log-concavity of `θ_S^c` (holds at every level), the exact window, the exact
Fricke pair, Deligne at every index, the uniform coefficient bounds, the Eichler self-adjointness. The thesis's ledger
records the two theorems that block the naive routes: a finite spectrum cannot converge to Ξ, and the level tower's cusp
side is zero-free by construction with ζ sitting in the photon channel at every level. So, if RH is true, the proof is a
theorem about the *family* of levels at once, of this shape: a level-uniform inequality (a sieve, a positivity, a
Hermite–Biehler domination across `½`) for the forward object inside the front, proved from the uniform structure, and
transported to `L(η)` by the pinning and Hurwitz theorems that are already in place. Which inequality, and from which
uniform structure, is the open mathematics. Nothing in the tree decides it; nothing in the tree contradicts it.

**The stitch (Tom, 2026-10-24 late: "new math comes from stitching them together if they are all true at the same signal").**
The pieces now see the same signal exactly: the row's von Mangoldt coefficients are `L(η)`'s on the window
(`brandt_primeTerm_window`), the level is the forward sum up to `e^{−c√p}`, the cross pairings vanish. The free stitches are
the proved equivalences. A stitch that is not free must use two simultaneous truths to force a third, uniformly in the level.
Two candidates: (1) **the joint Weil window form over the row family** — the trivial row has the pole, the η rows have none,
the rows are coupled by character orthogonality: does the trivial row's pole pay the η rows' near-band deficit in the
joint form? Not a restatement, since the η form alone has no payer. **Measured (`research/sage_2026-10-24/joint_weil/
RESULTS.md`, N = 46, 185, 463, two bases, two band splits): no.** Exact inputs: the rows' von Mangoldt coefficients equal
`Λ_η` (η rows) and `Λ_{ζ_K}` plus the two local factors (trivial row) for every `n ≤ N`, first mismatch at `N + 1`; both
rows have conductor 108 and `Γ_ℂ` (Dokchitser residuals 1.6e−17, 3.6e−17; the η row is the weight-1 newform
`108.1.d.a = η(6z)η(18z)`); kernel `k₁₀₈(τ) = 2 Re ψ(½ + iτ) + log(108/4π²)`, root 0.678; explicit formula checked to
7e−12. (Correction to the brief: the sum of the three row forms is the Weil form of `ζ_H·P·R`, `H = ℚ(ω, ∛2)`,
`ζ_H = ζ_K·L(η)²`, one simple pole; it is not 3× the CM-cell-diagonal form, which is indefinite against it.) Results: every
full form is PSD (as RH says); the trivial row's pole grows like `√N` (9.7, 17.4, 25.5 on the span) but is **nearly orthogonal
to the η near-band deficit** (−0.010, −0.19, −0.18): adding the pole moves `λ_min` of the η near block from −0.0205 to
−0.0204, −0.387 to −0.351, −0.359 to −0.340. The joint near block is paid only at N = 46 on the 6-function span in the
collapsed split (and there the roles are reversed: the pole pays the trivial row's own comb near τ = 0 and the η rows cover
the trivial row's remaining deficit); at N = 185, 463 it is **unpayable by any multiple of the pole** (negative on directions
orthogonal to `M₀`), deficit −0.18, −0.45 (thesis span), −0.20, −0.69 (cosine span), growing with N; the far band's minimum
on the lowest directions is 3.5e−6, 3.7e−9, 9.8e−12 and supplies nothing there. **Reading: the full form stays positive only
through the far band; this is the thesis's ζ wall (proof.md 9010, "NO band split with separately-nonneg pieces can close
∀g") at degree 6.** Stitch (1) is closed as a negative, recorded. **Lean correction from the same run:** `WindowPositive`
applied `weilOf` to `conv g g`, whose support is twice `g`'s, so the comb reached `n < N²`; the statement now takes `g`
supported in `|u| < (log N)/2` (`brandt_primeTerm_window` and `L_ne_zero_of_windows` unaffected, re-proved). (2) Hermite–Biehler across
the level's line (exact, `|L(η, 2−s)| ≲ (p/4π²)^{σ−1}|L(η,s)|` inside the front) combined with the pinning of the zeros to
`½ + iγ`: by itself weaker than convexity; the question is whether it constrains the growth of the front in `p`.

### 7.12 The night of 2026-10-24, written in full (Tom: "update the live proof please don't compress")

This section is the uncompressed record of what was found between the evening synthesis (§7.5, §7.9) and the end of the
night, in the order it happened, with every number and every file. §8 carries the same items in register form; this is
the narrative, kept long on purpose so that a session starting cold does not have to rebuild it from transcripts again.

**7.12.1 Why the map was wrong, and the fix.** Tom: "how is this not in the live proof"; "you don't have the context."
Every version of this file up to commit `5534cc273` was generated from the Lean theorems that concluded RH or ζ ≠ 0 and
from their import graphs. That procedure records what succeeded. It does not record a route that was tried and refuted,
a numerical test and its number, a certificate that holds only on unproved inputs, or a correction made the next day.
Thirteen Bridge modules had never been named in the map because no RH-concluding theorem imported them. The Oct 19 gap
note (`thesis_final/16_riemann_hypothesis/OPENAI_QUASI_RH_GAP_2026-10-19.md`, 726 lines, §§1–4u) had been called "stale"
in §0 although it is the primary record of the Oct 19–20 Bridge work. The consequence, visible in the transcripts, is
that later sessions re-proposed routes already ruled out (the 31/36 lowering, the pentagonal amplification, the
Mellin–Parseval self-convolution, the HB domination of this evening). The fix is structural: §8 is the dated register
of negatives, tests, conditional certificates and corrections; §6 rule 6 requires every such item to be entered the day
it happens with a pointer to its record; §0 says to read §8 before proposing a route. The recovery of what had already
been lost was done by an Opus agent over the three Oct 19–24 session transcripts (`e2f0d14e` 20.9 MB, `73ff28ee` 41.7 MB,
`dd43365a` 27.1 MB): 230 dated items, 452 of Tom's messages verbatim, 34 items that existed only in transcripts, written
to `research/notes/2026-10-24_transcript_register_oct19-24.md` (769 lines). The present author's memory file
(`carry-the-work-one-tree`) now carries the rule as well.

**7.12.2 The thirteen modules, read in full.** `CMStripLevel` (460 lines) is the `StripLevel` structure itself: the theta
function `θ_a(t) = Σ a(n) e^{−2πnt/√q}`, the split Mellin completed function `Λ(s) = ∫_1^∞ θ_S t^{s−1} − ∫_1^∞ θ_D t^{1−s}`,
its entireness from the exponential decay of both thetas, the Fricke field `θ_S(1/y) = −y² θ_D(y)`, the normalised
evolution `F(s) = Λ(s)/((√q/2π)^s Γ(s))/c`, `F` analytic on `Re s > 0`, and `F = c⁻¹ · LSeries` for `Re s > 5/2`. It is
imported by `CMStrip` and `BrandtProbe`, so the whole forward route of §7.9 stands on it. Its scope note matters: for the
trivial character `D = S` on the window, the dual term carries `p^{1−σ}` and blows up on `σ < 1`, so the trivial-row
levels do not reach ζ; that is why ζ's forward route is the photon-renormalised tower. `DualCancel` (192) is finite
abelian-group algebra on the class group: a CM vector whose dual correlation `B(g) = Σ_x c̄(x) c(−(x+g))` is odd has
`Σ_x c(x) χ(x) = 0` for every real character χ, including the trivial one, so its main coefficient has no weight on ζ_K
or any real-character L-function; complex characters with `ψ² ≠ 1` cancel exactly (`B ≡ 0`, `S = |G| Σ ψ(g) R(g)`),
which is the cubic ring-class case measured exactly at p = 5003, 20021, 50021. Imported by `PhotonSector`. This is the
theorem behind the split between the L(η) route and the ζ route: ζ cannot come from a dual-cancelled CM vector and must
come from the photon. `PhotonTargetEta0` (578), `PhotonLevelBound` (224), `PhotonFrontAny` (171) are the ζ tower's front:
the `ℤ[ω]` lattice theta at `Q = 3` with `b(n) = r(n)/6` is a `PhotonTarget` whose L-function is OpenAI's
`L(η₀) = ζ·L(χ₋₃)` (`photonTarget_eta0_L`, via `Λ_b(s) = (1/6)(2/√3)^{−s} Λ_{η₀}(s)` from OpenAI's `h_feq`); the exact
identity `R(s) − L_b(s) = (Δ(s)/6 − λ^{−s}E(s) − λ^{s−2}E(2−s))/(X^s Γ(s))` gives the strong front
`‖R − L_b‖ ≤ ‖1/Γ‖·(window tail/6 + 2(q/Q)·K·e^{−√(q/Q)/X})` and `photon_zero_pinned`; `PhotonFrontAny` removes the scale
hypothesis `1 ≤ scale Q` (false for `Q = 3`, `scale 3 ≈ 0.28`) and pins every zero of a renormalised photon level to a zero
of OpenAI's `LFunction η₀`. Imported by `PrincipalPhoton`, `PhotonLevelCM`, `PhotonLevelSignal`, `ConnectPhoton`.
`LowContour` (360): OpenAI's local factor times `(1 − R)` is `residualClosed` in closed form; `coordR_bound_sharp` shows
their `R` bound `‖R‖ ≤ Q^{−211/200}` fails below `z.re = 27/80` at `x.re = 101/200` for any unimodular phase;
`residualClosed_low_bound` meets OpenAI's per-prime bound down to `z.re ≥ 7/40`; `unramifiedProduct_eq_mul` splits
OpenAI's product into residual times motive product on their region, and `unramifiedProduct_continues_low_z` continues it
to `Re z > 7/40` given the named Prop `MotiveContinuation` (Hecke's theorem for `L(λ̄η⁶, 6x + 6z − 4)`, not formalised).
Imported by `DescentBGlobal`, `HalfEuler`. `LowPhotonCauchy` (85): OpenAI's low Cauchy–Schwarz step with
`GramPhotonSplit.norm_inner_le_split` in place of Cauchy–Schwarz, `lowSeparatedIntegrand_photon_cauchy`, sorry-free (an
earlier line of this file said "1 sorry"; it had counted the word "sorry-free" in the docstring). Imported by
`LowPhotonBound`, `ProbeBraid`, `LowPhotonTime`. `DeBruijnLadder` (65): OpenAI's `zeta_nonzero` plus the functional
equation puts every nontrivial zero in `|Re ρ − ½| ≤ 3/8`, the input of the thesis's `LambdaWeld.lambda_le_of_zeros_near_line`
in the Lean 4.28 tree, and the ladder `θ ↦ (θ − ½)²/2` (7/8 ↦ 9/128, 5/6 ↦ 1/18, 3/4 ↦ 1/32, ½ ↦ 0). Imported by `HalfFill`.
`HalfLinesBeta` (49), `HalfLinesEuler` (404), `HalfLinesRows` (286), `HalfLinesSelected` (539): OpenAI's own bounds renamed
`_line` and re-proved on `Re x ≥ ½` with the margin carried by the tail `FirstTail`; `betaLine = max β (51/100)` for the
energy certificate, imported by the ~60 `HalfLinesEnergy` modules; the other three imported by `TupleBound`,
`SourceTransport`, `WGrowth`. No new mathematics; they scaffold the ½ chain whose 19 leaves were refuted (7.12.4).
`Constant232` (75, no header): OpenAI's `unramifiedClosed_open_region_bound` restated at `41999/48000` with constant
`232·Q^{−17/10}`; imported by nothing. **None of the thirteen contains the √5 / pentagonal / projection work.** In the
Bridge that strand is `FifthFrequency`, `Chirality`, `Boundary0874`, `GoldenEndpoint`, `GoldenPhase`, `FieldWall`, and the
golden ladder `TailEventually.TailGolden` / `PhotonLevelsRH.riemannHypothesis_of_photonLevels_golden` (box heights `φⁿ`
suffice by nesting: a bookkeeping use of φ).

**7.12.3 FieldWall, exactly.** The file imports only real arithmetic, `linarith` and `norm_num`. Its theorem
`theta_gain_wall`: hold OpenAI's low-side constraints fixed, the low bound `1 − z₀·h + b/12 + P + Pm ≤ σ₀`, the `M − 1`
penalty `(l_x + l_y − 1)/2 ≤ P`, the row-norm loss `(1 + 3ℓ − 2(l_x + l_y))/8 ≤ Pm`, with `l_y = l_x + b`,
`h = 1 + ℓ − l_x`; then for every `0 ≤ z₀ ≤ 1/6`, `σ₀ ≥ 1 − 5z₀/6`. ℚ(ζ₅) enters only through `z₀`: OpenAI's gain
`z₀ = 1/6` is the pole of `ζ_F(6z)` from the weight `q_a^{−6z}` of the sextic index, the 6 being the number of roots of
unity in ℚ(√−3); over a field with `n` roots of unity the same weight gives `z₀ = 1/n`; ℚ(ζ₅) has ten, so `golden_only`
is the wall at `z₀ = 1/10`: **11/12**. The table: ℚ(√−3) 6 roots 1/6 → 31/36; ℚ(ζ₈) 8 roots 1/8 → 43/48; ℚ(ζ₅) 10 roots
1/10 → 11/12; ℚ(ζ₁₂₀) (√2, √3, √5 together) 120 roots 1/120 → 143/144. So on OpenAI's probe the golden field alone is
strictly worse than the hexagonal one and combining fields drives the wall toward 1; the hexagonal field wins because
six is the smallest number of roots of unity carrying a cubic character. Its own caveat: the Gram cost `b/12`, the
penalty and the row-norm loss are sextic-derived and held fixed. **Then the register showed the file is stale** (7.12.4):
its penalty `(M − 1)/2` was retracted on 10-21 for `(M + ℓ − 1)/2`, so all four numbers are under-estimates. The ordering
by `z₀ = 1/n` survives (`theta_gain_wall` is monotone in `z₀`). Together with `FifthFrequency.gauss_fifth_frequency`
(the pentagonal step as amplification slope fails on `gcd(5, 6) = 1`) this is two independent kills of the pentagonal
idea *in OpenAI's shape*: as theta gain it loses on `1/10 < 1/6`, as amplification it loses on the residual sextic phase.
If the quasicrystal enters at all it must enter as a different object, not as residue symbols over ℚ(ζ₅).

**7.12.4 What the transcript register recovered (`research/notes/2026-10-24_transcript_register_oct19-24.md`).**
(i) **The 31/36 wall was retracted on 2026-10-21** and this file still carried it in three places until tonight. The
long-row penalty with active marks is `(M + ℓ − 1)/2`, not `(M − 1)/2`: `GeneralRowNorm.long_dual_breaks_row_norm` (once
`M + ℓ > 1` a dyad meeting every hypothesis has exponent at least `M + (M + ℓ − 1)`), and `thirtyone_design_penalty`
(the 31/36 design sits at 37/36). The low-side wall is **13/15**. The exact LP of OpenAI's full Part II system
(`full_lp.sage`, PPL, ℚ certificate) tops out at θ* ≈ 0.8749571 with every length free (gain 4.3·10⁻⁵ over 7/8),
≈ 0.8749755 with the slot kept at 1/6; so the landed 41999/48000 spends OpenAI's 49/440640 slack and is all that method
will ever give. `Ceiling`, `TeethFit`, `TeethContour`, `FieldWall` still carry the stale penalty and/or the marked loss
`(1 + ℓ − 2M)/8`; their walls 3/4, 29/40, 2455/3328, 31/36, 43/48, 11/12, 143/144 are under-estimates; the fix was
proposed 10-21 00:32 and never made; only `PhotonGainTest` imports them. (ii) **The ½ chain is dead as built**: the
generated chain `riemannHypothesis_half_motive` went 31 → 19 → 18 leaves; 17 are refuted in Lean (`HalfEulerWalls` with
explicit witnesses, e.g. `Q = 10⁴, A = −1, η = 0` gives `‖U − 1‖ ≥ 1/4` against a bound of ≈ 0.024; `MarginWalls` for the
nine source margins and two Gram powers) and the 18th is false by exact arithmetic; the cause is that the generator kept
OpenAI's fixed geometry (`17/48`, `499/4000`, `5747/12000`, `d = 13/16`) tuned to 41999/48000 ("I built the wrong
object"; the correct build is a per-θ re-solved geometry). Separately `principalSlot_add_one_eq`: `(1 − R)` cancels but
`B·R` survives, `|slot + 1| ≈ Q^{3 − 5 Re s}`, so OpenAI's slot replacement stops decaying below `Re s = 3/5`. (iii) Three
thesis axioms prove `False` (`GraphRH.deligne_bound`, `GramPoints.gramPoint_exists_unique`, `LeeYang.lee_yang_circle_theorem`),
so `riemann_hypothesis_via_gram` is vacuous; the exceptional Gram block is not a photon Gram (indefinite kernel). (iv) Never
run: the Davenport–Heilbronn controls proposed 10-20 16:34 and 10-22 22:30 (a function with off-line zeros to test whether
the light-up instrument detects them). (v) The register says the close-pair refinement of 10-20 20:36 has no verdict; it
does (7.12.5).

**7.12.5 The data Tom was pointing at: the collided pairs (`research/side_sessions/local_5eddc4d7…/prolate_gate127/PHOTON_RESULTS.md`
l.100–119, 2026-10-20).** The per-level certificate of the symmetric photon level `Ξ_p` counts sign changes on the line
against zeros in the box `[−½, 3/2] × [0.3, 20]` by the argument principle: p = 5003: 12 on the line, 16 in the box, 4
unaccounted; p = 20021: 14/16, 2 unaccounted; **p = 50021: 16/16, every zero identified** as a Ward zero of the local
factor E at 3 (1.14, 4.54, 6.85, 10.25, 12.56, 15.96, 18.33; predicted 1.16, 4.56, 6.88, 10.27, 12.60, 15.99, 18.32), of E at
2 (2.22, 6.75, 11.28, 15.81; predicted 2.27, 6.80, 11.33, 15.86), of L(χ₋₃) (8.03, 11.23, 15.67, 18.23) or of ζ (14.09).
The unaccounted zeros at the lower levels sit exactly at close pairs where a zero of E nearly coincides with a zero of L:
11.23/11.28 (0.05 apart) and 15.67/15.81 (0.14 apart). The refinement (line step 0.004 plus local argument-principle
boxes): at p = 5003 on t ∈ [11.0, 11.5] there are 2 zeros in the box and 0 on the line, so the pair L(χ₋₃) 11.25 / E₂
11.33 **has collided and sits off the line**, above that level's front at 5.2; at p = 20021 that pair is back on the line
(11.248, 11.332) while on t ∈ [15.5, 16.1] there are 3 zeros in the box and 1 on the line (16.008, E₃), so the pair
L(χ₋₃) 15.70 / E₂ 15.86 is off the line, above the front at 10.5; at p = 50021 both pairs are on the line. Reading: the
off-line zeros of finite levels are collided close pairs, a global L zero next to a local Ward zero, above the level's
front; as p grows the error shrinks and the pair separates back onto the line. By Hurwitz (`hurwitz_ne_zero_local`) a
level zero inside `Re s > ½` can leave the open half-plane only through the line or to infinite height; these pairs take
the first exit. This is the exact content of Tom's "zeros moving to ½" and of the Oct 21 observation that the levels
"can't fake a failure of the wall": collisions happen above the front where `hidden_zero_le` hides them, so the measured
flat wall is a faithful test of L(η₀) itself. What it is not: a mechanism. An off-line zero of L(η₀) would keep a level
zero next to it at every late level (pinning), so "every off-line level zero eventually exits" is equivalent to L(η₀)
zero-free right of ½.

**7.12.6 The one formulation in the record that is not a restatement: the conserved index κ = 1.** Found in the Oct 21
transcript (73ff28ee, 04:33–04:47Z); discussed, never built, never tested. Tom's words that night: "Its the photon.. it
perfectly colour balanced"; "yes like 2d navier stokes"; "You can't fold a prime number... but if you squeeze it's always
on the 1/2"; "yep down to its fiber". The formulation, written out. Weil's explicit formula for an L-function with
completed function Λ, for an even test function g with Fourier transform h: `Σ_ρ h(γ_ρ) = [pole terms] + arch(g) − comb(g)`,
where `comb(g) = 2 Σ_n Λ_L(n) n^{−1/2} A_g(log n)` and `arch(g) = (1/π) ∫ ĝ² k_L` with `k_L` the Γ-factor kernel. Define
the pole-free form `Q_L(g) := arch(g) − comb(g)`. For `g = φ ⋆ φ̃`, `h = |φ̂|²`, so under GRH for L the right-hand side is
`Σ_{γ real} |φ̂(γ)|² − [pole squares]`: a sum of positive squares minus, for ζ, the one square `|φ̂(i/2)|² + |φ̂(−i/2)|²`
of the pole (the pole is the zero at `γ = ±i/2` of the centred variable, entering with the opposite sign). Hence, as a
Hermitian form on any finite span of window test functions, `Q_ζ` has **at most one negative eigenvalue** (exactly one
once the span is rich enough), and the pole-free rows `Q_η`, `Q_η̄` have **none**. Conversely an off-line zero pair
`γ, γ̄` contributes `φ̂(γ)φ̂(γ̄)* + c.c.`, an indefinite rank-2 piece, which on a suitable span raises the count. So:
**RH ⟺ for every finite span of window test functions, `κ(Q_ζ | span) = 1`**, where κ is the number of negative
eigenvalues; and GRH for L(η) ⟺ `κ(Q_η | span) = 0`. This is Weil's criterion in Pontryagin-space form (the thesis's
"one ghost, pole-paid"; Pontryagin's theorem: a self-adjoint operator on Π_κ has at most κ pairs of non-real eigenvalues,
and the pole takes the one slot). Tom's reading: κ is an integer, so as the window grows it can change only where the form
on the span degenerates, "a zero-energy resonance"; the statement to prove is that κ = 1 is conserved, the way the
vanishing vortex-stretching term conserves enstrophy in 2D Navier–Stokes. The thesis measured the smallest positive
eigenvalue of such forms falling from 8·10⁻⁸ to 3·10⁻²⁴ as windows widened, never crossing; that fall is expected (test
functions whose transform nearly vanishes at every zero up to the window height exist), so the margins are not evidence
either way. **Why this is different from the four restatements of this evening** (window bound, level zero-freeness, HB
domination, pole payment). Those each restate the zero statement for the limit. κ is a property of a finite matrix, and
the Bridge already has a *finite-level, proved* Pontryagin space with the same ghost: `WilsonPencil` shows the Hecke
pencil metric on the Brandt module at a prime `q` is positive on the cusp space (Ramanujan, Deligne: `λ² ≤ 4q`) and
negative on the photon alone (`λ = q + 1 > 2√q`), inertia `(H − 1, 0, 1)`, with "photon = indefinite direction" proved,
not measured. A Gram matrix of vectors in a Pontryagin space Π₁ has at most one negative square (Sylvester). **Therefore:
if the pole-free Weil form `Q_ζ` restricted to a window span were the pencil-Gram matrix of vectors `v_g` in the
level's Brandt module, `κ(Q_ζ | span) ≤ 1` would follow at every window from Deligne, with no reference to the zeros.**
That would be a mechanism carrying a proved per-level fact (local RH at each prime, GraphRH) to a global invariant that
is RH, which is exactly the passage the Oct 20 hard look named as missing. The obstacle is known and is Tom's own W1
(bit 12, proof.md 25870): the level aspect carries the prime comb (the Brandt row supplies `Λ_η(n)` exactly on the window
by `Window.inverse_window` locality) but not the archimedean term; so `v_g` would need a weight/archimedean component,
which is where `Throat` (the measure `1/√cosh`, positive definite, spectral side `(2π)^{−3/2}|Γ(¼ + it/2)|²`) and
`JacobiTower` (`b_n = √(n(n − ½))`, exact to n ≤ 59) sit. The honest risk: the near-band negativity of the archimedean
kernel (the thesis's wall: `k(τ) < 0` on `(0, τ₀)`, `τ₀ = 6.2898`) must come out as the ghost's contribution in the Gram
picture, and nothing yet says it does. **The test launched tonight** (`research/sage_2026-10-24/pontryagin_index/`, Opus,
running): (A) the full spectrum and inertia of `Q_ζ` (pole removed) on the thesis (6-dim) and cosine (16-dim) spans at
N = 46, 185, 463, with the most negative eigenvector's overlap with the mirror mode; expected κ = 1; (B) the same for `Q_η`,
`Q_η̄`, `Q_η + Q_η̄`, expected 0; (C) `Q_ζ + Q_η + Q_η̄` (the ζ_H form, pole removed), expected 1; (D) stability of κ under
truncating the comb at the window (what the level supplies) versus n ≤ 20000, and κ along a growing nested basis; (E) the
pencil-metric inertia on `BrandtModule(p)` at q = 2, 3 for p = 167, 5003, 20021, expected `(H − 1, 0, 1)`; (F) the direct
Gram comparison: `v_g := Σ_{n<N} A_g(log n) n^{−1/2} B(n) P` with `P` the photon and with `P_η`, their pencil Gram against
`Q_ζ`, `Q_η` (relative Frobenius distance after scalar fit; inertia agreement). If (A)–(C) come out as expected the
Pontryagin form is consistent on real windows; if (F) shows any correspondence, the next step is a Lean statement
`Q_ζ = Gram_pencil(v)` on windows as the single named input, replacing the forward route's open input with one that a
finite-level theorem could discharge. If (F) shows nothing, this candidate joins §8 and the forward route's open input
stands as in §7.9.

**Result (landed 2026-10-24 ~18:45; `research/sage_2026-10-24/pontryagin_index/RESULTS.md`, `tables.md`; the two
`.npz` matrix caches over 2 MB are not committed, the scripts regenerate them in the runtimes listed there).**
(A) κ = 1 for `Q_ζ` and for `Q_{Z₀}` (the trivial Brandt row's form, `ζ_K·P·R` with the pole removed) at N = 46, 185, 463
on both spans; `λ₁(Q_{Z₀}) = −8.04, −16.85, −24.26` (thesis span), `−8.25, −17.09, −24.48` (cosine span); `λ₂` resolved
positive, smallest `+2.86·10⁻⁶`, confirmed at 60 digits. The negative eigenvector **is the mirror mode `cosh(w/2)`**
restricted to the window (cosine with its span projection 0.994–0.998 for `Z₀`, ≥ 0.9998 for ζ, ≈ 0.99 for ζ_H), and
`λ₁(Q_ζ)` equals minus the largest pole Rayleigh quotient to 0.1–0.2 %: on these short windows the ζ form is essentially
zero and the one negative square is exactly the pole. (B) κ = 0 for `Q_η`, `Q_η̄` (equal exactly) and their sum everywhere;
at 60 digits `Q_η` is positive definite on the cosine span at all three N, smallest eigenvalue `+2.08·10⁻¹⁵` at N = 463 where
float64 had left it at the noise floor. (C) κ = 1 for ζ_H at every level with `λ₂ ≥ 1.04`. (D, standard windows) truncating
the comb at `n < N` or extending it to 20000 changes nothing (differences 0 to 7·10⁻¹⁵: the test functions never reach
`n ≥ N`); on the nested cosine basis κ(m) = 1 (ζ, Z₀, ζ_H) or 0 (η) for every m = 1..16, never exceeding its RH value.
(D, doubled windows, support `|w| < log N` so the comb reaches `n < N²`) with the complete comb κ stays 1/1/0/1; with the
comb the level supplies (`n < N`) κ is 2–8, growing about one per two added cosines for ζ (1 1 2 2 … 8 8); a comb to 20000
that falls short of N² gives κ = 2–6. **So κ = 1 holds as the window grows exactly when the comb keeps up with the
window**: the level's window `N = p/|D|` is the right size for test functions of support `(log N)/2`, as `WeilWindow`
has it, and not for the doubled support. (E) the pencil metric `4q − T_q²` in the Eichler product has inertia
`(H − 1, 0, 1)` at every p and q = 2, 3, with H = 15, 418, 1669, 4169 at p = 167, 5003, 20021, 50021; the doubled 2×2 form
`(2H − 1, 0, 1)`; exact Sturm agrees at 167 and 5003 (at 20021 the exact attempt overflowed PARI's stack after 21 min 47 s
and a second attempt was stopped at 23 min; numeric only there and at 50021, margins 0.0436 and 0.0056). **(F) negative.**
The literal recipe `v_g = Σ_{n<N} A_g(log n) n^{−1/2} B(n) P`: the inertias agree only for structural reasons (the `P₀`
orbit carries the photon, giving `(M − 1, 0, 1)` like `Q_{Z₀}`; the `P_η` orbit lies in the cusp space, giving positive
definite like `Q_η`), the matrices are far apart (relative Frobenius distance after best scalar fit `d = 0.95–1.00` for
`P₀` vs `Q_{Z₀}`, `0.77–0.95` for `P_η` vs `Q_η`), and with `P` the all-ones vector the Gram is exactly rank one and is
not the pole (`cos(s, M₀) = 0.02–0.82`). The bilinear version (comb with `Λ(n)` replaced by `Pen(P, B(n)P)`) lands
nearest `−Comb_{Z₀}` (`d = 0.15–0.43`) but is indefinite with 2–9 negative directions. **Verdict: the level's Π₁ space and
the window form have the same index, one, and the same ghost (photon ↔ pole, both the single negative direction), but no
measured correspondence between them; the archimedean term is absent on the level side, which is W1 in numbers.** Track
K2 (a Lean Gram statement) is therefore not justified by K1; K3 (the archimedean component of the level vectors) is the
only part of the track that remains open, and it is the same obstacle the Weil-window and joint-form routes met. Caveats
from the run: windows fixed by low zeros (L ≤ 6.1, doubled ≤ 12.3); one or two ζ eigenvalues at N = 185, 463 stay below
the 60-digit floor (≈ 10⁻³⁸) and come out positive at the finer quadrature.

**7.12.7 The pentagonal rows in the joint Weil form (run finished; `research/sage_2026-10-24/pentagonal_rows/RESULTS.md`,
`tables.md`).** Inputs, all checked before use: (a) the golden pair `f₆`, the degree-2 orbit of `Newforms(167, 2)` with
`a₂` a root of `x² + x − 1`, `a₁₆₇ = −1`, used as `L(f, s + ½)` with `Γ_ℂ(s + ½)`, conductor 167, kernel
`2 Re ψ(1 + iτ) + log(167/4π²)` positive everywhere (`k(0) = +0.288`); Dokchitser residuals 2.9·10⁻¹⁷ and 2.6·10⁻¹⁷ with
`ε = −1` (0.63 and 1.28 with `ε = +1`); each embedding has one central zero, `L′(f, 1) = 0.8196…, 1.1167…` matching receipt
141, and 43 zeros in (0, 40]. (b) `ζ_{ℚ(√5)} = ζ·L(χ₅)`, conductor 5, `Γ_ℝ(s)²`, one pole, residual 5.4·10⁻²⁰. (c) the golden
census of receipt 141 (`thesis_final/11_qm_brandt_arithmetic/sage/141_independent_twisted_gas_census`; the
16_riemann_hypothesis receipt 141 is a different script): D = −15, −43, −120, −163, one per rung class φ, φ⁻¹, √5, 2; their
class groups are 2-torsion, so every character is a genus character and the rows are products of Dirichlet L-functions, 8
rows, 4 with poles; genus identities checked against reduced forms for n ≤ 1500; residuals ≤ 2.8·10⁻¹⁷. The explicit
formula with a Gaussian at σ = 0.25, 0.5, 1 against zeros to height 40 agrees for all 13 objects to 1.8·10⁻¹⁵; the base
numbers reproduce `joint_weil` exactly. Brandt pairings: at p = 5003 three of the four census D are split (no supersingular
CM points), only D = −120 is inert; computed at 5003 (D = −120), 5039 (the first prime above 5003 with all four inert),
20021 and 50021 (D = −15, −43); the window identity holds as `S_χ(n) = 2h·a_χ(n)` exactly up to the first integer ≥ p/|D|,
cross pairings vanish on the same window. **Results (split B at τ₀ = 6.2898, joint near-block minimum).** Thesis span,
N = 46 / 185 / 463: base +5.2·10⁻³ / −0.183 / −0.450; + (a) +0.0182 / +3.39 / +2.85; + (b) +5.3·10⁻⁴ / −0.294 / −0.496 (no
pole multiple pays it); + (c) +0.0485 / +8.96 / +11.31; all three +0.0606 / +11.55 / +15.53. Cosine span: base −4.3·10⁻⁸ /
−0.203 / −0.688; + (a) 0 / 0 / −4.1·10⁻⁵; + (b) −3·10⁻⁴ / −0.396 / −0.974; + (c) 0 / −1.9·10⁻⁷ (would need 1.08× the poles
present) / −3.0·10⁻⁵; all three 0 / −1.7·10⁻⁷ (1.05×) / −1.8·10⁻⁵. The N = 463 cosine residuals are negative on directions
orthogonal to `M₀`, so no multiple of the pole can pay them; they are stable when both quadratures are doubled; those
directions carry only 2.4·10⁻⁴ to 5.9·10⁻⁶ of their mass below τ₀, so against their near-band content they are O(1)
negative. In the thesis's hpay split (A) the cosine span is unpayable in every configuration at every N with 5–6 negative
directions. **The poles**: every pole is the same rank-one matrix `2M₀M₀ᵀ`; total pole available on the thesis span is 9.7 /
17.4 / 25.5 for the base, twice that with (b), 5× with (c), 6× with all three (up to 153 at N = 463); **the η deficit alone
is `2NearB_η = −0.0205 / −0.387 / −0.359` and with any number of poles it is still −0.0204 / −0.351 / −0.340: no pole
multiple pays it, at any N, on either span.** Pole-free blocks (η rows plus added rows, thesis span): with (a) +0.138 and
+0.031 at N = 185, 463; with (c) +6.6·10⁻³ and +1.9·10⁻³; all three +0.020 / +2.85 / +1.38; on η's most negative direction
the golden pair contributes +3.78 and +3.35 with no pole, (b) contributes −0.14 and −0.10 because its comb outweighs its
pole there. Caveats from the run: windows are short (L ≤ 6.14) and zeros below height 40 decide every number; "paid on
the thesis span" is a statement about 6 low-frequency functions; much of (a)'s contribution is its shifted Γ-kernel, not
Brandt arithmetic; (c)'s coefficients equal the Brandt CM rows only for n < p/|D|. **Verdict for the slice**: the
pentagonal objects enter the Weil form as more rows with their own positive blocks, not as a payer of the cubic rows'
near band; the icosian photon line makes things worse; Tom's "all true at the same signal" holds in the weak sense that
every row's Weil form is consistent with its own GRH on these spans, and fails in the strong sense that no row pays
another's deficit through a pole.

**7.12.8 The quasicrystal reading** is in bit 13 and `research/notes/2026-10-24_quasicrystal_strand.md`: two quasicrystals
in the thesis (the geometric E₈ → H₄ fold with the exact icosian unit `M_φ`, receipts 65, 214, 215; the arithmetic comma
set whose RH-equivalence is the open constant `C(S) = exp(o(k))`), never joined, neither linked to the Deuring window or
the Fricke dual, no Dyson or Meyer statement, the pentagonal-frustration prediction falsified in proof.md H-261, the 167
jitterbug retracted, no Lean. The working hypothesis of the evening (Deuring window as acceptance window, Fricke dual as
perpendicular side) is not in the thesis and was not asserted.

**7.12.10 The photon's sign, what it means, and the archimedean side (Tom, 2026-10-24 ~19:00: "so what do we do about the
archimedean side.. and are you sure the photon is negative.. so what does that mean"; then "write it down and test, fix
it, we've gone the Mellin").**

*The photon is negative, as a theorem.* On an eigenvector of `T_q` with eigenvalue λ the pencil metric is `4q − λ²`. The
photon has `λ = q + 1`, so its value is `4q − (q + 1)² = −(q − 1)²`, negative at every prime (−1 at q = 2, −4 at q = 3).
Every cusp eigenvalue has `λ² ≤ 4q` (Deligne), and equality would need `λ = 2√q`, impossible for q prime. So the
signature is `(H − 1, 0, 1)` exactly, with the photon the single negative direction, at every level and every prime: this
is `WilsonPencil` (`ramanujan_of_metric`, `photon_metric_indefinite`) and it is what `pontryagin_index` measured at 167,
5003, 20021, 50021.

*On the Weil side the same thing happens, and the run identified the direction.* The pole term of the explicit formula
is `ĝ(i/2) + ĝ(−i/2) = 2∫ g(u) cosh(u/2) du`, the rank-one form `2M₀M₀ᵀ` along `cosh(u/2)`. With the pole removed that
rank-one piece is the single negative square of `Q_ζ`; the measured negative eigenvector overlaps `cosh(w/2)` at ≥ 0.9998
and its eigenvalue equals minus the pole's Rayleigh quotient to 0.2 %. So in both objects the one negative square is the
counting direction: the Eisenstein eigenvalue `q + 1` counts the neighbours of a vertex (`σ₁(q)`), the pole counts the
integers (`Σ_n 1`).

*What it means.* Pontryagin's theorem: a self-adjoint operator on a space with κ negative squares has at most κ pairs of
non-real eigenvalues. With κ = 1 the pole, at `γ = ±i/2` in the centred variable, is that pair. RH is the statement that
nothing else uses the slot: κ stays exactly 1 on every window. For the cubic rows there is no pole, κ = 0, and GRH is
positive-definiteness outright, which is Weil's criterion. The analogy with the level is exact in form: Deligne is
"positive on the cusp space," RH is "positive off the pole." What is missing is a map between the two spaces that carries
the archimedean term; `pontryagin_index` (F) showed the obvious map does not.

*The archimedean side, concretely.* The kernel itself is not the difficulty: it is explicit (`k(τ) = Re ψ(¼ + iτ/2) − log π`
for ζ; `2 Re ψ(½ + iτ) + log(108/4π²)` for L(η) with `Γ_ℂ(s)` and conductor 108), sorry-free in the thesis's `ArchKernel`,
far band proved positive. The difficulty is that the level does not generate it: the Brandt row produces the prime comb
exactly on its window and nothing at the infinite place (W1, proof.md 25870: "a witness whose limit is W needs the
ARCHIMEDEAN place in the family — the weight aspect"). Three observations, the first two to be checked by the test:
(i) The level does carry a Γ factor. `Λ_S(s) = ∫_1^∞ θ_S t^{s−1} dt − …` has `Γ(s)(√p/2π)^s` built in by the Mellin
transform of `e^{−2πnt/√p}`; that is `Γ_ℂ(s) = 2(2π)^{−s}Γ(s)` up to a constant, the same archimedean factor as L(η)'s.
What differs is the conductor: `√p` in the level against `√108` in the limit. The excess `log(p/108)` enters the
explicit formula as `(log(p/108)/2π)·∫h`, extra zero density `(log p − log 108)/2π` per unit height; inside the front
the level's zeros are pinned to L(η)'s, so the extra zeros must sit above the front on the level's own line `Re s = 1`,
which is what the trivial row's dense zeros on `Re s = 1` and the η row's HB structure right of 1 look like. The level's
archimedean place is right in shape (Γ) and wrong in size (conductor). (ii) The weight aspect is where the infinite place
lives in a family, and the pencil is already the weight kernel: the Eichler–Selberg trace formula for `Tr T_n` on
`S_k(Γ₀(p))` weights its Hurwitz-class-number (elliptic) terms by polynomials `p_k(t, n)` whose generating function is
`Σ_{k≥2} p_k(t, n) x^{k−2} = 1/(1 − tx + nx²)`: the pencil polynomial of `WilsonPencil` with `t = λ, n = q`, and at
`x = q^{−s}` the local Euler factor of L(f, s). So the pencil metric at q is the trace formula's weight direction resolved
at one prime, its photon direction is the identity (volume) term, and the elliptic terms are Tom's CM points (Hurwitz
class numbers; cf. receipt 203 and `ClassNumberComb`). This is a concrete bridge from `WilsonPencil` to the (p, k) joint
limit of receipts 220/221, where the thesis found the pole and the archimedean term first appear. (iii) The row's own
Weil form at level p, `W_row(g) = Σ_f w_f W_{L(f)}(g)` with `w_f = |⟨P_η, f⟩|²` (Gross: central values `L(f × θ_η, 1)`,
nonnegative), differs from `W_η(g)` in exactly weight-aspect terms: the conductor `p` against `108` in the archimedean
term, `Γ_ℂ(s + ½)` against `Γ_ℂ(s)`, and at each prime the Euler factor `1 − a X + qX²` (weight 2) against `1 − a X + χ(q)X²`
(weight 1), so `Σ_f w_f Λ_f(q^m) ≠ Λ_η(q^m)` beyond m = 1 even though `Σ_f w_f a_f(n) = 6a_η(n)` on the window.

*The test launched (`research/sage_2026-10-24/weight_aspect/`, Opus, 2026-10-24 ~19:10; ~75 min budget).* (1) the identity
`Σ_k p_k(t, n) x^{k−2} = (1 − tx + nx²)^{−1}` verified symbolically, and the Eichler–Selberg formula checked against Sage's
`CuspForms(Γ₀(p), k)` traces for p = 11, 23, 167, k = 2, 4, 6, 8, n ≤ 20; (2) the η row's own Weil form `W_row` at p = 5003,
20021 from the Brandt spectral weights, compared term by term with `W_η` on both spans (arch difference, comb difference
prime by prime, κ of each and of the difference, whether `W_row − W_η ⪰ 0`); (3) the weight tower at p = 167 (and 23),
k = 2…12: `arch_k`, the identity-channel comb, and the best nonnegative combination over k reproducing `arch108`'s kernel
on the spans, with residual; (4) the joint limit: `‖W_row − W_η‖` on the spans as a function of p = 5003, 20021, 50021 and
whether `log(p/108)` is the dominant difference. Excluded on Tom's word: the Mellin–Parseval self-convolution route of
2026-10-23 ("we've gone the Mellin"; unconditional positivity, cannot see off-line zeros).

**Result (landed 2026-10-24 ~20:10; `research/sage_2026-10-24/weight_aspect/RESULTS.md`, 1.4 MB folder, committed).
The weight-aspect hypothesis fails, and Tom's golden-prime prediction fails with it.** (1) The identity holds exactly:
Sage verifies symbolically to k ≤ 60 that `Σ_{k≥2} p_k(t, n) x^{k−2} = 1/(1 − tx + nx²)`, so `WilsonPencil` (t = λ, n = 2) is
the generating function of the Eichler–Selberg elliptic weights, and the trace formula's elliptic range `t² < 4n` is
exactly the pencil metric's positive range; `p₁ ≡ 0`, so **weight 1 is not in the pencil**. Cohen's trace formula (stated
in RESULTS) matches Sage in 240/240 cells (p = 11, 23, 167; k = 2, 4, 6, 8; n ≤ 20). (2) The η row's own weight-2 form is not
`W_η`: at 5003 and 20021 `P_η` spreads over essentially all weight-2 eigenforms (`Σ w_f = S(1) = 6 = 3 cells × 2 units`);
`Λ_row(q^m) = (S(q^m) − q·S(q^{m−2})) q^{−m/2} log q` matches the eigenbasis sum to 1e−11, and against `Λ_η` it is off by
`q^{−1/2}` at primes and has `−log q` at prime squares where L(η) has 0 or ±2 log q (the `qX²` vs `χ(q)X²` mismatch).
`W_row/6 − W_η` is **positive definite** on both spans (min eigenvalue 1.86–2.31), κ = 0 for `W_row`, `W_η` and the
difference; the arch difference is `log(p/108)` times the L² Gram, every direction (not the rank-one `M₀M₀ᵀ` term
expected above), plus a positive shift from `Γ_ℂ(s + ½)` vs `Γ_ℂ(s)`. (3) Weight tower at p = 167 (the CM-row construction
was not carried to k > 2; the unweighted newform average and the Petersson average were used instead): raising k only
raises the arch term (kernel `2ψ(k/2) + log(p/4π²)`); the Petersson comb is the same for every k ≥ 4 (`−log q` at prime
squares, 0 at primes); the unweighted comb follows Serre's measure. **Fit of `arch108`** with nonnegative weights (pencil
weights `x^{k−2}` included, best x = 0): all weight on k = 2, residual 0.075–0.23, and the fit is positive definite while
`arch108` has a negative direction; signed fits reach ≈ 1e−3 only with alternating coefficients up to ≈ 200, which is
extrapolation in k to k = 1. **`arch108` is exactly the k = 1 kernel, which the pencil and the trace formula do not
contain.** (4) No termwise limit: `‖W_row/6 − W_η‖` grows with p (relative 1.07 → 1.53 → 1.98 on the thesis span at 5003,
20021, 50021); the conductor term is 86–94 % of it and equals the window length `log N` to within 0.007. **Tom's
prediction, verbatim, "golden primes will land on exactly the window, the others won't": fails.** Residuals lie on one
smooth curve in log p with golden and control levels interleaved (167: 0.1697 vs control 173: 0.1724); no level nears the
noise floor; the smallest residual anywhere is 0.041 (p = 67) against 0.042 at the control 71; this is structural, the arch
matrices depend on the level only through log p; full window-form fits sit at 0.20–0.61 for every level. Golden status:
none of the controls is golden; all ten golden levels have `x² + x − 1 | charpoly(T₂)`, but 251 fails the strict
2-dimensional-orbit test (its golden factor is squared inside a 4-dimensional orbit); the fit's weight is over k and sits
at k = 2 for every level, so it cannot concentrate on the golden pencil values 5.382 and 7.618; the golden block's share
of the k = 2 family is 2/d and leaves no trace. At the small golden levels (N = p/108 ≤ 4) there is no window: N ≤ 1 at
23, 107 and the controls 29, 71, 101, where the three CM cells are not even distinct and S(1) = 6 fails; at N = 2–4 both
combs are empty and the comparison sees only `log(p/108)·Gram` plus the Γ-shift. **Verdict: on the level side the
archimedean term is the weight-2, conductor-p factor `Γ_ℂ(s + ½)`, kernel `2 Re ψ(1 + iτ) + log(p/4π²)`. That is not
`arch108` (the weight-1 kernel), and going up in weight moves it further away. The archimedean place of L(η) is outside
the Brandt family at every weight; W1 stands, in numbers.** Track K3 closed negative; K2 stays unjustified.

**Correction (2026-10-24 ~20:45; Tom: "you sure … it not a mistake … the 1/L L work in OpenAI showed the identity").
The weight-aspect verdict compared the wrong object.** `W_row = Σ_f w_f W_{L(f)}` is the Gross-weighted sum of the
*individual* weight-2 forms' Weil forms, each self-dual with conductor p; its zeros are the union of the forms' zeros.
It is not the explicit formula of the level's own function `F_p = c⁻¹ Σ_f w_f L(f, ·)`, whose zeros inside the front
are L(η)'s. The evidence that the two differ is already in the tree, `forward_zeros` table T2: in the box
`0 < Re s < 2, 0 < Im s ≤ 40` the **trivial row** has 65 / 74 / 80 zeros against the smooth count 66.3 / 75.1 / 81.0 for
conductor p, while the **η row has 39 / 40 / 41 against 41.6 for conductor 108**, far below the conductor-p count. So
the η level's own function has L(η)'s zero density, not the level's. The reason is the Fricke dual: `Λ_S(s) = −Λ_D(2 − s)`
with `D ≠ S`, and for the η row D vanishes below N = p/108, so on the left half-plane the log-derivative of the dual
side begins at n = N and contributes `≈ −log N = −log(p/108)` to the archimedean side of the level's own explicit
formula, which cancels the conductor excess exactly: **the effective conductor of the η level is `p/N = |D| = 108`,
L(η)'s own.** (For the trivial row D = S, the dual does not vanish, and the conductor stays p, as its zero count shows.)
This is the identity Tom meant: the `log(p/108)` term that `weight_aspect` found "equal to the window length log N to
within 0.007" is not a mismatch but the quantity the dual side removes; it equals log N because N = p/108 by
construction. The archimedean place of L(η) is therefore on the level after all, supplied by the dual's vanishing
window (Tom's bit 4, Fricke/Krein; "where they vanish is the zeros"), not by the weight aspect. The weight-aspect
negative stands only for the family sum; K3 is **reopened** with the dual side as the archimedean component, and the
Gram question of §7.12.6 (F) is to be rerun with the dual component `Σ_{n≥N} A_g(log n) n^{−1/2} B(n) W P_η` in the
level vectors. **And this was already done, in both trees (Tom, ~20:55: "so did you not check the openai bridge
work, we did this"):** the thesis's W1 run of 2026-09-02 (proof.md §2026-09-02ll, l.26806–26845; instrument
`sage/277_witness_archimedean_sector.sage`, note `notes/W1_archimedean_witness_2026-09-02.md`) derived the level-p
Fricke scattering channels on `s = ½ + ir` in closed form, `δ_p^±(r) = (log p)/(2πD)·[±2√p(p−1)cos(r log p) − 2p(p −
cos(2r log p))]`, `D = p² − 2p cos(2r log p) + 1`, and measured `δ_p^± → −(log p)/π` uniformly with residual
`O(log p/√p)` (0.37 → 0.34 of `3 log p/(π√p)` across p = 101 … 2003; the Fricke SUM channel → `−2 log p/π` with residual
`O(log p/p)`, the DIFF channel → 0; δ_p 100 % negative on r ∈ [0.5, 60]): "the level-p Eisenstein scattering matrix's
correction to level 1's phase is entirely its own conductor divergence (a normalization artifact of raising the level);
stripped, the residual → 0 at rate log p/p." Theorem-grade there, "Lean-able as an algebraic lemma about Γ₀(p)'s
scattering matrix, RH-free." In the Bridge (2026-10-20): `PhotonRenorm` subtracts exactly the dual side,
`R(s) = F(s) + X^{2−2s}Γ(2−s)/Γ(s)·L_*(2−s)`, with the two `res·X^{1−s}/((s−1)Γ(s))` polar terms cancelling at ε = −1
(measured `|R − L_*| = 1.0·10⁻⁴, 1.9·10⁻⁸, 2.7·10⁻¹²`); `SymmetricLevels` states the limit as `g·(s−1)L(η₀)·E` with `g`
"analytic and zero-free (the Γ-factor and conductor normalization)"; `TowerProbe` writes the level's signal through
its explicit formula over the level's own zeros. So the dual side as the carrier of the conductor, and its removal
as the way to the target, were in hand on Sept 2 and Oct 20. The author did not connect them to the weight-aspect
result tonight; the `weight_aspect` agent even quoted W1's "−(log p)/π" in its own RESULTS and still concluded the
archimedean term was absent. Recorded as the failure it is. **And in the OpenAI-side Bridge work the identity is
explicit "with the L and the 1/L(n)" (Tom, ~21:00):** `PhotonLevelSignal.norm_F_sub_R_le` writes the dual correction as
`λ^{s−2} Λ_b(2−s)/(X^s Γ(s)) = λ^{s−2} X_Q^{s−1} L(η₀, s−1)/(X^s (s−1))` (weight-1 functional equation `Λ_b(2−s) =
Λ_b(s−1)`, `Γ(s) = (s−1)Γ(s−1)`): **the dual side is the target L itself at the reflected argument, times the conductor
power** `λ^{s−2} X_Q^{s−1} X^{−s} ∝ q^{1−s} Q^{s−3/2}` — the `p^{1−σ}` of `CMStripLevel`'s scope note, whose
log-derivative is the conductor term; `PhotonRenorm` subtracts exactly it; `Window.inverse_window` gives the
coefficients of `1/L(η)` (the "1/L(n)") exactly on the window from the row, and `WeilWindow.vonMangoldtOf` the von
Mangoldt function likewise; `HalfConnect.SignalTower.signalShift_tendsto` carries the levels' `1/R_k` to OpenAI's `1/L(η)`
on `Re s = 3` with the signals. For the η row the same correction is `λ^{s−2} Λ_D(2−s)/(X^s Γ(s))` with D vanishing below
N, and D's window is what turns the conductor power `q^{1−s}` into `(q/N)^{1−s} = |D|^{1−s}`. The `level_explicit` agent
has been redirected to these four statements as its reference objects. **And the Sage for it exists already (Tom,
~21:05: "we've done this work before in Sage").** Thesis `16_riemann_hypothesis/sage/`: `70_poisson_dual_is_fricke.sage`
(2026-07-01: at p = 167 the Poisson dual of every Hom lattice `L_ij` is the Fricke partner `L_{π(i)π(j)}`, exact lattice
isometry on all 225 pairs, covolume `p/4 = p/σ₁`, Poisson receipt at t = 0.7, 1, 1.3: **the dual side is the Fricke
side, by Poisson**); `12_weil_explicit_formula.sage` (2026-06-28: Brandt spectral data as the prime side of Weil–Guinand);
`247_finite_explicit_formula.sage` (2026-08-31: the finite explicit formula on the Brandt graph at 167, spectral side =
integer closed-geodesic counts, `N₇ = 144`); `198_archimedean_side_is_smooth.sage` (the Γ-factor's log-derivative has no
poles on the line; the resonance structure is entirely on the prime side); `211_explicit_formula_rank_window.sage`
(2026-08-23: the explicit formula as a window form with `g(0) log N + ARCH − PRIME`, the conductor term written out);
`277_witness_archimedean_sector.sage` (W1, 2026-09-02, above); `371_weilform_zero_side_vs_prime_side.sage` (2026-09-21:
the Pólya window's Weil form both ways, zero side as a sum of squares). Bridge side (`research/side_sessions/…/
prolate_gate127/`, 2026-10-20): `photon_renorm.sage` (the renormalised level `R(s)` with the dual's `res·X^{1−s}/((s−1)Γ)`
and `c₀` terms written out and cancelling at ε = −1), `photon_renorm_signal.sage` (OpenAI's shifted signal of `G = E/R_k`
on `Re w = 3`), `afe_test.sage` / `afe_zeros.sage` (the η row's `Λ(s; A)` with both sums, A-independence fixing phase and
sign, zeros by the argument principle), `photon_xi_count.sage` / `photon_xi_local.sage` (the collided pairs). The
`level_explicit` agent has been told to run these first and report their numbers as primary. Test launched (`research/sage_2026-10-24/level_explicit/`,
Opus, ~50 min; redirected to compare with W1's closed form and with `PhotonRenorm`'s term): (A) effective conductor from
the zero counts of the η and trivial rows, extended in height; (B) the dual side's log-derivative coefficients and
the derivation of the explicit formula for a non-self-dual Fricke pair; (C) the level's own explicit formula checked
numerically against its zeros; (D) the corrected window form `Q_level = arch_p − comb_S − comb_D` against `Q_η`
(replaces `weight_aspect` item 2); (E) the Gram comparison with the dual side. Result to be entered here and in §8.


**Result (landed 2026-10-24 ~21:40; `research/sage_2026-10-24/level_explicit/RESULTS.md`; cached data only, no Brandt
module recomputed). The level's own explicit formula equals L(η)'s term by term; the conductor is `p/N₀ = |D|`
exactly; the Γ pair differs by one factor `(1 − s)`; the dual remainder supplies the rest.** (i) Sign: the measured
Fricke symmetry is `Λ_S(s) = +Λ_D(2−s)` in the Sage normalisation (`rows_afe`'s ε = −1 is the theta sign; the Bridge's
`completed D S q (2−s) = −completed S D q s` is the same fact in its own convention). (ii) The explicit formula for the
non-self-dual pair at any centre: `Σ_ρ H(ρ) = A_S + A_D − comb_S − comb_D`, **one** copy of `comb_S`; writing
`P_D(w) = D(N₀) N₀^{−w}(1 + R(w))` splits `comb_D = log N₀ · ĥ(0)/2π + comb_D^{rem}` with `comb_D^{rem}` on the
frequencies `log(n/N₀)`, `N₀ = N + 1 = 47, 186, 464`. (iii) Checked: zero side = prime side to 3·10⁻¹³ at σ = 1 at all
three levels and both centres (½ and 1); at σ = ½ to the comb truncation (6·10⁻⁵ at 5003, ≤ 3·10⁻⁹ at 50021); at σ = ¼
the prime side does not converge at these NMAX. (iv) **Conductor, exactly:** `log N₀ = log(p/108) + 0.0145 / 0.0033 /
0.0018`, so `arch_p − log N₀·ĥ(0)/2π` has conductor `p/N₀ = 106.4 / 107.6 / 107.8`; the η row's effective conductor from
its zero counts is ≈ 108 at T = 10–40 at 20021 and 50021 within one zero (once the `Re s < 0` zero at 20021 is counted),
1–2 short at 5003 for T ≥ 30 (zeros in an uncertified band, (vii)); the trivial row's is ≈ p (0.89–1.02 p). (v) **Γ-factor:
no.** The level's pair is `Γ(s)Γ(2−s)`, L(η)'s is `Γ(s)Γ(1−s)`; the extra `(1 − s)` costs 0.350 / 0.262 / 0.168 at σ = 1 /
½ / ¼, the same at every p. (vi) **What the dual remainder carries:** `comb_D^{rem} = Γ-correction + one more copy of
L(η)'s comb + log(p/108N₀)·ĥ(0)/2π`, measured to 10⁻⁵–10⁻⁹ (0.29327 against 0.29327 at 50021, σ = 1); the remainder is
O(1) and settles to the same value at every p (−0.288, −0.293, −0.293). **So the second (mirror) copy of the comb and the
Γ-shift both come from the dual remainder, and read this way the level's explicit formula equals L(η)'s term for term.**
(vii) Zeros far left: `Λ_S` has zeros at `Re s ≈ −7.5 … −8.6` (−7.46 ± 77.91i at 5003; −7.95 ± 83.04i, −8.58 ± 98.78i at
20021), certified via `P_D`; the band `−3 < Re s < −0.99` is not certified (`fz_common.QR` fails its A-independence check
there at O(1)). **Caveat for the Lean:** `TowerProbe.visible_zero_le` assumes `0 ≤ β`, which these zeros violate (its
Gaussian weight makes them harmless, but the hypothesis is not met by the level as it is). (viii) **Bridge Lean:** for the
photon the `PhotonLevelSignal` prefactor is `2π q^{1−s} Q^{s−3/2}`, the `p^{1−σ}` of `CMStripLevel`'s scope note; for η,
`F(s) = (D(N₀)/6N₀)·((p/N₀)/4π²)^{1−s}·Γ(2−s)/Γ(s)·(1 + R(2−s))`, so `−log q` becomes `−log(q/N₀) = −log|D|`: **the
conductor cancellation is already implied by that identity once D's window is used**; the explicit formula is its
log-derivative read on the zeros. Unlike the photon case, `1 + R(2−s)` is not a known L-function; numerically its
log-derivative supplies `Γ(1−s)/Γ(2−s)` and L(η)'s comb at `1 − s`. `inverse_window` locality holds (c_S = Λ_η below N to
9·10⁻¹⁶, first differing exactly at N₀). (ix) **W1 is a related but different object:** the Eisenstein scattering phase of
Γ₀(p), `−(log p)/π` per channel as a density in r; ours is density `−log N₀/2π = −(log p − log 108)/2π`, half a W1 channel in
the `log p` coefficient plus a `+log 108` that W1 lacks; W1's `O(log p/√p)` is a single frequency `log p`, not our
remainder. The claim above that W1 "measured this" is therefore too strong: W1 measured the conductor divergence of the
scattering channel; the η level's dual-side cancellation to `|D|` was first measured tonight. (x) Not computed: the
window matrices `Q_level` (the full remainder is dominated by the far-left zeros and needs a large power-series run) and
the Gram test E (the dual component `Σ_{n≥N} A_g(log n)…` is identically zero on windows of support `(log N)/2`, so E is
`pontryagin_index` F unchanged). **Verdict:** `weight_aspect` items (2)/(4) are superseded as statements about the level;
the level's own formula cancels `log p` through the dual window and equals L(η)'s explicit formula term by term, with the
dual remainder `1 + R(2−s)` the object that carries the second comb copy and the Γ-shift.

**In Lean (Tom, ~21:35: "so instead of these tests why can we integrate and test in Lean"; two Sonnets, ~3 min each;
compiled and axiom-checked by the parent, 2026-10-24 ~21:55).** `lean/OAI/Bridge/BrandtProbe/DualConductor.lean`
(import `BrandtProbe.StripRow`, namespace `OAI.Bridge.CMStrip`), **no sorry, standard axioms**: `theta_dual_fricke`
(`θ_D(1/y) = −y² θ_S(y)` from `L.fricke`), `completed_swap` and the general `completed_swap_gen` (`Λ_S(s) = −Λ_D(2−s)`, pure
algebra of the two integrals; nothing in the Bridge had it), `completed_dual_eq_LSeries` (on `Re s < −½`,
`Λ_S(s) = −(√q/2π)^{2−s} Γ(2−s) LSeries D (2−s)`, via `mellin_theta_split` with the roles of D and S swapped),
`F_eq_dual_LSeries`, `LSeries_dual_factor` (`LSeries D w = D(N₀) N₀^{−w} (1 + R L N₀ w)` for `Re w > 5/2`, with `R` the
tail series and helpers `D_zero`, `summable_dual_LSeries`), **`F_eq_conductor_form`**: for `L : StripLevel η`, `N₀` with
`D N₀ ≠ 0` and `D n = 0` for `n < N₀`, `Re s < −½`, `Γ(s) ≠ 0`:
`L.F s = −(D N₀/(c·N₀)) · ((q/N₀)/(4π²))^{1−s} · Γ(2−s)/Γ(s) · (1 + R L N₀ (2−s))`
(helper `conductor_algebra`: `(√q/2π)^{2−2s} N₀^{−(2−s)} = N₀⁻¹ ((q/N₀)/4π²)^{1−s}`), `gamma_pair_shift`
(`Γ(2−s) = (1−s)Γ(1−s)`), `window_le_N₀` (`N ≤ N₀`). **The conductor of the η level is `q/N₀`, in Lean.** The open item is
named in the docstring only: the properties of `1 + R(2−s)`. `lean/OAI/Bridge/ScatteringChannel.lean` (Mathlib only),
**no sorry, standard axioms**: `Dscat`, `delta` (W1's closed form as the definition), `Dscat_ge` (`(p−1)² ≤ D`), `Dscat_pos`,
`delta_add_eq`, `key_ineq`, **`delta_residual_le`**: for `p ≥ 4`, `|sgn| = 1`, `|δ_p^±(r) + log p/π| ≤ 3 log p/(π√p)`;
`delta_tendsto` (→ 0 as p → ∞, from `isLittleO_log_rpow_atTop`); the sum channel `delta_sum`, `delta_sum_residual_le`
(`≤ 2 log p (p+1)/(π(p−1)²)`), the difference channel `delta_diff`, `delta_diff_le` (`≤ 2 log p √p/(π(p−1))`). Note from the
agent: the written check `0 ≤ 2p² − p^{3/2} − 6p − √p + 3` in the brief was a slip; the reduction is
`0 ≤ 4p² − 10p + 6 − 2p√p − 2√p`, true for p ≥ 4; the threshold and bound hold. W1's theorem-grade closed form is now a
theorem. Track L1, L2 done (§7.10); L3 (the explicit formula over the level's zeros, with `comb_D` split) and L4 (the
clean-toolchain port) open.

**7.12.11 The Grassmannian and the amplituhedron (Tom, 2026-10-24 ~19:30: "and the grassmannian and amplituhedron is not
giving you the hint").**

*What the thesis holds.* The amplituhedron is **not in the thesis**: `notes/Turok Correspondance/3_synthesis_connections.md`
l.1051, "NOT in the thesis: amplituhedron, cosmological collider (grep-exhaustive)"; the only occurrences are in copied
external papers (`Refs/papers/ahh2017`, `guevara2026`, `Refs/notes/arkani_onshell.md`, `cycle_clock_theory.md`'s
bibliography). "Positive Grassmannian" occurs nowhere. What the thesis does hold, under the mathematical names: (i) the
**Laguerre–Pólya door** (`RHClose/LaguerrePolya.lean`, sorry-free): Ξ a locally uniform limit of real-rooted polynomials
⟹ RH (`rh_of_realRootedApprox`, via Hurwitz); (ii) `RHClose/SpectralDoor.lean` (sorry-free), **the three structural sources
of real-rootedness** (Tom, 2026-09-04: "you could use E8"): coupling positivity (Lee–Yang, `LeeYangDoor`,
`PrimonFerromagnet`), the heat semigroup (de Bruijn–Newman, reaches only `t > Λ`), and **symmetry**: the characteristic
polynomial of a real symmetric or quasi-Hermitian matrix is real-rooted for free, and the framework's own objects supply
it (the E₈ Gram matrix; `B₂(167)` quasi-Hermitian in the Eichler metric with real spectrum proved,
`EichlerMetric.B167R_real_spectrum`); its own caveat: "what symmetry does not supply is the convergence … H-283 shows the
level tower's limit is Plancherel, not the zeros"; (iii) the de Bruijn–Newman cluster (`DeBruijnNewman`, `NewmanMonotone`,
`RealRootedClosed`, `LambdaClass`: `rh_of_lambda'_nonpos` cites nothing, `Λ' ≤ ⅛` proved; `DeBruijnLadder` in the Bridge
feeds it OpenAI's 3/8 strip); (iv) proof.md l.24215, on the shifted-convolution transfer identity: "sign-indefinite terms
whose total positivity is RH"; (v) in the Bridge, `Corner.lean` (2026-10-22): **Plücker relations alone do not exclude
zeros** (the levels' collective kernel `D(a, b) = Λ_b(a)Λ_b(b)` is rank one, satisfies every Plücker relation
identically, and at a zero ρ the whole row vanishes with every relation still true), and the register's 10-22 item that
the Grassmann product has a degree-2 Plücker defect (not a Grassmannian point).

*The hint, stated.* Positive geometry is positivity of **all minors**, not the Plücker relations; the amplituhedron is the
image of the totally nonnegative Grassmannian. The number-theoretic form of total positivity is Schoenberg's theorem
(1951; Aissen–Schoenberg–Whitney, Edrei): a function φ on ℝ is a Pólya frequency function of every order (every minor
`det[φ(u_i − v_j)] ≥ 0`) exactly when its bilateral Laplace transform is `1/Ψ` with Ψ in the Laguerre–Pólya class, i.e.
with real zeros only; PF₂ is log-concavity, and the higher orders are the rest of the positive Grassmannian. So for Pólya's
kernel Φ (whose transform is Ξ) "RH" reads "Φ is totally positive to all orders", a hierarchy of finite, checkable
conditions (the Jensen-polynomial hyperbolicity of Pólya and Griffin–Ono–Rolen–Zagier is the Taylor-coefficient face of
the same criterion). What the Bridge tested on 2026-10-24 (`forward_zeros`) was only PF₂ in the right variable `u = log t`:
log φ concave in u for every row and level; the trivial row's φ even, positive, log-concave (and all its zeros measured on
its line, consistent with Schoenberg); the η row's φ positive and log-concave but **not even**, so its transform is not
real on its line and its zeros fall in two populations (pinned to L(η) inside the front, the level's own line outside).
The orders k ≥ 3 were never tested, for the level or for the limit. **That is the hint not taken: the Grassmannian
positivity that decides real-rootedness is the full minor hierarchy of the Pólya kernel in the log variable, and the finite
level's departure from it can be located at a definite order and scale.**

*The test launched (`research/sage_2026-10-24/total_positivity/`, Opus, 2026-10-24 ~19:40, ~40 min).* (A) Pólya's Φ for ζ:
PF₂ … PF₆ on ≥ 2000 configurations per order, minimum normalised minor (expected nonnegative, as RH is verified to the
relevant height); (B) the conductor-108 weight-1 kernel Φ_η of L(η) (evenness checked; same tests; expected nonnegative
under GRH); (C) the finite levels at p = 5003, 20021: the trivial row (even; predicted to pass every order tested) and the
η row (not even; predicted to fail at a finite order), with the smallest failing order, the configuration, and whether its
scale matches the front or the window; (D) Jensen polynomials `J^{d,n}` for Ξ and Λ_η (d ≤ 6, n ≤ 20, 60 digits) and for
the level's Λ_S on its line; (E) total positivity of `K(u, v) = φ(u − v)` restricted to `|u|, |v| ≤ U` for the η level,
U = 0.5, 1, 2, 4: does the level look totally positive on the scale where it equals L(η) and fail only on the scale where
its own zeros live.

**Result (landed 2026-10-24 ~20:50; `research/sage_2026-10-24/total_positivity/RESULTS.md`, `tables.md`; ~1 min wall).
First, a correction of the framing above (the author's error, caught by the run).** Schoenberg's theorem says a kernel is
PF∞ iff its bilateral Laplace transform is `1/Ψ` with Ψ in the Laguerre–Pólya class, so a PF∞ kernel's transform has
**no zeros at all**. Ξ, Λ_η and the level Λ's have zeros, so none of their kernels can be PF∞ wherever the zeros lie; for
an even kernel, zeros on the line make the transform change sign and by Bochner some principal minor is negative at a
finite order. The total-positivity form of real-rootedness is on the **Taylor side** (Aissen–Schoenberg–Whitney / Edrei):
the Toeplitz matrix of `a_n = b_n/(2n)!`, `b_n = ∫u^{2n}φ`, is totally positive; equivalently the Jensen polynomials are
hyperbolic (Pólya; Griffin–Ono–Rolen–Zagier). RESULTS states both. **Kernel minors (A–C, E), as they must:** Pólya's Φ
passes PF₂–PF₄ and fails PF₅ (equally spaced 5×5 principal minor, spacing 0.1, normalised −8.9·10⁻⁹; recomputed at 120–160
digits); L(η)'s kernel passes PF₂–PF₃ and fails PF₄ (355 of 2200 minors negative, min −2.3·10⁻³ at spacing 0.75); the
trivial row at p = 5003, 20021, all of whose zeros are on its line, fails first, at PF₃ (−1.5·10⁻², −1.1·10⁻²); the η rows
fail at PF₄ (−1.7·10⁻³, −1.4·10⁻³), and that failure is L(η)'s own: the region where the 4×4 minor is negative is L(η)'s
region shifted by `½·log(p/108)` (1.918, 2.611), i.e. the failing configurations sit at `u − v ≈ ½·log N ± 0.5`, the window
scale, not the √p front; no PF_k test separates the two zero populations. Inside `|u|, |v| ≤ 0.5` the η row at 20021 passes
all orders ≤ 6 (at 5003 a −10⁻³² minor at order 6); failures begin once `2U` reaches the shifted L(η) feature. Controls
behaved (Gaussian and `e^{u−e^u}` pass to order 6; the box function fails PF₃). **Taylor side (D): all 126 Jensen
polynomials (d ≤ 6, n ≤ 20, GORZ normalisation) are hyperbolic by exact Sturm count for Ξ, Λ_η, both trivial rows, and
both the even part and the odd part ÷ z of both η rows; the Edrei/ASW Toeplitz minors of orders 2–6 have no negatives in
any case.** Inputs: rows from `brandt_rows/rows_<p>.npz` (exact), `a_η(n)` from the `η(6τ)η(18τ)` q-product (matches to
n = 4000), `Λ_η(½)` to PARI at 20 digits, `Ξ(0), ξ″(½), ξ⁗(½)` to 20 digits. **Verdict:** the positive-Grassmannian reading
of real-rootedness is the Toeplitz/Jensen hierarchy, not the kernel minors; on it, ζ, L(η) and the finite levels are all
consistent to the orders tested (as RH/GRH predict for the first two, and as the level's low zeros, pinned to L(η)'s,
make unsurprising for the rows); nothing here separates a finite level from its limit, so it is consistency, not a
mechanism. The hint is recorded as taken and as not decisive.

**7.12.12 Where the negatives point, and the pivot question (Tom, 2026-10-24 ~20:20: "that still tells us where to
look.. should we find the exact or pivot back to OpenAI's framework and shrink the bound; we found useful work in the L
and 1/L there; why not lift and shift that bridge").**

*Where they point.* Every negative of the night draws the same boundary. The Brandt level supplies the finite part of
L(η) exactly on its window: the coefficients (`G_η(n) = 6a_η(n)` for every n ≤ N), the prime comb (`Λ_η` by
`inverse_window` locality), and the signal of `1/L(η)` (the Möbius-inverted η row reproduces OpenAI's c = 0 signal to
3·10⁻⁵ at p = 50021, `brandt_rows` step 3b). It does not supply the infinite place: its archimedean factor is the
weight-2, conductor-p `Γ_ℂ(s + ½)`, and no combination over weights k ≥ 2 reaches the weight-1 kernel of L(η), because
`p₁ ≡ 0` in the pencil (`weight_aspect`). So the archimedean term must be taken from the target itself (it is explicit
and the thesis has it sorry-free), and the only objects at finite level that carry it are weight-1: the CM theta `θ_η`
of conductor 108 itself, whose Pólya kernel is even and whose total positivity is GRH for L(η) (`total_positivity`,
running). That is the exact direction: weight 1, the kernel in `u = log t`, the minor hierarchy.

*The pivot.* OpenAI's own framework is capped: the exact LP of their full Part II system gives θ* ≈ 0.8749571 with
every length free (register, 10-21), and the landed 41999/48000 already spends that slack. Shrinking the bound inside
their framework is over. Shrinking it by **lifting their contract onto the Brandt row family** has never been computed:
§7.3 designed the probe (rows = class-group twists at a Brandt level, duality = Fricke, low bound = positivity + Deligne
through a row sieve), `BrandtProbe.lean` states its two clauses with the exponents as parameters, and `brandt_rows`
measured the inputs (the row-family sieve holds in the `(p + K)` normalisation with room, exact sup ≤ 0.078, but the
normalised constant grows like `K^{0.54}`, mostly from the trivial row, `K^{0.22}` for the η row; the Möbius-inverted rows
have no dual side, so the "dual short sum of the inverted data" of §7.3 has no object; what they give is the c = 0
signal of `1/L(η)` itself). Two things stand in the way and both are quantifiable: the "L, not 1/L" mismatch (the
operator Möbius inverse has weight-2 Euler factors `1 − aX + qX²` where `1/L(η)` has `1 − aX + χ(q)X²`), and the absence
of symbol amplification (no `z₀ = 1/n` gain; the Hecke squares may supply `ζ(2z)` as the gap note §4c noted, and §4c's
"nothing beyond MoebiusDoor" verdict predates the Deuring window and `inverse_window`, so it is to be re-examined, not
cited). The Oct 19 floors 13/15, 6/7, 3/5 were derived for n-th power symbol detectors (rows colliding ≤ P^{1/n} times);
whether any floor binds a class-group detector is not known.

*Launched (`research/sage_2026-10-24/brandt_lp/`, Opus, 2026-10-24 ~20:30, ~45 min):* OpenAI's exact LP (`full_lp.sage`,
PPL) reproduced, then the Brandt-row probe as a parametric copy: rows = CM twists for `|D| ≤ p/x` (count ≈ (p/x)^{3/2}),
gain `z₀ = 0` and the Hecke-square variant, low side through the row sieve with its exponent as a parameter (DI gives
`1 + ε`; Deligne gives the trivial exponent), the "L, not 1/L" loss as a swept parameter, and the Brandt analogue or
absence of each symbol floor; outputs: θ under the trivial bound, under DI, θ as a function of the sieve exponent with
the exponent needed for θ ≤ 7/8, 5/6, 2/3, → ½, binding constraints and ℚ certificates. The decision this answers: whether
the lift-and-shift gives a boundary below 0.8749571 under a theorem that exists, and if not, which input would have to
hold and how strong. Result to be entered here and in §8.


**Result (landed 2026-10-24 ~21:45; `research/sage_2026-10-24/brandt_lp/RESULTS.md`; every LP exact in PPL, longest 4 min).
Lifting OpenAI's probe onto the Brandt rows gives no boundary: θ = 1 under the theorem that exists.** (1) Sanity: the
verbatim and the parametric copies of `full_lp.sage` both give `θ* = 696932647505/796533561849 ≈ 0.874957040` (cutting
plane at 10⁻¹²; converged record 0.87495706980). (2) Brandt model (window `p/|D| ≥ x`, row count `≍ |D|^{3/2}`, an
amplifier, the row sieve, OpenAI's floor and density bins): with the pointwise Deligne bound θ = 1 (window) or 3/2
(weight 2); with Deshouillers–Iwaniec at `s = 1`, θ = 1, or 3/2 if the operator's √n is kept; the same for gain z = 0, 1/3,
1/2. (3) **Exact ℚ certificate: `θ ≥ (1 + s)/2 + r(½ − z)` whenever `z ≤ ½`.** Cauchy–Schwarz over R rows costs `R^{1/2}`,
which never falls below the gain `R^z`; the certificate uses neither the window, nor κ, nor the high side, so no row
family or zero-density input moves it. (4) θ as a function of the sieve exponent is exactly `(1 + s)/2`: reaching
0.8749571, 7/8, 5/6, 2/3, ½ needs `s ≤ 0.74991, 3/4, 2/3, 1/3, 0`, all below the sieve's diagonal (a sieve over the level-p
eigenbasis has constant at least `dim ≈ p/12`, so `s ≥ 1`): not a better large sieve but a Mertens-type bound for the
level family, RH-type input. (5) Two structural reasons: **the window and the dual exclude each other** (the Fricke dual
vanishes exactly where the forward data equal L(η), so on rows covering the probe the dual is either empty, the probe
then being the signal itself, or at least as long as the probe; OpenAI's gain needs a dual shorter than the probe);
**dimension** (the window forces `p ≥ x·|D|`, so the sieve's diagonal exceeds the probe length). (6) "L, not 1/L"
quantified by exact local algebra: the scalar inverse matches `1/L(η)` on the window; the operator inverse's factor is
`G = ζ(2s−1)/ζ(4s−2)·E` with E absolutely convergent for `Re s > 2/3`; the cost is an `x¹` main term to subtract exactly,
poles at `(2 + ρ_ζ)/4` absorbable for β > 2/3, and an Euler-clause wall at 2/3; none binds. (7) Hecke-square gain: squares
in |D| give z = 1/3, in the Hecke index z = ½; θ stays 1 at `s = 1`; it would take `z > 5/6` to get below 1 and `z ≥ 0.875014`
to beat 0.8749571; row orthogonality caps z at ½; the gap note §4c finding stands (the square gain brings no `1/L(η)`).
(8) OpenAI's floors 13/15, 6/7, 3/5 do not apply (no residue symbols); the Brandt floor-bin analogue `θ ≥ ½ + r(κ − z)` is
absent at r = 0; the binding wall is the dimension wall `(1 + s)/2`, stronger. (9) The literal lift (OpenAI's LP with only
`z₀` swapped) is misleading: it would claim 0.736 at `z₀ = 1/3`, 0.596 at ½; with the window and dimension imposed it gives
1.406, 1.221, 1.075, 0.910 at `z₀ = 0, 1/6, 1/3, ½`. (10) **For the Lean:** `brandt_low_bound` (θ ≤ 41999/48000) does not
follow from `RowSieve` + `DualRow` in any reading computed; its sorry is RH-strength. `RowSieve` as stated lacks DI's
factor K and uses `Σ cm²` where DI gives `max cm²`; on the window it is true but empty (Cauchy–Schwarz alone); beyond the
window neither proved nor refuted (agent's claim, to be checked). Three source scripts (`low_side_lp.py`, `combined_lp.py`,
`push_boundary.py`) were not opened; the models of `ceiling_constants.py` were used. **Verdict: the pivot is closed. The
bound cannot be shrunk by lifting OpenAI's contract onto the Brandt family; O7 (the sieve route) is closed negative;
the remaining content is the forward route and the dual side (§7.12.10, §7.13).**

**7.12.9 Where the open input stands at the end of the night.** *(Written before the Lean of tracks L8–L11 and the wiring
report; the state after them is in §7.10 track L, §7.12.13 and §8.)* Unchanged in form from §7.9: the forward Brandt levels
eventually zero-free on compacts of `Re s > θ`, uniformly in the level, which inside the front is L(η)'s zero-freeness.
Changed in content: the four candidate mechanisms of the evening are all recorded as restatements or negatives; the
pentagonal rows are recorded as a negative; the thirteen modules are read and none holds the missing piece; the 31/36 wall
is gone and with it any hope of lowering OpenAI's own method below 0.874957; the collided-pair data is in the map as the
measured face of the open input; and one formulation that bounds a global invariant (κ) by a proved finite-level one
(the pencil Π₁ space) is stated and under numerical test. The next entry in this file is that test's result, in §8 and
here.

### 7.13 Where the dual-side / L and 1/L work is, by object (2026-10-24 ~21:15; Tom: "I bet you haven't updated the live proof either with where this is")

The claim this indexes: **the level's own function carries L(η)'s archimedean place through the Fricke dual, whose
coefficients vanish on the window, so that the effective conductor of the η level is `p/N = |D|`**; the level supplies
L(η)'s coefficients, 1/L(η)'s coefficients and von Mangoldt function exactly on the window; the photon tower's dual is
L(η₀) at the reflected argument times the conductor power, and renormalisation subtracts it. Everything below exists;
nothing below is new tonight. Status tags: [T] proved Lean (standard axioms), [S] sorry'd Lean, [C] Sage computation
with receipt, [P] thesis prose / ledger.

**Lean, `lean/OAI/Bridge/`.**
- `PhotonLevelSignal.lean`: `norm_F_sub_R_le` [T]: the dual correction `λ^{s−2} Λ_b(2−s)/(X^s Γ(s))` equals
  `λ^{s−2} X_Q^{s−1} L(η₀, s−1)/(X^s (s−1))` (weight-1 functional equation `Λ_b(2−s) = Λ_b(s−1)`, `Γ(s) = (s−1)Γ(s−1)`),
  bounded on `Re s = 3`. **The dual side is L at the reflected argument times `λ^{s−2} X_Q^{s−1} X^{−s} ∝ q^{1−s} Q^{s−3/2}`.**
  Also `F_eq_LSeries` [T] (`F = (1/6)Σ S(n)n^{−s}`), `LFunction_eta0_eq_LSeries` [T], `norm_F_sub_L_le` [T] (the window
  kills the head), `norm_R_sub_L_le`, `err_tendsto` [T], `signalTowerOfPhotonLevels` [T], `riemannHypothesis_of_photonLevels` [T].
- `PhotonRenorm.lean`: the renormalised level `R(s) = F(s) + X^{2−2s} Γ(2−s)/Γ(s) · L_*(2−s)` (docstring; the two
  `res·X^{1−s}/((s−1)Γ(s))` polar terms cancel at ε = −1; `|R − L_*| = 1.0e−4, 1.9e−8, 2.7e−12` at 5003, 20021, 50021);
  `heckePoly_ne_zero`, `E_ne_zero`, `E_zero` [T]; `RenormalizedTower.toPhotonTower`, `riemannHypothesis_of_renormalized` [T];
  `renormalizedTower_exists` [S] (RH-strength).
- `PhotonLevel.lean`: `R_sub_L_eq` [T]: `R(s) − L_b(s) = (Δ(s)/6 − λ^{−s}E(s) − λ^{s−2}E(2−s))/(X^s Γ(s))`, the exact identity
  with the dual far tail `E(2−s)`.
- `PhotonLevelBound.lean`, `PhotonFrontAny.lean`, `PhotonTargetEta0.lean` [T]: the front from that identity; the target
  `Λ_b(s) = (1/6)(2/√3)^{−s} Λ_{η₀}(s)` (`completed_eq`), i.e. the photon target's archimedean factor matched to OpenAI's
  with conductor 3.
- `CMStripLevel.lean` [T]: `StripLevel` with `D`, `dual_window : D n = 0 for n < N`, `fricke : θ_S(1/y) = −y² θ_D(y)`;
  `completed = ∫_1^∞ θ_S t^{s−1} − ∫_1^∞ θ_D t^{1−s}`; scope note: for the trivial character `D = S` and the dual carries
  `p^{1−σ}` (the conductor power that the η row's vanishing dual removes).
- `BrandtProbe/Window.lean`: `inverse_window` [T] (the Dirichlet inverse of a row, the coefficients of `1/L(η)`, is local
  to the window), `inverse_window_bound_poly` [T]. `BrandtProbe/WeilWindow.lean`: `vonMangoldtOf = (a·log) ⋆ a⁻¹`,
  `vonMangoldtOf_window`, `primeTermOf_window`, `brandt_primeTerm_window` [T] (the row supplies L(η)'s prime comb exactly
  for test functions of support `|u| < (log N)/2`), `L_ne_zero_of_windows` [T on named inputs].
- `HalfConnect.lean` [T]: `SignalTower η` (levels' inverses `G_k → 1/L(η)` on `Re s = 3`), `signalShift_tendsto` (the
  levels' shifted signals → OpenAI's shifted signal), `SignalTower.ofTower` (CM cusp tower), `SignalTower.ofPhoton`,
  `uniformCommonProbe_half`, `riemannHypothesis_of_towers`.
- `BrandtProbe.lean`: `DualRow` (the Fricke dual per row, named input), `RowFamily.window`, `orth`, `photon_free`.
- `SymmetricLevels.lean` [T + 1 S]: the limit written as `g · (s−1)L(η₀) · E` with `g` "analytic and zero-free (the
  Γ-factor and conductor normalization)"; `real_on_line`, `zero_quadruple`, `locallyZeroFree`.
- `TowerProbe.lean` [T + 1 S]: the level's signal through its explicit formula over the level's own zeros; `hidden_zero_le`,
  `visible_zero_le`, `TowerZeros.windowBound`.
- `Archimedean.lean` [T]: `level_F_eq_mellin` (every level's archimedean factor `X^s Γ(s)` is the Mellin transform of the
  dilated heat state), `norm_dilate_factor_half` (unimodular exactly on `Re s = ½`). `ArchimedeanJoin.lean` [T]: the Weil
  archimedean weight is the Riemann–Siegel phase velocity `2θ′ + log π`.
- `DualCancel.lean` [T]: which CM vectors have cancelled duals (complex characters `ψ² ≠ 1`); the real-character obstruction.

**Sage, thesis `thesis_final/16_riemann_hypothesis/sage/` (receipts in `sage/_out/`).**
- `70_poisson_dual_is_fricke.sage` (2026-07-01) [C]: at p = 167, `W = B₁₆₇(167)` is an exact involution (trace 11,
  signature (13, 2)); the Poisson dual of every Hom lattice `L_ij` (dual Gram `(p/4)Gs⁻¹`, covolume `p/4 = p/σ₁`) is the
  Fricke partner `L_{π(i)π(j)}`, representation numbers equal for n < 14 on all 225 pairs, then exact lattice isometry;
  Poisson summation receipt at t = 0.7, 1.0, 1.3. **The dual side is the Fricke side, by Poisson.**
- `12_weil_explicit_formula.sage` (2026-06-28) [C]: Brandt spectral data as the prime side of Weil–Guinand; the per-prime
  sieve `∏(qu² − λu + 1) ≠ 0` for `|u| < q^{−1/2}`.
- `247_finite_explicit_formula.sage` (2026-08-31) [C]: the finite explicit formula on the Brandt graph at 167: spectral
  side (Hashimoto eigenvalues) = integer closed-geodesic counts `N_m`, `N₇ = 144`; "the tower AVERAGE is Serre
  equidistribution; the POINTWISE upgrade = RH".
- `198_archimedean_side_is_smooth.sage` [C]: the Γ-factor's log-derivative `−log π/2 + ψ(s/2)/2` has no poles on
  `Re s = ½`; the explicit formula's resonance structure is entirely on the prime side.
- `211_explicit_formula_rank_window.sage` (2026-08-23) [C]: the explicit formula as a window form `Σ_ρ h(γ) = g(0) log N +
  ARCH(g) − 2Σ s_k(p) log p g(k log p)/p^{k/2}`, the conductor term `g(0) log N` written out, `ARCH = (1/2π)∫h[−2 log 2π +
  2 Re ψ(1 + it)]`, calibrated on 11a1 … 5077a1.
- `277_witness_archimedean_sector.sage` (W1, 2026-09-02) [C, theorem-grade closed form]: the level-p Fricke-split scattering
  channels `δ_p^±(r)` in closed form, `→ −(log p)/π` uniformly, residual `O(log p/√p)` (0.37 → 0.34 of `3 log p/(π√p)`,
  p = 101 … 2003), sum channel `→ −2 log p/π` with `O(log p/p)`, diff channel `→ 0`; δ_p 100 % negative on r ∈ [0.5, 60];
  note `notes/W1_archimedean_witness_2026-09-02.md`; proof.md §2026-09-02ll l.26806–26845; preceding derivation
  `notes/attack_tower_limit_scattering_2026-08-31.md`, proof.md §2026-08-31 l.21824 ("the KM Euler factor IS the local
  scattering denominator"). **The level-p correction to the archimedean phase is its own conductor divergence.**
- `371_weilform_zero_side_vs_prime_side.sage` (2026-09-21) [C]: the Pólya window's Weil form computed on both sides, the
  zero side as a sum of squares `2Σ_{γ>0} ĝ(γ)²`.
- `226_eisenstein_phase_measure.sage` (the level-1 phase density `d₁(r)` that 277 corrects); `231` (window analytics reused
  by 277); `266_witness_plancherel_limit.sage` (the tower average is Plancherel, H-283).

**Sage, Bridge side (`research/side_sessions/local_5eddc4d7…/prolate_gate127/`, 2026-10-20; results in the `*_RESULTS.md`
there).**
- `photon_renorm.sage` [C]: the renormalised level with every dual term written out, `R(s) = F(s) + res·X^{1−s}/((s−1)Γ(s)) +
  c₀X^{−s}/(sΓ(s)) − ε[X^{2−2s}Γ(2−s)/Γ(s)·L(2−s) − …]`, the `res` terms cancelling at ε = −1; `R → L_*` measured
  (`PHOTON_RESULTS.md`).
- `photon_renorm_signal.sage` [C]: OpenAI's shifted signal of `G = E/R_k` on `Re w = 3` (the 1/L side on the renormalised
  tower); `photon_tighten.sage` (the un-hidden zeros, `TIGHTEN_RESULTS.md`).
- `afe_test.sage`, `afe_zeros.sage` [C]: the η row's `Λ(s; A)` with both sums (main and dual, lengths ≈ √p), A-independence
  fixing the Frobenius-fixed CM point and the sign (relative error 8.5e−25 … 4.6e−20), `F` vs `L(η)` on the strip, zeros
  by the argument principle (`STRIP_RESULTS.md`).
- `photon_xi_count.sage`, `photon_xi_local.sage` [C]: the symmetric level `Ξ_p` and the collided pairs (`PHOTON_RESULTS.md`
  l.100–119; §7.12.5).
- `window_bound.sage` (`WINDOW_BOUND_RESULTS.md`): the tower signal `Σ μ_k(n) K(x/n)` with the level's own `1/𝒮`.

**Sage, today (`research/sage_2026-10-24/`).** `brandt_rows/rows_inverse.py` [C]: the Möbius-inverted η row = OpenAI's c = 0
signal of `1/L(η)` (agreement 4.8e−4 … 2.8e−5 at 5003 … 50021); the inverted rows have no dual side (no functional
equation), so "the dual short sum of the inverted data" has no object. `forward_zeros/fz_zeros.sage` [C]: table T2, the
η row's zero count 39/40/41 against the conductor-108 smooth count 41.6 and the trivial row's 65/74/80 against conductor p
(66.3/75.1/81.0): **the effective conductor of the η level is 108, of the trivial level p.** `level_explicit/` (running):
the level's own explicit formula with `comb_D`, against W1 and `norm_F_sub_R_le`.

**Thesis prose.** proof.md §2026-08-31 (l.21824, the scattering channels derived by hand; Ward exact at every level);
§2026-09-02ll (W1, above); §2026-09-02 W3 / H-266 (l.25870, 26776: level-aspect witnesses "contain no pole and no
archimedean term, so it cannot be W"; W1: "a witness whose limit is W needs the archimedean place in the family");
H-283 (l.26943: the level tower's limit is Plancherel). Tom's readings tonight: "we had the pole stuff done already";
"where they vanish is the zeros"; "the 1/L L work in OpenAI showed the identity".

**What is not anywhere yet (the actual open item, unchanged in substance):** a proof that the dual side's contribution
to the η level's own explicit formula is exactly the conductor shift `log p → log|D|` plus a remainder that stays
positive on every window (W1 measured the shift and an `O(log p/√p)` residual for the photon's scattering channels; for
the η row's `Λ_D`, which vanishes below N, nothing is measured yet beyond the zero counts of T2). That is what
`level_explicit` is computing and what would have to be proved.

### 7.14 The connections, in one table (2026-10-24 ~21:30; Tom: "do you have all these connections written down")

Every identity or correspondence between two of the pieces that is established, measured, or stated, one per row.
Status: **T** proved in Lean on standard axioms; **S** Lean with a sorry; **C** Sage/Python computation with receipt;
**P** thesis prose or derivation only; **N** tested negative. "Where" names the file or receipt. Rows marked ★ were
established tonight or corrected tonight.

| # | this | ↔ | that | status | where |
|---|---|---|---|---|---|
| 1 | the level's dual side `D(n) = ⟪P, B(n) W P⟫` | = | the Fricke / Atkin–Lehner involution `W = B_p(p)` acting on CM points by Frobenius `x ↦ −x` | T (fields), C | `CMStripLevel.StripLevel.fricke`, `PhotonLevelCM.levelCoeff_fricke` (T for constructed levels); `DualCancel` (W acts by −x) |
| 2 | the Poisson dual of every Hom lattice `L_ij` | = | the Fricke partner `L_{π(i)π(j)}`, exact isometry, covolume `p/σ₁` | C (exact at 167, all 225 pairs) | thesis `sage/70_poisson_dual_is_fricke.sage`, 2026-07-01 |
| 3 | the photon tower's dual correction `λ^{s−2}Λ_b(2−s)/(X^sΓ(s))` | = | `L(η₀, s−1)` times the conductor power `∝ q^{1−s}Q^{s−3/2}` | T | `PhotonLevelSignal.norm_F_sub_R_le` |
| 4 | the renormalised level `R = F + X^{2−2s}Γ(2−s)/Γ(s)·L_*(2−s)` | → | `L_* = L(η₀)·E`, polar terms cancelling at ε = −1 | T (identities), S (tower existence), C (`|R−L_*|` 1e−4, 1e−8, 1e−12) | `PhotonRenorm`, `photon_renorm.sage` |
| 5 ★ | the η level's zero count to height 40 (39/40/41) | = | the conductor-**108** smooth count (41.6), not conductor p (66–81); trivial row = conductor p | C | `forward_zeros/RESULTS.md` T2 |
| 6 ★ | the η row's D vanishing below `N = p/|D|` | ⇒ | `F(s) = −(D(N₀)/(c·N₀))·((q/N₀)/4π²)^{1−s}·Γ(2−s)/Γ(s)·(1+R(2−s))` on `Re s < −½`: effective conductor `q/N₀ = |D|` (106.4/107.6/107.8); the level's own explicit formula equals L(η)'s term by term, the dual remainder carrying the second comb copy and the Γ-shift (to 1e−5–1e−9) | **T** (`DualConductor.F_eq_conductor_form`), C (3e−13 check) | `BrandtProbe/DualConductor.lean`, `level_explicit/RESULTS.md`, §7.12.10 |
| 7 | the level-p Eisenstein scattering channel's correction to the archimedean phase | = | its own conductor divergence: `|δ_p^± + log p/π| ≤ 3 log p/(π√p)` for p ≥ 4; related to row 6 but a different object (density `−log p/π` per channel vs the level's `−log N₀/2π`) | **T** (`ScatteringChannel.delta_residual_le`), C | `ScatteringChannel.lean`, thesis `sage/277` (W1), `level_explicit` (ix) |
| 8 | D vanishes on the window | ⟺ | the character has `η̄² ≠ 1` (cubic orthogonality `Σ_x η̄(x)² = 0`) | T, C | `DualCancel.B_char_eq_zero`, measured D(n) = 0 at 5003, 20021, 50021 |
| 9 | a CM vector with cancelled dual | ⇒ | no weight on any real character; ζ must come from the photon | T | `DualCancel.main_weight_real_char_eq_zero` |
| 10 | `S(n) = ⟪P_η, B(n) P_η⟫` | = | `6·a_η(n)` for every `n < N = p/|D|` (Deuring window) | C exact (every n, three levels), field | `brandt_rows`, `RowFamily.window` |
| 11 | the Dirichlet inverse of the row on the window | = | the coefficients of `1/L(η)` ("1/L(n)"); its von Mangoldt `(a·log) ⋆ a⁻¹` = `Λ_η` | T | `Window.inverse_window`, `WeilWindow.vonMangoldtOf_window` |
| 12 | the Möbius-inverted η row's smoothed sum | = | OpenAI's c = 0 signal of `1/L(η)` (4.8e−4 … 2.8e−5) | C | `brandt_rows/rows_inverse.py` |
| 13 | the levels' inverses `1/R_k` on `Re s = 3` | → | OpenAI's `1/L(η)`; the shifted signals converge | T | `HalfConnect.SignalTower.signalShift_tendsto` |
| 14 | the forward level `F_k` | → | `L(η)` locally uniformly on `Re s > ½`; zeros right of θ ⟺ eventual level zeros | T | `CMStrip.strip_tendsto`, `StripRow.brandt_rows_zeroFree_iff`, Hurwitz |
| 15 | every level zero | is | within `ε_p` of a zero of `L(η)` / of OpenAI's `L(η₀)`, or above the √q front | T | `FrontStrip`, `StrongFrontExp`, `PhotonFrontAny.photon_zero_pinned_eta0` |
| 16 | the photon (all-ones vector) | = | the Eisenstein eigenvector, eigenvalue `σ₁(n)`; OpenAI's principal row `L(η₀, 6z)`; the pole of `ζ(s)ζ(s−1)` | T | `BrandtTower.photon_eigen`, `PrincipalPhoton.principalRowIntegral_eq_photon` |
| 17 | the photon | = | the one negative direction of the pencil metric, `4q − (q+1)² = −(q−1)²`; cusp space positive by Deligne; inertia `(H−1, 0, 1)` | T, C (167, 5003, 20021, 50021) | `WilsonPencil`, `pontryagin_index` E |
| 18 ★ | the pole | = | the one negative square of the pole-free Weil form, along `cosh(u/2)` (overlap ≥ 0.9998); κ = 1 for ζ, 0 for η, on every span | C (60-digit) | `pontryagin_index` A–C |
| 19 | κ(arch − comb) = 1 on every window | ⟺ | RH (Weil's criterion in Pontryagin form; one allowed non-real pair, taken by the pole) | P (derivation) | §7.12.6 |
| 20 ★ | κ exceeds its RH value | ⟺ | the comb is truncated short of the test functions' reach (doubled windows with the level's comb: κ = 2–8) | C | `pontryagin_index` D |
| 21 ★ | the pencil polynomial `1 − tx + nx²` | = | the generating function `Σ_k p_k(t,n) x^{k−2}` of the Eichler–Selberg weight-k elliptic weights; its positive range `t² < 4n` = Ramanujan; weight 1 is outside it (`p₁ ≡ 0`) | C exact (k ≤ 60), trace formula 240/240 | `weight_aspect` (1) |
| 22 ★ | the Gross-weighted family sum `Σ_f w_f W_{L(f)}` | ≠ | the level's own explicit formula; it has conductor p and is not W_η (the wrong comparison of the night) | C, N | `weight_aspect` (2), corrected §7.12.10 |
| 23 ★ | the level's pencil Π₁ space and the window form's Π₁ structure | have | the same index and the same ghost but **no Gram correspondence**: not with the Hecke orbit of `P_η`, not with the Fricke-dual orbit at the shifted frequency `log(m/N₀)` (distance to `Q_η` 0.88–1.00; the dual part indefinite and fitted away). 2026-11-14: both runs used the recipe `v_i = Σ A_ii(log n) n^{−1/2} B(n)P`, quadratic in the window, so the row holds for that recipe only; linear recipes were tested in `fricke_parity` and `fricke_parity_v2` (§8 2026-11-14) | C, N | `pontryagin_index` F; `gram_dual` |
| 24 | the local Euler factor `1 − a p^{−s} + p^{1−2s}`, `a² ≤ 4p` | has | both roots on `|p^{½−s}| = 1`; finite products Lee–Yang; GraphRH at every level | T | `PhotonRenorm.heckePoly_ne_zero`, `LeeYangPrimes`, `GraphRH` |
| 25 | the level determinant `det(I − uB_q + qu²)` | = | the product of pencils (Bowen–Lanford); its Plücker relations hold identically (rank one), excluding nothing | T | `BowenLanford`, `Corner.collective_plucker` |
| 26 | off-line zeros of finite symmetric levels | are | collided pairs (an L zero next to a Ward zero of E) above the front, returning to the line as p grows (12/16 → 14/16 → 16/16) | C | `PHOTON_RESULTS.md` l.100–119, §7.12.5 |
| 27 | the Ward factor `E` | = | `∏` Hecke polynomials at 2 and 3 (`a₂ = 0`, `a₃ = 1`), `L_* = L(η₀)·E`; the Ward counterterm `K_∞ = −log(s−1)` | T | `PhotonRenorm.E_eq_photon_div_ward`, `WardGrassmann.frullani` |
| 28 | the Weil archimedean weight | = | the Riemann–Siegel phase velocity `2θ′ + log π`; the throat measure `|Γ(¼+it/2)|²` with Fourier side `1/√cosh` positive definite | T (spectral side open) | `ArchimedeanJoin`, `Throat` |
| 29 | the level's archimedean factor `X^sΓ(s)` | = | the Mellin transform of the dilated heat state; the dilation is unimodular exactly on `Re s = ½` | T | `Archimedean.level_F_eq_mellin`, `norm_dilate_factor_half` |
| 30 | the photon target's `Λ_b` | = | `(1/6)(2/√3)^{−s} Λ_{η₀}(s)`: OpenAI's completed L with conductor 3 | T | `PhotonTargetEta0.completed_eq` |
| 31 | `W_0 + W_η + W_η̄` | = | the Weil form of `ζ_H`, `H = ℚ(ω, ∛2)` | P (derivation) | §7.5 |
| 32 | the η rows' near-band deficit | is | not paid by the pole at N = 185, 463 (unchanged with any pole multiple); nor by the golden pair, the icosian line or the golden census | C, N | `joint_weil`, `pentagonal_rows` |
| 33 | the Jensen polynomials `J^{d,n}`, d ≤ 6, n ≤ 20 | are | hyperbolic for Ξ, Λ_η, and both rows at 5003, 20021; the kernel PF_k fails at finite order as it must | C | `total_positivity` D, A–C |
| 34 | Hermite–Biehler domination of the Fricke pair below Re s = 1 | ⟺ | the zero statement (Phragmén–Lindelöf); vacuous as stated | T, N | `HermiteBiehler.lean` correction |
| 35 | OpenAI's probe with every length free | tops out at | θ* ≈ 0.8749571 (exact LP); 41999/48000 landed; the 31/36 wall retracted (penalty `(M+ℓ−1)/2`) | C exact, T | `full_lp.sage`, `08ed419de`, `GeneralRowNorm` |
| 36 | the pentagonal field ℚ(ζ₅) in OpenAI's probe | gives | theta gain 1/10 (wall ≥ 11/12, under-estimate) and no amplification (`gcd(5,6) = 1`) | T (stale penalty), N | `FieldWall`, `FifthFrequency` |
| 37 | the golden Hecke block at 23, 67, 107, 167, 191, 199 | has | eigenvalues `−φ, φ⁻¹`, `det = −1 = e^{iπ}`, Fricke-odd at 107, 167, 191; golden levels do no better than controls for the archimedean fit | T, C, N | `GoldenPhase`, `weight_aspect` (3) |
| 38 | OpenAI's 7/8 | ⇒ | `|Re ρ − ½| ≤ 3/8` ⇒ `Λ ≤ 9/128` (de Bruijn–Newman, thesis `LambdaWeld`) | T + thesis | `DeBruijnLadder` |
| 39 | the three structural sources of real-rootedness | are | coupling positivity (Lee–Yang), the heat semigroup (de Bruijn–Newman), symmetry (charpoly of a quasi-Hermitian matrix, `B₂(167)` real spectrum proved) | T/P | thesis `RHClose/SpectralDoor` |
| 40 | the thesis's two quasicrystals (E₈→H₄ fold; comma set) | have | no stated link to the Deuring window or the Fricke dual; pentagonal frustration against the comb falsified (H-261) | P, N | `2026-10-24_quasicrystal_strand.md` |
| 41 | the Mellin–Parseval self-convolution of a level on its line | gives | `∫|Ξ_b|² j^{iσ}` at τ = 0, unconditional, blind to off-line zeros | P, N (excluded on Tom's word) | §8, 2026-10-23 |

| 42 ★ | the argument principle on a rectangle | is | a Lean theorem, Mathlib only: `∮ h·logDeriv f = 2πi Σ m_ρ h(ρ)` for entire f nonvanishing on the boundary | T | `ArgumentPrinciple.lean` |
| 43 ★ | the level's finite-height zero sum `Σ_{ρ ∈ zerosIn} m_ρ h(ρ)` | = | `(2πi)⁻¹[right edge (von Mangoldt series = Λ_η on the window) − left edge (dual log-derivative, conductor q/N₀ = |D|) + horizontal edges]`, no assumption left (`a ≤ Aleft`, `b > 9/2`, a zero-free `T` in every unit of height) | T | `LevelExplicit.lean`, `LeftEdge.lean` |
| 44 ★ | the level's finite-height window form `Qlevel(Φ,Ψ)` | = | its zero sum `Σ m_ρ conj(Φ(γ̄_ρ))Ψ(γ_ρ)`; `≥ 0` when the window zeros are on the line | T | `LevelExplicit.lean` |
| 45 ★ | for a symmetric photon level, κ ≤ 1 of the ghosted window form `QΞ − P*P` on a resolving span | ⇒ | every zero below the height is on the line (the per-level certificate) | T (hypotheses listed in §7.12.14) | `PhotonLevelExplicit.lean`, `VisibleZeros.lean` |
| 46 ★ | `Λ_S ≠ 0` on `Re s ≤ Aleft` | from | `‖R(w)‖ < 1` for `Re w` large and `Λ_S(s) = −(√q/2π)^{2−s}Γ(2−s)D(N₀)N₀^{−(2−s)}(1+R(2−s))` | T | `LeftEdge.lean` |

| 47 ★ | RH | ⟸ | a symmetric photon tower whose every level has `KappaOne`: the level's own finite-height window form, ghost removed, has at most one negative square on a resolving span (`riemannHypothesis_of_kappaOne`) | T (inputs: `PreTower` data, `∀ k, KappaOne`) | `KappaRH.lean` |

**The one connection not established**, in the same terms: row 6's "⇒" is measured (row 5) and derived (§7.12.10) but
not proved; what is needed is that the dual side's contribution to the η level's own explicit formula is exactly the
conductor shift plus a remainder positive on every window, uniformly in the level. Rows 17–19 and 23 say what a
mechanism would have to look like (a Gram realisation in the level's Π₁ space with the dual as the archimedean
component); rows 22–23 say the obvious vectors are not it.

**7.12.13 The night's Lean, counted (2026-10-24 ~23:40, wiring report `a94220688`).** Ten Bridge files added, all compiled and
axiom-checked by the parent, no sorry, standard axioms: `BrandtProbe/DualConductor` (the η level's conductor is `q/N₀`
through the Fricke dual), `ScatteringChannel` (W1's bound), `PontryaginPencil` (the Brandt pencil is Π₁, Gram matrices
inherit κ ≤ 1), `PencilGaps` (the pencil wired into every open input it reaches; the diagonal Gram proved equivalent to
the positivity it concludes), `VisibleZeros` (an off-line pair forces a second negative square; κ ≤ 1 on windows below the
front ⇒ visible zeros on the line, against the named shape of L3's output), `LocalWeil` (the one-prime Weil correspondence
exact: pole-paid positivity, the Fricke-odd sector has no ghost, the orbit Gram is the local Weil form, the Fricke-parity
recipe named), `KreinLanger` (the Brandt Hamiltonian and its flow at every level and prime, W's isometries, kernel
matrices of pencil-isometric groups have ≤ 1 negative square, realisation ⇒ positivity / κ ≤ 1), `FreeItems`
(`ArchIntegrable` proved for every test function via Ostmann's digamma strip, `TailTheta` discharged for the chain's prime
sets, `logDeriv_F_conductor`), `Discharged` (the consumers without those two hypotheses), `BrandtProbe/LevelLogDeriv` (the
level's log-derivative is its von Mangoldt series, = `Λ_η` on the window; the dual side's `−log N₀ + logDeriv(1 + R)`). Plus
`PontryaginPencil` and `DualConductor` on the clean toolchain (`brandt_bridge`, 8,941 jobs). **What changed in the chain's
accounting:** two hypotheses that the Oct 23 report carried as open inputs on the Weil-parity and probe chains,
`ArchIntegrable` and `TailTheta`, are theorems; the closed count stays 5 of 126 because every target still carries an
RH-strength input (`WeilCriterion` and the sector positivities; `ProbeBoundsAt`; the `PhotonSplit*` / `UniformCommonProbe*`
family; `LemmaA`; the tower fields). **What changed in the mathematics on the table:** the level's own explicit formula
has both half-planes in Lean (right: its von Mangoldt series; left: the conductor `q/N₀ = |D|`, the Γ pair, the dual
remainder), and the finite statement "κ ≤ 1 of the level's form on windows below the front ⇒ visible zeros on the line"
is a theorem; the two are joined by one missing classical piece, the residue theorem on `Λ_S` over a rectangle with the
tail bound against the visible part (L3 proper). At one prime the Weil form is literally the pencil Gram of the Hecke
orbit; across primes no Gram realisation of the window form has survived measurement (direct orbit, dual orbit at either
frequency or weighting; 2026-11-14: these were all the recipe quadratic in the window, see §8 2026-11-14), and the bare
existential is Cholesky-equivalent to positivity. The Sage of the night is in
`research/sage_2026-10-24/` (nine runs), each with a RESULTS.md and each recorded in §8.

**7.12.14 L3, the level's own explicit formula, built in Lean (2026-10-24 ~23:50 to 2026-10-25 ~00:50; Tom: "so build L3 the
residue theorem in Lean"; then "are you building Lean into the root with everything or just in isolation to this"; then
"so should we update the live proof and not drop or flatten or condense anything").** This is the full record of the five
files, every theorem with its hypotheses, every finding that changed a statement, and the build. Nothing here is
compressed on purpose; §7.10 tracks L3a–L3e carry the same items as checklist lines.

*Why this piece and not another.* Everything the finite-height explicit formula needs was in the tree by 23:30 except the
residue theorem on a rectangle, which Mathlib (rev `d13f23b7`) does not have: it has Cauchy–Goursat on rectangles
(`Complex.integral_boundary_rect_eq_zero_of_differentiableOn`, `…_of_differentiable_on_off_countable`), the Cauchy formulas on
circles, `dslope`, the `logDeriv_*` algebra, and the divisor machinery (`MeromorphicOn.divisor`, `MeromorphicOn.extract_zeros_poles`),
but no residue theorem, no argument principle, and not even `∮ (s − ρ)⁻¹` on a rectangle. So L3 was split into the classical
piece (L3a), the level's edges (L3b, independent of L3a), the assembly (L3c), the one assumption L3c had to keep (L3e), and the
symmetric-level version that VisibleZeros consumes (L3d). Five Sonnets and one Opus; every file compiled and axiom-checked by
the parent before commit; no sorry anywhere; standard axioms everywhere.

*L3a, `Bridge/ArgumentPrinciple.lean` (Opus, 40 min of a 90-min budget; 524 lines; `import Mathlib` only; commit `1baec33b0`).*
`rectIntegral f z w` is defined as Mathlib's own four-edge boundary expression, so Mathlib's Cauchy theorems apply to it
unchanged; `rect z w = [[z.re, w.re]] ×ℂ [[z.im, w.im]]`, `openRect` Mathlib's open rectangle, `bdry = rect \ openRect`; `z` is the
lower-left corner wherever orientation matters. Theorems: `rectIntegral_inv_sub` (`∮ (s − ρ)⁻¹ = 2πi` for ρ in the open
rectangle, computed edge by edge with the fundamental theorem of calculus for `log`, the left edge using the branch
`log(ρ − s)`, the two half-plane jumps contributing πi each; `HasDerivAt.clog_real`, `arg_neg_eq_arg_sub_pi_of_im_pos`,
`arg_neg_eq_arg_add_pi_of_im_neg`); `rectIntegral_mul_inv_sub` (`∮ h/(s − ρ) = 2πi·h(ρ)` assuming only `∀ x ∈ rect, DifferentiableAt
ℂ h x`, by Cauchy off `{ρ}` applied to `dslope h ρ`, which is continuous at ρ by `continuousAt_dslope_same`);
`rectIntegral_mul_inv_sub_of_not_mem` (the integral is 0 when ρ is outside); `finite_zeros_of_isCompact` (U preconnected, K ⊆ U
compact, f analytic on U with `∃ s ∈ U, f s ≠ 0` ⇒ the zeros of f in K are finite; openness of U not needed) and
`finite_zeros_rect` for entire f; `exists_factor_of_finite_divisor` (V open, f analytic on V with finite order everywhere and
finite divisor support ⇒ `∃ g` analytic and zero-free on V with `f =ᶠ[𝓝 x] (∏_{u ∈ Z} (s − u)^{analyticOrderNatAt f u}) · g` at every
x ∈ V; from `MeromorphicOn.extract_zeros_poles` plus the identity theorem; this is the factorisation the brief feared might
have to stay a hypothesis, and it did not); `rectIntegral_mul_logDeriv_of_factor` (a Finset of points with orders, the
factorisation needed only near boundary points, no ρᵢ on ∂R, g analytic zero-free on R, h differentiable on R ⇒ `∮ h·logDeriv f
= 2πi Σ_{i, ρᵢ ∈ R°} mᵢ h(ρᵢ)`, zeros outside R contributing 0); **`rectIntegral_mul_logDeriv_entire`** and
`two_pi_I_inv_mul_rectIntegral_mul_logDeriv_entire` (f entire, `∃ s, f s ≠ 0`, `f ≠ 0` on `bdry`, h differentiable on `rect`:
`rectIntegral (h · logDeriv f) = 2πi Σ_{ρ ∈ (finite_zeros_rect …).toFinset} (analyticOrderNatAt f ρ : ℂ) · h ρ`; internally,
factorise on a slightly larger open rectangle, then apply the factorised form). Reusable: `rectIntegral_add`, `rectIntegral_sum`,
`rectIntegral_const_mul`, `rectIntegral_congr` (the integral depends only on boundary values), `rectIntegral_eq_zero_of_differentiableAt`,
`logDeriv_sub_const_pow`. Nine `#print axioms` lines, all standard.

*L3b, `BrandtProbe/LevelExplicitEdges.lean` (Sonnet, 14 min; commit `e76913c84`; imports `CMStripLevel`, `DualConductor`,
`LevelLogDeriv`, `FreeItems`; namespace `OAI.Bridge.CMStrip.StripLevel`; `abbrev L.Lam := completed L.coeff L.D L.q`).*
`Lam_differentiable` (from `completed_differentiable` with `q_pos`, `norm_coeff_le`, `dual_bound`), `Lam_analyticOnNhd`;
`Lam_ne_zero_of_large_re` for `7/2 ≤ Re s` (better than the brief's 9/2: it uses the existing `CMWindow.Level.LSeries_ne_zero`,
`|LSeries coeff s − 6| < 6` on `Re s ≥ 7/2`, through `Lam_eq_of_Gamma_ne : Λ = c·(√q/2π)^s·Γ(s)·F(s)` and `F = c⁻¹·LSeries`);
`Lam_not_identically_zero` (witness `s = 7/2`). **`logDeriv_Lam_right`** for `9/2 < Re s`: `logDeriv L.Lam s = Complex.log (√q/(2π)) +
logDeriv Complex.Gamma s − LSeries ⇑(vonMangoldtOf L.levelArith L.levelInv) s` (principal log of a positive real;
`logDeriv_Lam_right_real` with `Real.log`; 9/2 kept because `logDeriv_F_eq_vonMangoldt_levelInv` is the unconditional form).
**`logDeriv_Lam_left_swap`**, for every `s` with no hypotheses: `logDeriv L.Lam s = −logDeriv (completed L.D L.coeff L.q) (2 − s)`
(from `completed_swap` and the chain rule; the Γ hypotheses are not needed because `completed` is entire and `logDeriv` is
`deriv/f`, equal to 0 where `f = 0`). **`logDeriv_Lam_left`** (`N₀`, `hN₀`, `hD`, `Re s < −½`, `Γ(s) ≠ 0`, `Γ(2−s) ≠ 0`, `1 + R(2−s) ≠ 0`,
`hRd`): `logDeriv L.Lam s = Complex.log(√q/2π) − Complex.log((q/N₀)/(4π²)) − logDeriv Γ (2−s) − logDeriv (fun w => 1 + R L N₀ w) (2−s)`,
the `ψ(s)` terms cancelling exactly as sketched; cross-checked independently against `completed_dual_eq_LSeries` and
`logDeriv_LSeries_dual` (both give `−log A + log N₀ − ψ(2−s) − (1+R)'/(1+R)(2−s)` with `A = √q/2π`, and `log A − log((q/N₀)/4π²)
= −log A + log N₀` since `A² = q/4π²`). **`zeros_finite_in_rect a b T`** with no hypotheses on `a b T` (an infinite zero set in
the compact box would have an accumulation point, `Set.Infinite.exists_accPt_of_subset_isCompact`, contradicting
`AnalyticOnNhd.eqOn_zero_of_preconnected_of_frequently_eq_zero` and `Lam_not_identically_zero`). **`exists_rect_boundary_zero_free
a b T₀`**: `∃ T ∈ [T₀, T₀+1]`, `Λ_S ≠ 0` on `Im s = ±T` within `a ≤ Re s ≤ b` (the finitely many zero heights removed from an
infinite interval). `hEdge L a b T h := ∫ x in a..b, h(x + T·i) · logDeriv L.Lam (x + T·i)`, `continuousOn_logDeriv_Lam_horizontal`,
`hEdge_intervalIntegrable`, `hEdge_integrable_of_boundary_zero_free` (both edges `T' = ±T`). No size bound proved; none claimed.
Nine theorems, standard axioms.

*L3c, `BrandtProbe/LevelExplicit.lean` (Sonnet, 5 min; commit `6ba77d4c5`; imports `ArgumentPrinciple`, `LevelExplicitEdges`,
`Bridge.VisibleZeros`).* Corners `llc a T := a − T·i`, `urc b T := b + T·i`; `zerosIn L a b T` the `finite_zeros_rect` toFinset,
`mem_zerosIn_iff` (for `a ≤ b`, `0 ≤ T`: `(a ≤ Re ρ ≤ b ∧ |Im ρ| ≤ T) ∧ Λ_S ρ = 0`). `boundary_zero_free` takes `hhor` (zero-free
horizontal segments, from `exists_rect_boundary_zero_free`, re-exported as `exists_window`) and `hleft` (`Λ_S ≠ 0` on `Re s = a`);
the right edge is automatic for `7/2 ≤ b`; the left edge did not follow as the brief suggested, because `Lam_ne_zero_of_large_re`
is for `completed coeff D q` while the swap needs it for `completed D coeff q`, whose coefficients satisfy only `|D n| ≤ 6 n^{3/2}`
and no `|LSeries − 6| < 6` bound — kept as the explicit assumption `hleft`, discharged by L3e. **`level_explicit_formula`** (`a ≤ b`,
`0 ≤ T`, boundary zero-free, `h` differentiable on the rectangle): `2πi · Σ_{ρ ∈ zerosIn} (analyticOrderNatAt L.Lam ρ : ℂ) · h ρ =
rectIntegral (fun s => h s · logDeriv L.Lam s) (llc a T) (urc b T)`. **`rectIntegral_Lam_edges`**, the signs as Lean checks them:
`rectIntegral = hEdge L a b (−T) h − hEdge L a b T h + i·∫_{−T}^{T} h(b+iy)·Λ'/Λ(b+iy) dy − i·∫_{−T}^{T} h(a+iy)·Λ'/Λ(a+iy) dy` (bottom `+`,
top `−`, right `+i`, left `−i`, counter-clockwise). **`level_explicit_formula_edges`** (`a ≤ b`, `9/2 < b`, `0 ≤ T`, `hhor`, `hleft`, `hh`):
`2πi Σ m_ρ h(ρ) = hEdge(−T) − hEdge(T) + i∫ h(b+iy)·[log(√q/2π) + logDeriv Γ(b+iy) − LSeries Λ_a(b+iy)] dy − i∫ h(a+iy)·(−logDeriv Λ_D(2−(a+iy))) dy`
with `Λ_a = vonMangoldtOf L.levelArith L.levelInv`, `Λ_D = completed L.D L.coeff L.q`. **`level_explicit_formula_edges_conductor`**:
the left edge in the conductor form `log(√q/2π) − log((q/N₀)/4π²) − ψ(2−s) − (1+R)'/(1+R)(2−s)`, with `a < −½` and the `FreeItems`
hypotheses as `∀ y ∈ uIcc (−T) T` assumptions. `level_explicit_formula_simple`, `level_explicit_formula_edges_simple` under
`hsimple : ∀ ρ ∈ zerosIn, analyticOrderNatAt L.Lam ρ = 1` (then `2πi Σ h(ρ)`). **The level's finite-height window form:**
`reflectFn Φ w := conj (Φ (conj w))` (entire when Φ is); `hPair Φ Ψ s := reflectFn Φ ((s−1)/i) · Ψ((s−1)/i)`, centred at `Re s = 1`
where `Λ_S(s) = −Λ_D(2−s)` fixes the level; `hPair_line` (`hPair(1 + γi) = conj(Φ γ)·Ψ γ` for real γ), `hPair_of_re_eq_one`,
`hPair_differentiable`; `Qlevel L a b T Φ Ψ := (2πi)⁻¹ · rectIntegral (hPair Φ Ψ · logDeriv L.Lam) (llc a T) (urc b T)`;
**`Qlevel_eq_zero_sum`**: `Qlevel = Σ_{ρ ∈ zerosIn} m_ρ · conj(Φ(conj γ_ρ)) · Ψ(γ_ρ)` with `γ_ρ = (ρ−1)/i` — the finite-level
analogue of `Σ_ρ conj(φ̂(γ)) ψ̂(γ)`; `Qlevel_eq_zero_sum_online` (all window zeros on `Re = 1` ⇒ terms `conj(Φ(Im ρ)) Ψ(Im ρ)`);
**`Qlevel_self_re_nonneg`** (Φ = Ψ and zeros on the line ⇒ `Qlevel = ↑(Σ m_ρ · normSq(Φ(Im ρ))) ≥ 0`); `Qlevel_edges`. Item (c) of
the brief as docstring only: `Λ_S` does not fit `LevelZeroSum` because its zeros pair `s ↔ 2 − s`, not `s ↔ 1 − s̄`. Fourteen
theorems, standard axioms.

*L3e, `BrandtProbe/LeftEdge.lean` (Sonnet, 4 min; commit `3448c999e`; imports `LevelExplicit`).* `exists_D_ne_zero` / **`exists_first_D`**
(a first nonzero dual index `N₀` with `D N₀ ≠ 0` and `D n = 0` below it exists: if `D ≡ 0` then `completed_dual_eq_LSeries` makes
`Λ_S = 0` on `Re s < −½`, hence everywhere by the identity theorem, against `Lam_not_identically_zero`), `N₀_ne_zero`;
`Rmaj L N₀ n := ‖D n/D N₀‖·(n/N₀)^{−3}`, `summable_Rmaj` (via `≤ (6N₀³/‖D N₀‖)·n^{−3/2}`); **`norm_R_le`** (for `3 ≤ Re w`:
`‖R L N₀ w‖ ≤ (Σ' Rmaj)·(N₀/(N₀+1))^{Re w − 3}`, needing only `hN₀`); `R_tendsto_zero` (`Tendsto (R L N₀) (comap re atTop) (𝓝 0)`);
`exists_R_lt_one`; **`Lam_ne_zero_of_small_re`** (`∃ A, ∀ s, Re s ≤ A → Λ_S s ≠ 0`, for all `Im s`; `A = 2 − max W 3` with `W` the
`exists_R_lt_one` threshold; via `Λ_S(s) = −(√q/2π)^{2−s} Γ(2−s) D(N₀) N₀^{−(2−s)} (1 + R(2−s))`, every factor nonzero for
`Re(2−s)` large); `def Aleft L` (`Classical.choose` of `exists_A_le`), `Aleft_le : Aleft L ≤ −1`, `Lam_ne_zero_of_le_Aleft`;
`hleft_of_le` (`a ≤ Aleft L ⇒ hleft` for every `T`); **`level_explicit_formula_edges_unconditional`** (hypotheses `a ≤ Aleft L`,
`9/2 < b`, `0 ≤ T`, `hhor`, `hh`; `a ≤ b` automatic); **`exists_level_explicit_formula`** (`a ≤ Aleft L`, `9/2 < b`, `0 ≤ T₀` ⇒
`∃ T ∈ [T₀, T₀+1]`, the edge-split formula for every `h` differentiable on the rectangle); `boundary_zero_free_unconditional`.
**The level's explicit formula has no remaining assumption.** Thirteen theorems, standard axioms.

*L3d, `Bridge/PhotonLevelExplicit.lean` (Sonnet, 4.5 min; commit `c710d6e54`; imports `LevelExplicit`, `SymmetricLevels`;
namespace `OAI.Bridge.SymmetricLevels`, `variable (T : SymmetricLevelTower) (k)`).* `evAt Φ s := Φ((s−½)/i)`; `hPairHalf Φ Ψ s :=
reflectFn Φ ((s−½)/i) · Ψ((s−½)/i)`; `hPairHalf_differentiable`, `hPairHalf_line` (at `½ + γi`: `conj(Φ γ)·Ψ γ`), `hPairHalf_of_re_eq_half`,
`conj_gamma` (`conj((s−½)/i) = ((1 − s̄) − ½)/i`), **`hPairHalf_partner`**: `hPairHalf Φ Ψ s = conj(evAt Φ (1 − s̄)) · evAt Ψ s`, exactly the
term `LevelZeroSum.explicit` needs. `QΞ T k a b T₀ Φ Ψ := (2πi)⁻¹ · rectIntegral (hPairHalf Φ Ψ · logDeriv (T.Ξ k)) (llc a T₀) (urc b T₀)`;
`zerosΞ`, `mem_zerosΞ`, `mem_zerosΞ_iff`; **`QΞ_eq_zero_sum`** (`= Σ_{ρ ∈ zerosΞ} m_ρ · conj(Φ(conj γ_ρ)) · Ψ(γ_ρ)`), `QΞ_eq_zero_sum_partner`,
`QΞ_eq_zero_sum_online`, `QΞ_self_re_nonneg`; `comb Φ u := Σ uᵢ Φᵢ`, `evLin Φ s : (Fin m → ℂ) →ₗ ℂ`, `QΞV`, `QΞV_eq_zero_sum`;
**`levelZeroSumΞ … P hres : LevelZeroSum (T.Ξ k) T₀ (Fin m → ℂ)`** with `Q u v := QΞ(comb u, comb v) − conj(P u)·P v`, `vis := zerosΞ`,
`ev := evLin Φ`, `pole := P`, `tail := 0`, `ε := 0`; `vis_zero` (a zero-free boundary puts every zero in the open rectangle, so
`|Im| < T₀`); `levelZeroSumΞ_Q` (`rfl`). **`visible_on_line_of_κ`**, hypotheses exactly: `hent : Differentiable ℂ (T.Ξ k)`, `hne : ∃ s,
T.Ξ k s ≠ 0`, `hab : a ≤ b`, `hT₀ : 0 ≤ T₀`, `hbd : ∀ s ∈ bdry (llc a T₀) (urc b T₀), T.Ξ k s ≠ 0`, `hΦ : ∀ i, Differentiable ℂ (Φ i)`,
`hsimple : ∀ ρ ∈ zerosΞ, analyticOrderNatAt (T.Ξ k) ρ = 1`, `hstrip : ∀ s, |Im s| < T₀ → T.Ξ k s = 0 → a ≤ Re s ∧ Re s ≤ b`, a ghost
functional `P : (Fin m → ℂ) →ₗ ℂ`, `hres : LinearIndependent ℂ (Sum.elim (fun s : {x // x ∈ zerosΞ} => evLin Φ s.1) (fun _ => P))`,
`hκ : ∀ u v, ¬ NegPlaneG (fun u v => QΞ (comb Φ u) (comb Φ v) − conj(P u)·P v) u v`; conclusion `∀ s, |Im s| < T₀ → T.Ξ k s = 0 → Re s = ½`.
It applies `VisibleZeros.visible_on_line_of_noNegPlane` with `hpartner` from `zero_quadruple`, does not use `T.visible_on_line`,
and uses the non-tower theorem because the height `T₀` is free (the tower version forces `T₀ = T.H k`). Reality of the `Φᵢ` is
not needed; `a + b = 1` is not needed (an asymmetric strip fails `hstrip` for the partner zero). **Two findings that changed
the statements.** (i) `LevelZeroSum` cannot encode "no pole": its `resolves` field requires `{ev s} ∪ {pole}` linearly independent,
so `pole := 0` is impossible; hence the ghost `P` is auxiliary data and `hκ` is on the ghosted form `QΞ − P*P`. This is the right
encoding: if `QΞ` is positive semidefinite on the span (RH for the visible zeros) the ghosted form has exactly one negative
square and no negative plane; an off-line pair plus an independent `P` gives a negative plane (the Sylvester argument of
L10). (ii) Route (ii), `Ξ_k` entire: the tower's `analytic : DifferentiableOn ℂ (Ξ k) U` field already excludes a pole at `s = 1`
(`1 ∈ U`), and with `sym` at `0`; the Sage `Ξ_p = ½[Λ_R(s) + Λ_R(1−s)]` does have simple poles at 0 and 1, for which the argument
principle on `s(s−1)Ξ` would give `Q = Σ_ρ − h(0) − h(1)`, with `h(0) + h(1) = conj(A u)B v + conj(B u)A v`, `A = Φ(i/2)`, `B = Φ(−i/2)`,
a rank-2 indefinite piece and not a single square — not formalised. **Per-level checkability from `PHOTON_RESULTS.md`:** `hbd`,
`hsimple`, `hstrip` are checkable per level up to the front (`a = −½, b = 3/2, T₀ = 20` is the box with 16/16 identified zeros at
p = 50021); `hres` is a rank condition needing `m ≥ #zeros + 1`; `hκ` is a Gram-signature test on `QΞ − P*P`. Twelve theorems,
standard axioms.

*The build (Tom: "are you building Lean into the root with everything or just in isolation").* Every one of the night's files
imports Bridge modules that import OpenAI's trunk, so each compiles against OpenAI's objects, and the import graph ties them
to the chain's consumers: `PontryaginPencil → PencilGaps → {Discharged, LocalWeil, KreinLanger}`; `DualConductor → {FreeItems,
LevelLogDeriv, LevelExplicitEdges} → LevelExplicit → {LeftEdge, PhotonLevelExplicit}`; `VisibleZeros → PhotonLevelExplicit`;
`Discharged` restates `ProbeOnly`/`WeilParity` theorems. OpenAI's root `OAI.lean` imports none of the Bridge and is not edited.
There was no Bridge root; now `OAI/Bridge/All.lean` imports every Bridge module (970 imports; generated by `find OAI/Bridge
-name '*.lean' | grep -v All.lean | sort | sed 's|/|.|g; s|\.lean$||; s|^|import |'`; the first version put the docstring before the
imports and failed to parse, corrected), and `lake build OAI.Bridge.All` builds the entire Bridge together with OpenAI's trunk:
13,886 jobs, clean (`lean/scripts/build_all_aggregator_2026-10-24_night.log`; a `lake --dir` run from outside `lean/` trips elan's
toolchain lookup and is not a build failure). The full build of all 993 Bridge + RHProof modules passed at 13,906 jobs, and the
wiring report was regenerated from it (§7.12.13).

*What L3 changes and what it does not.* The level's own explicit formula, which on 10-24 afternoon existed only as a Sage
check (`level_explicit`, zero side = prime side to 3·10⁻¹³), is a Lean theorem at every level with no assumption: the finite-height
zero sum of Λ_S equals the von Mangoldt edge (Λ_η on the window), the dual edge (conductor `q/N₀ = |D|`), and two explicit
horizontal integrals. The level's finite-height window form is literally its zero sum. For the symmetric photon levels the
per-level certificate is a theorem: κ ≤ 1 of the ghosted window form on a resolving span forces the visible zeros onto the line.
What it does not do: it does not bound the horizontal edges (the tail against the visible part, where the front enters), it does
not supply κ ≤ 1 for any level (that is a Gram-signature check per level, and a theorem for all levels would be RH), and the
chain's closed count is unchanged at 5 of 126. The open input of the forward route is now stated against a level whose
explicit formula is a Lean theorem, and the per-level half of it is a finite statement.

**7.12.15 The thesis's Krein space, the Born rule and the Ward identity against tonight's Π₁ (Tom, 2026-10-25 ~01:10: "that's the
exact same as Turok's work, Krein and the ghost space, Born rule or Ward identity; or is the Möbius work I did giving you this
more mechanistically"; "or I thought some of this work was already done").** It was, and it is the same family of structures.
Where it is: `notes/turok_send/email.md` §4 ("The Krein space, and your ghost parity"): the weight-symmetrised `S = D^{−1/2}BD^{1/2}`
at 167, the energy form `[x, y] = ⟨x, Sy⟩` with inertia `(8, 7)`, the Pontryagin space `Π₇` with fundamental symmetry `κ = sign(S)`
(`κ² = I`, `tr κ = 1`), the flip evolution `U(t) = e^{−iSt}` Krein-unitary and commuting with κ, `H² = (3I − B)²` with `[W, H²] = 0`,
the golden pair straddling the sign (`1/φ` positive, `−φ` negative) as the root-number −1 sector, the table `N₊/N₋` over the
four framework levels (`Σ N₋ = 24`, `Σ(N₊ − N₋) = 36`), the seven ghost modes never condensing; `5_cover_email.md`: "Ward identity,
the Born rule, the Krein space, and the gravitational entropy — five readings of one identity"; `RHClose/BrandtUnitary.lean`
("Ward identity is time": the photon the stationary phase `e^{−3it}`); `lean/Framework/Brandt/MobiusFermion.lean` (the primon-gas
fermion number `(−1)^F = μ(n)` on integers and the Atkin–Lehner `U_p` as `(−1)^F` on the Brandt eigenmodes; every framework prime a
Möbius fermion; `μ(144) = 0` Pauli-blocked); `lean/Framework/Brandt/CrossLevelAtkinLehner.lean` (`U_p` an involution with `N₊, N₋,
Tr U_p` framework constants at 167, 197, 263, 349). **What tonight changed in that picture, exactly.** The thesis's indefinite form
is `⟨x, S x⟩`, whose negative squares are the negative Hecke eigenvalues: seven at 167 (`Π₇`), a different number at every level,
with the golden pair split across the sign. Tonight's pencil form `4ℓ·ip − ip(Tℓ·, Tℓ·)` has **exactly one** negative square at
every level and every prime, the photon, because `4ℓ − λ² ≥ 0` is Deligne on the cusp space and `4ℓ − (ℓ+1)² < 0` only for the
Eisenstein eigenvalue; the golden pair sits on the positive side (`8 − φ² > 0`, `8 − φ⁻² > 0`). That is the signature the Weil form
of ζ actually has (one ghost = the pole, `pontryagin_index`), so the pencil is the thesis's Krein space refined to the RH-relevant
index, and it is now Lean at every level (`PontryaginPencil`, `KreinLanger`: the flow is pencil-isometric at every prime, fixes
the photon, commutes with every `T n` and with `W`). The Born rule (`tr A†A`, positivity of the cusp block) is `pen_cusp_nonneg` and
`cusp_hecke_contraction`; the Ward identity (the photon fixed, the pole as the one ghost) is `flowV_photon`, `pen_photon_neg`,
`pen_add_photon_nonneg`. **What the Möbius / fermion work gives mechanistically, and what it does not.** `U_p = W` is the Fricke
involution; the Möbius-fermion sector is its `−1` eigenspace. Tonight's `LocalWeil.pen_frickeOdd_nonneg` is the theorem that
**the fermionic sector is ghost-free**: `W u = −u ⇒ ip(𝟙, u) = 0 ⇒ pen(u, u) ≥ 0`, so the one negative square lives entirely in the
bosonic (`W = +1`, photon) sector. That locates the ghost by parity, mechanistically, and gives `OddSectorPositive`-on-windows
from the named `FrickeParityGram` recipe (untested). It does not give the global `κ ≤ 1` of the level's window form: by the Sylvester
embedding (§7.10 L6) that needs vectors common to all primes reproducing the form, and the parity only says which sector such
vectors' ghost must lie in. **So: already done in the thesis — the Krein space, the ghost parity, the Krein-unitary flow, the
Möbius fermion as `U_p`, all at 167 and the framework levels; done tonight — the same at every level with the index corrected to
one, and the parity theorem for the ghost; not done — the common-vector realisation, which is κ ≤ 1 itself.**

**7.12.16 What the terminal theorem stands on from OpenAI (Tom, 2026-10-25 ~01:35: "but you're building off OpenAI in our open
work").** Traced from `KappaRH.riemannHypothesis_of_kappaOne` down: it ends in `SymmetricLevels.riemannHypothesis_of_symmetricLevels
→ PhotonSector.riemannHypothesis_of_photonTower`, whose proof uses, from OpenAI's tree, only **definitions and identities of the
target**: the Hecke family's trivial character `η₀` and `LFunction η₀`, `HeckeReciprocal.regularizedL` with `regularizedL_eq`
(`(s−1)·L(η₀, s)` off the pole), `HeckeDirichlet.LFunction_eq_dirichlet_product` (`L(η₀, s) = ζ(s)·L(χ₋₃, s)` as a Dirichlet
product with the modulus-1 character), `LFunction_ne_zero_of_one_lt_re`, and Mathlib's `riemannZeta_one_ne_zero`; the step from
`ζ ≠ 0` on `Re s > ½` to Mathlib's `RiemannHypothesis` is ours (`CMTower.riemannHypothesis_of_zeta_ne_zero`, reproved from
Mathlib's functional equation in the clean tree as well), as is Hurwitz (`hurwitz_ne_zero_local`). **Not used anywhere on this
route:** OpenAI's `7/8` / `41999/48000` theorem, their probe, their contract (S1), their signal criterion (S2); `ConnectPhoton`
carries their region onto the levels but the κ chain does not pass through it. The transitive import closure of `KappaRH` holds
3,792 `OAI` modules, 3,730 of them outside the Bridge, because OpenAI's Hecke-family files import their whole library; the
load-bearing content is the handful of definitions and identities above. **The two trees:** the ζ-tower route to RH is stated
against OpenAI's objects for the target by the standing instruction to keep their sockets, and it builds together with their
trunk (`All.lean`); the Brandt forward route for the cubic `L(η)` has the Mathlib-only twin (`brandt_bridge`, 8,941 jobs) that
depends on nothing of OpenAI's but ends at `L(η)`, not ζ. To make the ζ route OpenAI-free, the photon-tower chain
(`PhotonSector`, `PhotonRenorm`'s target `L_* = L(η₀)·E`, `SymmetricLevels`, `KappaRH`) would be ported to `brandt_bridge` against
Mathlib's `riemannZeta` and `DirichletCharacter.LFunction` directly, replacing `LFunction η₀` by `ζ·L(χ₋₃)` from Mathlib; a port
of the same kind as C1–C6, not launched.

## 8. Register: negatives, scratch tests, conditional certificates, corrections (by date)

What §§3, 7.9 and 7.10 leave out: the routes that failed, the numbers measured and the certificates that hold only on
unproved inputs. Tags: **NEG** refuted or false as stated; **TEST** a numerical test and its number; **COND** a certificate
conditional on unproved inputs; **FIX** an error found and corrected; **DECISION** a route chosen or shelved. The thesis's
own ledger of negatives (proof.md's H-entries, `SORRY_CENSUS_2026-08-31.md`) is not duplicated here. **The transcript register** `research/notes/2026-10-24_transcript_register_oct19-24.md` (769 lines; sessions e2f0d14e 10-19
17:43 → 10-20 15:31, 73ff28ee 10-20 10:19 → 10-24 09:43, dd43365a 10-23 07:14 → 10-24 11:37; 230 dated items: NEG 130, TEST 52,
FIX 39, COND 33, PROVED 30, DECISION 17; 452 of Tom's messages verbatim; 34 items that exist only in transcripts) is the
primary record for Oct 19–24. The entries below are the headline items; read the register for the rest. Its three headline
negatives: (1) the ½ chain's 18 remaining leaves are all refuted (17 in Lean, `HalfEulerWalls`/`MarginWalls`, the 18th by
exact arithmetic) because the generator kept OpenAI's fixed geometry, and OpenAI's slot replacement stops decaying below
Re s = 3/5 (`principalSlot_add_one_eq`); (2) **the 31/36 wall was retracted**: the long-row penalty is `(M + ℓ − 1)/2`, the
low-side wall is 13/15, the method tops out at θ* ≈ 0.8749571, and the four wall files still carry the stale penalty; (3)
three thesis axioms prove `False` and the exceptional Gram block is not a photon Gram (indefinite kernel). Never run:
the Davenport–Heilbronn controls (10-20 16:34, 10-22 22:30). (The register says the close-pair refinement has no verdict;
it does: `PHOTON_RESULTS.md` l.111–119, entered under Oct 20 below.)

### 2026-10-19 (gap note `OPENAI_QUASI_RH_GAP_2026-10-19.md` §§1–4b; scripts `review_checks_2026-10-19/openai_quasi_rh/`)
- NEG: OpenAI's architecture with row counts at full density-hypothesis strength stops near **0.867 ≈ 13/15**; three
  constraints fail together (`push_boundary.py`). Bits fed into *their* architecture move 7/8 by at most ≈ 0.008.
- NEG §4a: the degree-n theta template has floor `1 − 1/n`: quintic is worse than cubic; `n = 2` has nothing to average.
- NEG §4b: longer theta rows (`low_side_lp.py`, `combined_lp.py`): 31/36 in the current design; averaging the marked moment
  moves the wall to the high side (≈ 0.858), where it needs better-than-density-hypothesis zero counts near ½: circular.
- NEG §4c: the Brandt/Eichler–Selberg family as a probe gives nothing beyond `MoebiusDoor`: the squares supply the counting
  gain, no `1/L(x, η)` comes with it.

### 2026-10-20 (gap note §4c–4u; `research/side_sessions/local_5eddc4d7…/{HARD_LOOK_2026-10-20.md, prolate_gate127/}`; Bridge)
- COND §4g, §4j: every literal 7/8 (483 occurrences, 84 files) swapped to 437/500: `certificate_fails_at_0874` (exponent
  +0.0051 at δ = 97/250, y = 0). The **golden certificate** holds at 8741/10000 on the inputs α = φ/2, c_M = 1/φ
  (`GoldenEndpoint.golden_certificate`) and OpenAI's inputs fail there (`openai_fails_at_8741`); both inputs unproved; the
  exact golden boundary is 0.873993, a degree-8 algebraic number.
- NEG §4h, §4i: α = 5/6 is forced by sextic blindness to sixth powers; a pentagonal step would give 4/5 but
  `FifthFrequency.gauss_fifth_frequency` leaves the residual sextic phase (gcd(5, 6) = 1): no mixed construction. The
  Coxeter-phase / Elser–Sloane sheet prediction is negative (271 split primes, z = −1.15). The wall `m ≤ ½` is the
  functional equation of the plain polynomial, untouched by any copy factor; a perfect single copy moves the boundary by
  0.001. Verdict: the Wick rotation is the engine of OpenAI's row count, not a missing part; missing are α ≤ 0.808 and
  c_M ≥ 0.634.
- NEG §4k (`Ceiling`): each wall is an attained LP optimum (`*_attained`): 583/832, 31/36, 13/15, 6/7, 3/5; `floor_le_bin`.
  The thesis's conditional closes (`ThreeColorHalfClose`, `GoldenHorizonTraceClose`, `KreinColorHalves`) do not consume a strip.
- NEG §4l–4n: under the 5/6 wall needs a power-saving corrected dispersion (κ < 1); the detector's bins are selections by
  zeros, not smooth weights, so the dispersion structure is gone exactly where the wall is. A search of all `thesis_final`
  for photon line / Ward centering / negative moments / ratios / `1/L′(ρ)` / mollifiers: nothing reaches the 5/6 wall.
- NEG §4o, §4p: at Re s = ½, ‖R‖ = ‖A‖ and `1/(1 − R)` is uncontrolled; the Euler clause is no constraint above 2/3; below
  7/8 the only wall is the probe. Better counts alone stop at 0.842, floor cancellation alone ≈ 0.83, both ≈ 0.74 (then the
  theta-row wall). Every Euler route in the thesis tree is per-prime; the two global clauses are unreached.
- NEG §4q: the ch9 CM motive forgets the frequency (`gauss_cube_mulShift`): the cube erases the phase χ(a)⁻¹ the probe rows
  are built on; ψ₂₇ has infinity type, outside OpenAI's `Character` family. No fit.
- NEG §4r, §4s (`MotiveEuler`, `LowContour`): the motive is the Euler clause's 2/3 wall (defect ≤ 4N^{−min(6θ−2, 1+θ)},
  the motive's own factor stops at θ = 2/3 = the edge Re w = 1 of its critical strip); `coordR_bound_sharp`: OpenAI's `R`
  bound is false below 27/80.
- NEG, FIX §4t, §4u (`TeethFit`, `TeethContour`): with the moved contour σ₀ ≥ 29/40 for every contour, floor and count;
  correction: 31/36 from the low side alone (`low_side_wall`, attained at l_x = 5/16, l_y = 11/16); the Lean `Design` carries
  an optimistic row-norm term, so the 583/832-type statements hold conditionally on the row norm with z_a = 0.
  **Retracted 2026-10-21 (register, 73ff28ee): "The 31/36 was wrong."** `GeneralRowNorm.long_dual_breaks_row_norm`: once
  `M + ℓ > 1` the long-row penalty is `(M + ℓ − 1)/2`, not `(M − 1)/2` (`thirtyone_design_penalty`: the 31/36 design sits at
  37/36). The low-side wall is **13/15**, and the exact LP of OpenAI's full Part II system (`full_lp.sage`, PPL, ℚ certificate)
  tops out at θ* ≈ 0.8749571 with every length free (gain 4.3·10⁻⁵ over 7/8). `Ceiling`, `TeethFit`, `TeethContour` and
  `FieldWall` still carry the stale penalty and/or the marked loss `(1 + ℓ − 2M)/8`, so their walls 3/4, 29/40, 2455/3328,
  31/36, 43/48, 11/12, 143/144 are **under-estimates**; the monotonicity in the theta gain (`theta_gain_wall`) survives. The
  fix to the four files was proposed on 10-21 00:32 and never made. Only `PhotonGainTest` imports them.
- NEG `DualCancel`: a CM vector with cancelled dual carries no weight on any real character, so ζ, ζ_K must come from the
  photon (Eisenstein) sector. `CMStripLevel` scope: trivial-character levels have D = S on the window and the dual carries
  p^{1−σ}: they do not reach ζ.
- TEST (`prolate_gate127/*_RESULTS.md`): Fricke identity exact at ε = −1 (2e−16) and wrong at ε = +1 (0.71–0.76); exactly
  one choice of Frobenius-fixed CM point and sign passes, every other is wrong at order 1; window S(n) = 6a_η(n) exact
  below n = 11, 47, 187, 469 (D = −108) and 7, 22, 83, 206 (D = −243); AFE split-point independence 8.5e−25 … 4.6e−20;
  complex-time shift un-hides the zeros OpenAI's Gaussian hides by e^{−γ²} (`TIGHTEN`); six levels p = 1013 … 200003:
  the critical exponent converges to ½ (`LARGE_LEVELS`); Gate 127: throat Jacobi b_n = √(n(n − ½)) exact to n ≤ 59, 127's
  Lanczos failure is the grid not precision, `dim(Sonin) = 2 = N₋` does not appear (one negative eigenvalue from N = 100
  to 800); the ω cell split exact below p/3 (`OMEGA_CELL`); `Ξ_p` 16/16 on the line at p = 50021 are the known low zeros.
- TEST (`PHOTON_RESULTS.md`, the per-level certificate of the symmetric photon level Ξ_p on [−½, 3/2] × [0.3, 20]):
  p = 5003: 12 sign changes on the line vs 16 zeros in the box (4 unaccounted); 20021: 14/16; **50021: 16/16, every zero
  identified** as a Ward zero of E at 3 (1.14, 4.54, 6.85, 10.25, 12.56, 15.96, 18.33), of E at 2 (2.22, 6.75, 11.28, 15.81),
  of L(χ₋₃) (8.03, 11.23, 15.67, 18.23) or of ζ (14.09). Refinement (step 0.004 + local boxes): at 5003 the pair
  L(χ₋₃) 11.25 / E₂ 11.33 has **collided and sits off the line** (2 zeros in the box, 0 on the line), above the front at 5.2;
  at 20021 that pair is back on the line (11.248, 11.332) and the pair 15.70/15.86 is off, above the front at 10.5; at 50021
  both pairs are on the line. So the off-line zeros of finite levels are collided close pairs (a global L zero next to a
  local Ward zero) above the front, separating back onto the line as p grows. Tom's "zeros moving to ½" is this data.
- DECISION (`HARD_LOOK_2026-10-20.md`): the seven open targets (`photonTower_exists`, `renormalizedTower_exists`,
  `photonSignalTower_exists`, `photon_towerZeros_exists`, `symmetricLevelTower_exists`, `LemmaA`, `UniformCommonProbeAt ½`)
  are each "there exist approximants with property P" with P on the limit = RH; the constant tower meets every axiom but
  the on-line field, which is RH; "the missing link is the passage from a proved per-level property to the global zeros …
  the thesis's transport statement, in Bridge form. It is not in what is built."

### 2026-10-21 to 23 (`research/side_sessions/local_98df055e…/agent_*.md`, `euler_half/README.md`; `local_5eddc4d7…/{PROOF_MAP, INVENTORY_BRIDGE_2026-10-21}.md`; `lean/scripts/wiring_report.txt`)
- NEG (`HalfEulerWalls`, agent_half_euler): the six ½-Euler leaves of the generated ½ chain refuted in Lean with explicit
  witnesses (e.g. Q = 10⁴, A = −1, η = 0: ‖U − 1‖ ≥ 1/4 against ≤ 0.024; Q = 4, A = 19/20: `regionMarked = 95/4 > 16`);
  mechanism: the slot replacement leaves `B·R` with no extra q, `|slot + 1| ≈ Q^{3 − 5 Re s}`.
- NEG (agent_sweep_3): 12 of the 13 non-Euler leaves false as stated (closed-form witnesses), the 13th redundant: **all 19
  leaves of `riemannHypothesis_half_motive` are refuted or redundant**; the generator shifted thresholds but kept OpenAI's
  geometry (17/48, 499/4000, 5747/12000, d = 13/16). Nothing in the 58 Bridge files proves, refutes or reduces any of the
  16 provider-less inputs. **Three thesis axioms are inconsistent** (`GraphRH.deligne_bound`, `LeeYang.lee_yang_circle_theorem`,
  `GramPoints.gramPoint_exists_unique`), so every thesis theorem consuming them is vacuous; `RHProof`'s RH-bearing objects
  are opaque axioms (68 in all; `RHProof.Main.riemann_hypothesis` rests on 7).
- TEST (`euler_half/README.md`): the motive product is `L_S(3.7.b.a, 6s)`, critical line Re s = 7/12; OpenAI's continued
  correction vanishes at s₀ = 7/12 + 1.08503i, so the strict clause 1 fails for the probe's own correction
  (`strict_clause_fails`); no common zero of ζ_K and L(f, 6s) up to Im s = 50 (min |ζ_K| = 0.0419 over 328 zeros). The
  docstring claim `K_exc(i, j) = ⟪P row_i, P row_j⟫` is false on OpenAI's objects.
- `DescentBMotive.beta_le_descB`: 9 sorry leaves (was 15). Oct 23 wiring report: 60 theorems, 1 closed
  (`TailOpenAI.beta_le`); `riemannZeta_ne_zero_photon`'s leaves are exactly `high_band`, `photon_time_split`.
- DECISION (`gen_half.py`, `gen_photon_high.py`): parametric copies of OpenAI's chain abandoned (§6 rule 4a).
- NEG/TEST (register, Oct 20–21): exact boundaries: OpenAI's σ₀* = 0.874957200615 (root of `s² − (46809/25840)s +
  15245321/18604800`, binding at x = ½, δ = 0.387); golden 0.873993452207 (irreducible quartic over ℚ(√5)). Variable
  geometry / Ricci flow cannot beat the LP optimum (every constraint linear in four log-lengths, mixtures convex).
  `PhotonGainTest`: n-th power symbols collide ≤ P^{1/n} times, untwisted rows collide every time; floors 13/15, 374/457
  (κ = ½), 3/5. `LemmaA` as stated forces simple zeros. Fermionic prime gas in the `LemmaA` slot gives only the trivial
  bound (‖v_P‖² ~ P log P). The Grassmann product has a degree-2 Plücker defect (not a Grassmannian point).
- NEG (register, 10-24 08:15): Φ_x(j) = C_j(1 + 2ix) must take negative values near every zero height, so the identity
  routes give no sign. `PhotonSplitAt θ c`, `PhotonSplitMotiveHalf` are vacuous when β ≤ θ and at θ = ½ equivalent to β ≤ ½.
  Krein has no Lean theorem; `WardBounded` is RH-equivalent by its own docstring.

### 2026-10-24 (this session; `research/sage_2026-10-24/*/RESULTS.md`; `research/notes/2026-10-24_*.md`)
- FIX: `cusp_bound_all` at n = 0 unprovable (Sonnet counterexample); every statement restricted to `0 < n`.
- FIX: `inverse_window_bound` with exponent `n^{k+2}` false (a = δ₁ + Cδ₂); replaced by the proved `inverse_window_bound_poly`.
- NEG: `HBDominant L θ` false for every θ < 1 (‖Λ_D‖ = ‖Λ_S‖ on Re s = 1); reflected across θ it is Phragmén–Lindelöf-
  equivalent to the zero statement: a restatement, not a mechanism (`hb_region/RESULTS.md`: fails at every level for σ < 1;
  holds on Re s > 1 with ratio maxima 0.956, 0.942, 0.934).
- FIX: `WindowPositive` support halved to |u| < (log N)/2 (`conv g g` reached n < N²).
- FIX: "sum of the three row forms = 3 × cell diagonal" (brief) wrong: it is the Weil form of ζ_H, H = ℚ(ω, ∛2).
- NEG: the Bridge header's "thesis receipt 193 Hasse–Weil product" cites an unsaved, unchecked, divergent computation.
- TEST (`brandt_rows`): window identities exact; `G₁(n) = 6Σ_{d|n} χ₋₃(d)` fails first at n = 3; the table fails first at
  the first integer ≥ p/108 (47, 186, 464).
- TEST (`forward_zeros`): η rows' cusp theta positive and log-concave; the trivial row is self-dual with all zeros on
  Re s = 1 (Pólya) but `log θ` is not concave in t (fails on [0.073, 39.2], max (log θ)″ = 49); the η row's even part is
  bimodal, not log-concave (fails on |u| < 0.378); **Lee–Yang fails** (coefficients on n ≡ 1 mod 6); inside the front the
  zeros sit at ½ + iγ_η to 1e−7.
- NEG (`joint_weil`): the pole is nearly orthogonal to the η rows' near-band deficit; unpayable at N = 185, 463 ("pole
  multiple needed" = ∞); the deficit grows with the span (6-dim thesis span vs 16-dim cosine span); Comb_η has signature
  (3, 3); a rank-one pole covers at most one negative window cell. The ∀-window payment is false (thesis ledger 07-04,
  receipt 165).
- NEG (quasicrystal reading, bit 13): two unjoined quasicrystals; no Dyson/Meyer statement; no link to the Deuring window or
  Fricke dual; thesis H-261 pentagonal frustration falsified; BRS ruled out; the 167 jitterbug retracted; no Lean.
- NEG (grassmann cluster): every transfer of the charpoly / Bowen–Lanford determinant into the strip is an axiom or named
  Prop; H-283 "zero-free by construction" is per-prime.
- NEG (archimedean cluster): no standalone L(η) Weil form anywhere in the thesis; "no theorem covers M₀ = 0 windows"; the
  pole-outside `WindowCertificate` is unfillable; `payment_mirror` superseded/refuted (receipt 169).
- NEG (`pentagonal_rows`, bit 13): golden pair, icosian photon line and golden-census CM rows added to the joint Weil form:
  none pays the η near-band deficit through a pole (η deficit unchanged to three digits with any pole multiple); (a) and (c)
  pay the thesis span with their own pole-free blocks, (b) worsens it; cosine span keeps a small unpayable residual at N = 463.
- TEST/NEG (`pontryagin_index`, §7.12.6): the conserved index. κ(arch − comb | span) = 1 for ζ and Z₀, 0 for η, η̄, 1 for
  ζ_H on both spans at N = 46, 185, 463, 60-digit confirmed; the negative eigenvector is the mirror mode cosh(w/2) (overlap
  ≥ 0.994); κ exceeds its RH value exactly when the comb is truncated short of the window's reach (doubled windows with
  the level's comb: κ = 2–8). Pencil metric inertia (H − 1, 0, 1) at p = 167, 5003, 20021, 50021, q = 2, 3 (exact at 167,
  5003). **Gram realisation of the window form by level vectors: none** (d = 0.95–1.00 literal; bilinear nearest the comb
  at 0.15–0.43 but indefinite). Same index, same ghost, no correspondence; the archimedean term is absent on the level
  side (W1). Track K2 not justified; K3 open.
- NEG (standing, from 2026-10-23, restated 10-24 on Tom's word "we've gone the Mellin"): the Mellin–Parseval
  self-convolution of the level on its line, `M_j(1 + iτ) ≈ (1/2π)∫ Ξ_b(σ)Ξ_b(τ − σ) j^{i(σ − τ/2)} dσ`, gives at τ = 0 an
  unconditional positivity `∫|Ξ_b|² j^{iσ}` that holds with or without RH; not to be re-run.
- NEG (`brandt_lp`, §7.12.12, done): lifting OpenAI's contract onto the Brandt rows gives θ = 1 under Deshouillers–Iwaniec
  (exact ℚ certificate `θ ≥ (1+s)/2 + r(½ − z)`, z ≤ ½); θ as a function of the sieve exponent is `(1+s)/2`, and every target
  below 1 needs `s < 1`, below the sieve's diagonal; the window and the dual exclude each other; the symbol floors do not
  apply but the dimension wall is stronger; `brandt_low_bound`'s sorry is RH-strength; the gap note §4c verdict stands.
- TEST (`level_explicit`, §7.12.10, done): the η level's own explicit formula equals L(η)'s term by term (3e−13 check at
  σ = 1); conductor `p/N₀ = |D|` exact (106.4/107.6/107.8); Γ pair differs by `(1−s)`; the dual remainder `1 + R(2−s)` carries
  the second comb copy and the Γ-shift; zeros of Λ_S at Re s ≈ −7.5…−8.6 violate `TowerProbe.visible_zero_le`'s `0 ≤ β`;
  the band −3 < Re s < −0.99 uncertified; W1 is a related but different object (correction of §7.13's wording).
- NEG (`gram_dual`, §7.10 K2′, 20:00 EDT): the Gram candidate with the Fricke-dual orbit at frequency `log(m/N₀)` does not
  reproduce `Q_η` (0.88–1.00) or `Arch_108` (0.98–1.00); the dual part is indefinite and 100–900× the direct part; controls
  behave. The Gram route is closed for the dual as well; K2 stays closed.
- PROVED (Lean, 2026-10-24 ~23:50 to 2026-10-25 ~00:50, §7.10 L3a–L3e, §7.12.14): `ArgumentPrinciple` (the residue theorem on a
  rectangle, Mathlib only), `LevelExplicitEdges`, `LevelExplicit` (the finite-height explicit formula and the level's window
  form = its zero sum), `LeftEdge` (no assumption left), `PhotonLevelExplicit` (`visible_on_line_of_κ`, the per-level
  certificate). `Bridge/All.lean` aggregator; `lake build OAI.Bridge.All` 13,886 jobs clean. Two agent findings that changed
  statements: `LevelZeroSum` cannot encode "no pole" (ghost functional explicit); the tower's `analytic` field makes `Ξ_k`
  pole-free while the Sage `Ξ_p` has poles at 0 and 1 (the `s(s−1)Ξ` variant adds a rank-2 piece, not formalised).
- PROVED (Lean, 2026-10-24 ~22:00–23:35, §7.10 tracks L3 (prime side), L4, L5, L6, L8, L9, L10, L11): `PontryaginPencil`,
  `PencilGaps`, `VisibleZeros`, `LocalWeil`, `KreinLanger`, `FreeItems`, `Discharged`, `LevelLogDeriv`; the clean-toolchain
  ports. `ArchIntegrable` and `TailTheta` discharged. Wiring report 2026-10-24 night: 126 targets, 5 closed (unchanged in
  count), the discharged hypotheses gone from the primed consumers. Full Bridge + RHProof build 13,906 jobs clean.
- PROVED (Lean, Sonnets, §7.10 track L1–L2, 2026-10-24 ~21:55): `BrandtProbe/DualConductor.lean` (`F_eq_conductor_form`:
  the η level's conductor is `q/N₀`, on `Re s < −½`; `completed_swap`; the dual Dirichlet series) and `ScatteringChannel.lean`
  (W1's bound `|δ_p^± + log p/π| ≤ 3 log p/(π√p)`), both no sorry, standard axioms, compiled by the parent.
- FIX/TEST (`total_positivity`, §7.12.11, done): the author's framing "RH = the Pólya kernel is PF∞" was wrong (a PF∞
  kernel's transform has no zeros); every kernel fails at a small order as it must (Φ at PF₅, L(η) and the η rows at PF₄,
  the trivial row at PF₃; the η rows' failure is L(η)'s own shifted by ½ log N). The correct total-positivity form is the
  Toeplitz/Jensen hierarchy (ASW/Edrei): all 126 Jensen polynomials hyperbolic and Toeplitz minors ≤ 6 nonnegative for
  Ξ, Λ_η and both rows at 5003, 20021: consistency, not a mechanism. Recorded: the amplituhedron is not in the thesis
  (3_synthesis l.1051); Plücker relations alone exclude nothing (`Corner.lean`).
- FIX (2026-10-24 ~20:45, Tom): `weight_aspect` item (2) compared the family sum `Σ_f w_f W_{L(f)}` (conductor p) with
  `W_η`, not the level's own function. `forward_zeros` T2 shows the η level's zero count (39/40/41 to height 40) matches
  conductor 108, the trivial row's (65/74/80) conductor p: the Fricke dual's vanishing window cancels `log(p/N) = log 108`
  … i.e. the effective conductor of the η level is `p/N = |D|`. The archimedean place of L(η) is on the level, carried by
  the dual side. K3 reopened; `level_explicit/` test launched. **Already done before tonight and not connected:** thesis
  W1 (2026-09-02ll: level-p scattering channel = its own conductor divergence `−(log p)/π + O(log p/√p)`, closed form,
  theorem-grade); Bridge `PhotonRenorm` (dual side subtracted, polar terms cancel at ε = −1), `SymmetricLevels` (the
  Γ-factor and conductor normalisation as the zero-free `g`), `TowerProbe` (the level's own explicit formula); Sage:
  thesis `70_poisson_dual_is_fricke`, `12`, `247`, `198`, `211`, `277`, `371`; Bridge `photon_renorm(.signal).sage`,
  `afe_test/afe_zeros.sage`, `photon_xi_count/local.sage`.
- NEG (`weight_aspect`, §7.12.10, track K3, done, **for the family sum only; see the FIX above**): the pencil is exactly the Eichler–Selberg weight kernel (symbolic, k ≤ 60;
  trace formula 240/240), but weight 1 is not in it (`p₁ ≡ 0`); no nonnegative combination over k ≥ 2 reproduces `arch108`
  (residual ≥ 0.075, all weight at k = 2); `arch108` is the k = 1 kernel; `W_row/6 − W_η ≻ 0` and grows with p (conductor
  term = log N to 0.007); **golden primes do no better than controls** (167: 0.1697 vs 173: 0.1724; one smooth curve in
  log p). The archimedean place of L(η) is outside the Brandt family at every weight.
- DECISION: `RowSieve`, `brandt_low_bound`, `brandt_high_bound` shelved; the inverse-probe design replaced by the forward
  route (§7.9). Pending here: pentagonal rows (`pentagonal_rows/`), the transcript register.

### 2026-10-25 (this repository; compute/receipts/2026-10-25_dh_control/)
- TEST (`dh_control`, off-line-zero controls for the window form κ and the box count; VERDICT positive; a Python/mpmath run under Sage 10.9 by a Sonnet agent, packaged without rerunning): the window form's κ reports off-line zeros exactly when the span's frequency reach resolves them. Epstein control c = 1/2 (first off-line pair 0.8338 + 15.407i): κ(Q) = 2 and n⁻(W = Q + Pole) = 1 on the 16-cosine span at N = 46, 185, 463 (60 digits), against ζ_K κ = 1, n⁻(W) = 0 and L(χ₋₄)L(χ₅) κ = 0 on the same span; the negative direction is the off-line pair (zero side 0.5275 line − 0.6225 off-line = −0.0950 = the eigenvalue); the 6-function thesis span does not see it (κ = 1). Epstein c = 3 (20 off-line pairs below 100, first 1.875 + 3.66i): κ = 6, 7, 7 (cosine, 60 digits), 3, 3, 3 (thesis). Davenport–Heilbronn has exactly two off-line pairs below 130, 0.80852 + 85.69935i (δ = 0.309) and 0.65083 + 114.16334i (δ = 0.151), far above the standard spans' reach (24.6, 18.1, 15.4): κ(Q_DH) = 0 there is **no information, not detection**; a 7-cosine span centred on 85.7 gives one negative square, lowest eigenvalue −1.11 / −1.63 / −2.95 at N = 100 / 185 / 463 (+0.41, not detected, at N = 46), with χ₋₄, L(χ₋₄)L(χ₅), ζ, ζ_K positive on the identical span and negative squares only for centres in [82, 90] (and the 114.16 pair at N ≥ 185); box versus line (`photon_xi_count` method): N_box − N_line = 2 exactly in [80, 100] and in [100, 120], 0 in [0.3, 80], 2 per off-line pair for Epstein c = 1/2 as well, and the close-pair grid failure of `PHOTON_RESULTS.md` reproduced (L(χ₋₄)L(χ₅), zeros 0.036 apart, missed by the 0.05 grid, found on 0.004). Explicit-formula gate E passes (relative difference 1e-13 to 1.6e-5 over the 13 cases, off-line zeros entering through ĝ at complex τ), and the baselines reproduce the existing receipts (ζ 1, η 0, ζ_K 1). **Validates:** the instrument is not blind to off-line zeros inside its reach, and its κ = 1 / 0 for ζ / L(η) is not an artefact of insensitivity to zero position. **Does not validate:** anything about zeros beyond a span's frequency reach (no information there); κ = 0 or 1 is only consistent with RH, never a proof of it; the targeted span was chosen knowing the zero (the scan over centres is the specificity control); N = 185, 463 at 60 digits use one quadrature level; no zero lists for ζ_K and L(χ₋₄)L(χ₅); the register's DH exponent claim ("R(½) ~ N^0.31, exponent about 0.81") was **not** run. Record: `compute/receipts/2026-10-25_dh_control/` (`RUN.md`, `RESULTS.md`, `log.txt`; code `compute/sage/dh_control.py`, `compute/sage/dh_control/`; index `compute/INDEX.md`).
- FIX: the two register items "Never run: the Davenport–Heilbronn controls (10-20 16:34, 10-22 22:30)" (§8 preamble above, and §7.12 l.2070) are now run: result and limits in the TEST item above and in the receipt. The preamble sentence is left as written (the register is by date and is not rewritten); this item supersedes it.
### 2026-10-25 (this repository; compute/receipts/2026-10-25_dual_remainder/)
- NEG (`dual_remainder`, receipt `compute/receipts/2026-10-25_dual_remainder/`, branch `exp/dual-remainder`; the dual-remainder form of "the one connection not established", §7.13 last paragraph, §7.14; `dag/plans/2026-10-25_kappa_to_rh_assessment.md` §4 item 1): at p = 5003 (N = 46) the η level's own pole-free window form is not positive. Inertia (n₊, n₀, n₋) of Q_η / Q_level / R_level is (16,0,0) / (13,0,3) / (9,0,7) on the cosine span and (6,0,0) / (4,0,2) / (3,0,3) on the thesis span, λ_min(Q_level) = −1.53e13 and −1.52e12 (κ = 3 and 2), against the prediction κ(R_level) = κ(Q_level) = 0; two independent evaluations agree to 4e−6 (the binned formal log of 1 + R in 400-bit arb, converged over 2^17–2^19 bins, and a contour shift to Re w = 5 minus 34 located far zeros of P_D), R_level equals −comb_D^rem to 1e−11, and Q_η reproduces `pontryagin_index`'s 60-digit spectra to 4e−20. The cause is the far-left zeros of Λ_S (Re s down to −18.2): a window test function grows like e^{|β−½|L/2} off the line, so the one zero at −12.20 + 145.6i weighs 8.3e13 on the cosine span, and the most negative directions are not the mirror mode (cos 0.28 / 0.39). The dual-remainder form is therefore refuted as a statement uniform in p ("a remainder that stays positive on every window"), the far-left zeros of the finite level make its full window form the wrong object, and what survives is the strip-restricted part (level strip zeros minus L(η)'s, same height cut), which is indefinite and shrinks with p (cosine λ_min −1.66, −0.28, −0.0072 at N = 46, 185, 463): a statement about that part is the pinning of the level's strip zeros to L(η)'s, a restatement, not a mechanism. Not computed: Q_level and R_level at N = 185 and 463 (the binned dual's window coefficients do not converge in budget, 2e132 → 3e164 across binnings at 20021), so no p-trend of the full form is measured.
- FIX (`dual_remainder`): the record's far-zero list for the η level at 5003 (`level_explicit/dual_5003.json`, one zero) was incomplete: its Im ≤ 120 scan is right, but 34 zeros of Λ_S with Re s in [−18.2, −3.3] lie below Im 3500 (1 → 34), and the zero side built from the record's list misses Q_level by four orders of magnitude; and the centre-½ pairing is ρ ↔ 1 − ρ̄ (reflection across the test function's centre), not 2 − ρ̄, which maps Z(Λ_S) to Z(Λ_D) and does not enter the formula. A constant-term bug (log(2 + R)) in the first runs was caught by the contour check; those runs are quarantined in the receipt and used only for their dual-free pieces.

### 2026-10-26 (this repository; `dag/plans/2026-10-26_dual_remainder_audit.md`)
- FIX (audit of the `dual_remainder` NEG by a fresh Opus, Tom: "figure out if you made a mistake and the connection needs
  to be massaged"): the computation stands (two routes agree on every eigenvalue; the spans are `pontryagin_index`'s; the
  far-left zeros are genuine, `|1 + R| ≈ 9e−15` at two of them, and they lie inside the Lean rectangle: the constructive
  `Aleft` is ≈ −148 at 5003, every zero has Re s > −27.5). What was wrong is two sentences of the record: row 6's "the
  level's own explicit formula equals L(η)'s term by term" and the κ assessment's "the per-level form on windows is L(η)'s
  Weil form" hold only for Gaussian-type test functions, which kill the far-left zeros; on window-supported test
  functions the finite level's form is decided by its far-left zeros and is not L(η)'s. Wording corrected in the
  assessment. Further corrections: the Lean `Qlevel` is centred at Re s = 1 (the level's own line), not ½, and
  `Qlevel_self_re_nonneg` has no η case; "the strip-restricted part is indefinite" describes the difference Z_strip − Z_η
  (the strip-zero form itself is positive on the standard spans only because they do not resolve the level's off-line
  strip zeros at Re 0.53–0.56, heights 7–11); "R_level = −comb_D^rem to 1e−11" is a size statement, not an identity; the
  third negative square of Q_level (−56.4) comes from unlocated zeros left of Re w = 5, κ = 3 robust. Massaged forms,
  all classified: centred Gaussians, positive at every level and implying nothing about zero location; modulated
  Gaussians, negative at 5003 (−6.0e17 at the far zero's height) and Weil's criterion in the limit; strip- and
  front-restricted, the pinning; centre 1, indefinite from the strip zeros alone; the log-derivative identity, already Lean,
  no sign; positivity of D(n)/D(N₀), false (3566 of 6987 negative); 1 + R zero-free on Re w > 1, false; zero-free on
  1 < Re w < 3/2, GRH's right half. **No massaged form is both new and strong enough; the archimedean transfer has to be
  stated on the strip or below the front, where it is a restatement.**

### 2026-10-26 (this repository; compute/receipts/2026-10-26_hecke_generator/)
- NEG (`hecke_generator`, receipt `compute/receipts/2026-10-26_hecke_generator/`, branch `exp/hecke-generator`; §7.10 track L7 "look for a v", stopped 2026-10-24 before any fit was run, and L8; a Sage/numpy run by an Opus agent, packaged without rerunning): the window kernel's Krein–Langer generator does not lie in the Hecke algebra of the Brandt module, in any form tried, at p = 167, 1013, 5003. The kernel K_η (Gaussian-smoothed, ε = 0.2) equals arch − comb to 1e−15 at every level and has an exact Krein–Langer realisation on every span (d = 3e−12 on V₄₆ at 5003), but that realisation is built from the zeros and is automatic; the generator's commutators with T(2,3,5,7) sit at r̄/√(2/m) = 0.99–1.03 against 0.98–1.02 for a random Hermitian operator with the same spectrum, its distance to the commutant is 1.000 on V_N (the compressions' commutant is the scalars) and 0.967 / 0.995 / 0.999 on the cyclic space against 0.93–0.999 random, and its projection residual onto span{T(n)} is 0.95–1.00 and does not fall from N = 9 to 46. The one form in which "in the Hecke algebra" holds, the full algebra on the cyclic space (diagonal by multiplicity one, so membership up to gauge is spectral masses = Gross weights), fits to 0.002–0.004 at 1013 and 5003 but random masses fit 0.002–0.007, so it is vacuous, and the window span {T(n) : n < N} fits only to 0.12 (1013) / 0.19 (5003), with the true Hecke eigenvalues no better than fake Sato–Tate ones (0.186 against 0.145–0.210 at 5003, equal search effort). W1 in numbers: in the pencil Π₁ (trivial row) the kernel's ghost is exactly the pole (β = 0.500, c = e^{ε²/4}), whereas a Hecke element's only ghost is the photon, of pencil mass −36(q−1)²/((p−1)[e₀,e₀]) = −0.0024 at 5003 (q = 2), about 500× lighter than the ≈ −1.2 needed (Hecke-member fit 0.79, equal to the random-mass control); and W neither commutes nor anticommutes with the fitted generator (as a random operator) while every Hecke element on the cyclic space commutes with W. Not run: p = 20021 (its cached Fricke fails W T_q = T_q W, and T_q for q < 185 at H = 1669 is outside the budget), so 167 (N = 1, no window identity) and 1013 (short window, L = 2.2) are only supporting and 5003 is the one honest window; the misfits are upper bounds from local optimisation at equal effort, not certified minima, and gauge minimisation was non-discriminating (local minima, the true ham₂ in a random gauge included); ε = 0.2 smoothing leaks the comb past n = N by ≈ 2.3×; the Toeplitz minors (orders 5–6 fail already for the Gaussian-weighted zero measure) and the determinants (the trivial Hadamard identity) are structural comparisons only.

### 2026-10-26 (this repository; compute/receipts/2026-10-26_kappa_resonance/)
- NEG (`kappa_resonance`, receipt `compute/receipts/2026-10-26_kappa_resonance/`, branch `exp/kappa-resonance`; hint H16 "Prime are resonances.. so the window s make sense" with H15 and H14, hints register C1, §0.5; a Python/mpmath run under Sage 10.9 by an Opus agent, packaged without rerunning): the eigenvalue features of the pole-free window form Q = arch − comb are not at L = log(prime power), the DH threshold is the instrument's, and the mirror mode is the pole at every L. On two exactly fixed-shape 16-cosine spans (cos² taper S_T, untapered S_0), L ∈ [0.5, 7] in steps of 0.005 (1301 windows, 27 forms each, 80 digits), the interior minima of ζ's near-zero eigenvalue λ₂ for L ∈ [1, 3.6] (28 / 29 of them) have median distance 0.043 / 0.044 to the nearest log p^k against 0.040 for uniform random points, and the true comb ranks 10th / 6th of 11 against ten shuffled combs (the pre-registered test needed the top two); the avoided crossings (445 / 449) rank first but sit at the uniform level (0.039 / 0.043), and the nine sharp ones on S_T have 4 within 0.02 of a log p^k against a 26% uniform rate (P(≥ 4 of 9) ≈ 0.24). What is true is mechanical: every comb entry puts a kink into every eigenvalue track (the near-zero ζ eigenvalues jump 4–19× the background at prime-power entries, because they are 1e−20 to 1e−65), and Davenport–Heilbronn, which has no Euler product, kinks harder at its composite entries 6, 12, 14, 18 (slope jump 1.3–9.7) than at its prime-power entries (0.3–2.6): the resonances are the comb's entries, not a property of primes. The DH threshold is a resolution threshold: on spans centred on the off-line heights κ goes 0 → 1 once per off-line pair by a transversal zero crossing (dλ/dL = −0.8 to −3.0) at L = 4.533 / 3.944 / 4.046 for the 85.70 pair (cos² taper / untapered / dh_control's β instrument rerun in L; dh_control's bracket N = 46–100 holds) and 5.304 / 4.572 / 4.658 for the 114.16 pair (bracket N = 100–185 holds), moving 0.6–0.7 in L with the taper, at the L where the off-line rank-2 term, along the crossing eigenvector, cancels the line-zero Gram (v·G_line·v = −v·S_off·v = 0.72–0.73 for 85.70, 0.23 for 114.16); at L ≈ 4–5 DH's comb has an entry every 0.01–0.02 in L (343 of its 548 entries at composite n), so "at a log n" carries no information there, and on a fixed-shape span the reach 2π·15/L falls with L, so "where the reach first covers 85.70" is ill-posed. The mirror mode is the pole at every L: ζ's single negative eigenvector overlaps m(u) = cosh(u/2) on the window with cos ≥ 0.984 at L = 0.5 and ≥ 0.9999 by L ≈ 4–5, and λ₁ = −R_pole·Φ with the pole's own Rayleigh quotient R_pole and Φ ∈ [0.906, 0.99999] (S_T), [0.909, 0.9992] (S_0), 1 − Φ falling from 0.09 to 1e−3–1e−5 by L = 4–6. Not run or weak: the 6-function thesis span; the feature test exists only for L ≤ 3.6 (above it the log p^k are denser than any feature width); 44–78% of the shuffled ζ positions stay on prime powers at small L (η: 20–100%) and the shuffled combs have O(1) eigenvalues, so the control is weak and kink sizes are not comparable; the DH crossings were bisected, the controls' by interpolation on the grid.
- TEST (`kappa_resonance`, same receipt; hints H15 "yes like 2d naviar stokes" and H14 "Its the photon.. it perfectly colour balanced"): κ conservation is consistent with the hint and automatic. κ(Q_ζ) = 1, κ(W = Q + Pole) = 0, κ(Q_ζ on M0⊥) = 0, κ(Q_η) = 0 and κ(Q_DH) = 0 on the standard spans at all 1301 window lengths on both spans (80 digits; 66 windows recomputed at 120 digits agree to 3.4e−16 relative, no sign differences; smallest eigenvalues 1.1e−58 (ζ, Q), 4.0e−65 (W), 1.1e−22 (η, λ₁) resolved), with the explicit formula Q + Pole = Σ 2 Re ĝĝ holding on S_T to 8e−17 (ζ, 2000 zeros), 1.8e−12 (η, 700 zeros) and 7e−10 (DH, both members of each off-line pair) at L = 2.5 and better at 4 and 6 (on S_0 the residuals, 1.8e−3 / 2.4e−2 / 2.8e−2, are the 1/γ tail of the truncated zero sum); DH on the standard spans is κ = 0 for L > 1.1, no information (reach 2π·15/L < 85.7). The conserved quantity is an integer and nothing continuous is conserved (λ₁, R_pole, Φ all vary): the index excess κ(Q) − κ(−Pole) is 0 for ζ and L(η) at every L and goes 0 → 1 for DH at its threshold, and κ = 0 on the pole-blind compression throughout. "Changes only through an eigenvalue crossing zero" is a theorem for any continuous pencil with positive Gram and holds for every control alike; its content is where. Controls: with the comb removed κ_ζ rises 1 → 7 in six crossings spaced 1.00–1.03 in L (2π/τ₀ = 0.999, τ₀ = 6.29 the root of ζ's arch kernel; first at 1.272 / 1.239) and κ_η 0 → 1 (at 2.50 / 2.43), so the arch alone adds one negative square per unit L and the true comb cancels all six, to ~1e−60 in 15 directions; the same comb values at shuffled positions give 149 / 149 crossings for ζ over ten seeds (κ_ζ up to 8–10, from L ≈ 0.9–2.1) and 23 / 25 for η (κ_η 2–3, first at L = 2.95–4.53). Stated as what it is: the "vortex-stretching term" is the off-line part S_off of the zero side in Q + Pole = G_line + S_off (G_line the Gram of the line zeros, ≥ 0 throughout, λ_min ≥ 3e−5), so with no off-line zeros κ = κ(−Pole) is conserved and with them it rises where S_off outweighs G_line on the span (DH, above); this is the explicit formula restated, not a new invariant, and the colour balance (the comb cancelling the arch's crossings) is RH-strength cancellation, not a per-prime mechanism this test can see. κ for ζ and L(η) at these heights is RH-verified territory, so the conservation is a consistency check, not a test of RH. The β instrument rerun reproduces dh_control (+0.413 / −0.333 against +0.414 / −0.334).
### 2026-10-26 (this repository; compute/receipts/2026-10-26_ward_identity/)
- NEG (`ward_identity`, receipt `compute/receipts/2026-10-26_ward_identity/`, branch `exp/ward-identity`; hints register C2 / H22 / H23, §0.4 item 2, §7.5 first bullet of "What fits together already", §7.9 "Photon line = principal row = Eisenstein"; a Sage/mpmath run by an Opus agent, packaged without rerunning): "Ward centering on the Brandt tower and the Grassmann counterterm are the same subtraction, the same subtraction in three coats" is refuted as an identity of Dirichlet series at p = 167, 1013, 5003: the three are three different operations on three different objects, and at every prime ℓ ∤ 6p their local factors are 0 / 1 − X / 1. (a) Ward centering (`PhotonWardCentering`) is additive and global, Z(s) − z(s)·I: it deletes the whole photon eigenvalue, not a pole, and the centred series C(n) = B(n) − σ₁^{(p)}(n)·I has C(1) = 0, C(6) ≠ C(2)C(3) and C(4) ≠ C(2)² − 2I (exact, 167 and 1013), so it is not an Euler product and has no local factor at any prime. (b) The Grassmann counterterm (`WardGrassmann`) is multiplicative and acts only on the ζ(s) half 1 − ℓ^{−s} of the photon polynomial (1 − ℓ^{−s})(1 − ℓ^{1−s}). (c) The photon renormalisation (`PhotonRenorm`) subtracts the functional-equation dual on the CM(−108) row; its E_ℓ is the photon polynomial shifted by +3X at ℓ = 2, 3, a property of the target L_* = L(η₀)·E, and E is not on the photon line (below). The per-prime forms differ too: on a cusp eigenform (the golden pair at 167, a degree-36 eigenform at 1013, the cubic x³ + x² − 2x − 1 at 5003, every ℓ ≤ 13) additive centering a_f(n) − σ₁(n), the mass shift μ = −(ℓ + 1) and the multiplicative centering L(f, s)/z(s) agree only at n = ℓ (each gives a_f(ℓ) − ℓ − 1) and differ at ℓ² and ℓ³; on the photon itself they give 0, 1 + ℓX² and 1. The H23 shift μ = −3 equals E at both 2 and 3 (E_ℓ = photon_ℓ + 3X) and equals the Ward subtraction ℓ + 1 only at ℓ = 2 (1 + 3X² ≠ E₃ = 1 − X + 3X²). The Ward-centred CM(−108) row G₀ − (216/(p − 1))σ₁ equals 6·coeff(L(η₀)E) at no tested n (5003: n = 1 gives 14898/2501, n = 2 gives −324/2501): the row carries E through its whole content on the window, not through its photon component, which is O(1/p). Not tested: H23's "det M: −¼ → 2" (no file defines M; TR l.758), only its λ-shift; the thesis's horizon-weighted coefficients on Ico 1 p (c(n) = n^{−s} was used; the T₁-only change, zero constant term and rank-one photon kill hold for any coefficient); at 5003 the p-factor (n ≥ 5003) is not reached and only 43-smooth n are tested, at 167 the CM window is p/108 ≈ 1.5 (no window identity); versions are not in the logs (Sage 10.9 by the agent's text).
- PROVED-NUMERICALLY (`ward_identity`, same receipt; exact symbolically in Sage, 60 digits in mpmath): the one exact identity joining bit 1 and bit 5 is (I) 1 − P^{1−s} = −(s − 1)·∂ₛK_{log P}(s), with K_L(s) = ∫₀^L (e^{(1−s)u} − e^{−u})/u du (`WardGrassmann.wardCounter`) and Z = (s − 1)ζ; hence the Brandt photon line Σₙ σ₁^{(p)}(n) n^{−s} = ζ(s)ζ(s−1)(1 − p^{1−s}) = −Z(s)·ζ(s−1)·∂ₛK_{log p}(s) on Re s > 2, and per prime photonPoly_ℓ(s) = (1 − ℓ^{−s})·(−(s − 1)·∂ₛK_{log ℓ}(s)) (symbolic, ℓ = 2, 3, 5, 7, 11, 13, 167). Checks: ∂ₛK_L(s) = −(1 − e^{(1−s)L})/(s − 1) and K_L(s) = Ein(L) − Ein((s − 1)L) (coefficientwise in s − 1 through t⁸) exactly; at p = 167, 1013, 5003 and s ∈ {3, 2.5 + i, 1.5 + 2i, 0.7 + 3i, 1.25, ½ + 14.134725i} the worst relative errors are 4.2e−61 (K, quadrature against Ein), 7.6e−60 (∂ₛK against the closed form) and 7.61e−60 for (I) itself. The photon line is the exact Hecke eigenvalue: λ(n) = (B(n)·𝟙)ᵢ = σ₁^{(p)}(n) for every i at every n tested (all n ≤ 10⁴ at 167, all n ≤ 2000 at 1013, 819 43-smooth n ≤ 2000 at 5003), and every Euler factor satisfies (Σ_k λ(q^k)X^k)·(1 − X)(1 − qX) = 1 (1229 primes q ≤ 10⁴ at 167, 303 primes at 1013, 14 primes at 5003; (1 − X) at q = p). Plainly: (I) is a tautology of the definitions once ∂ₛK is computed (differentiation under the integral sign); it is recorded because it is the only exact formula found that contains both the Brandt photon line and the Grassmann counterterm with every normalisation fixed, and it relates the level factor to the derivative of the counterterm, not to the counterterm itself: as P → ∞ on Re s > 1, −∂ₛK_{log P} → 1/(s − 1) (Frullani) while 1 − P^{1−s} → 1, so the level factor is a finite-cutoff, log-derivative form of the same pole, not the Grassmann product, and (I) is no evidence that the counterterm is "the same subtraction". The statements (W0 to W4 and this identity) are in `identity.lean.txt` in the receipt, uncompiled, a candidate for a future unit (not registered in `dag/nodes.yaml`; nothing in `Theorems/`).
- FIX (`ward_identity`; reconciled against the Lean 2026-10-26, `compute/receipts/2026-10-26_ward_identity/RECONCILE.md`): one clause of two map sentences is superseded, and the first version's claim that the map put E on the photon line is withdrawn. The inherited text of §7.5 and §7.9 is left verbatim (the register is by date and is not rewritten); this item supersedes only the clauses named. (1) Superseded: §7.5, first bullet of "What fits together already": "Same object in all three places: the pole at `s = 1`, which the Ward counterterm `exp(li(P^{1−s}))` turns into a zero (`WardGrassmann`) and which `PhotonWardCentering` subtracts as the T₁ coefficient", and §7.9, "Photon line = principal row = Eisenstein": "The pole at `s = 1` is what Ward centering subtracts and what the Grassmann counterterm cancels"; two clauses are overreach: that the finite-level Brandt photon line carries ζ's pole at `s = 1`, and that `PhotonWardCentering` subtracts it. The Lean facts that supersede them: the level factor's zero at `s = 1` is `PhotonRenorm.photonPoly p 1 = 0` (the fact behind `ward_one`), which cancels ζ(s)'s pole on the line; and `PhotonWardCentering` subtracts a finite real Ward moment Σ_{n∈Ico 1 p} c(n)·`wavePhotonEigenvalue`(p, n) at the T₁ coefficient, with no s, no Dirichlet series and no pole. The line itself, ζ(s)ζ(s−1)(1 − p^{1−s}), is forced by the `BrandtTower` fields (`T_level_pow_mul`, `photon_eigen`, `photon_level`: λ(n) = σ₁(p-free part of n)), a derivation from the fields and not a Lean theorem, and matches the Sage data at every tested n: z(1) = −(log p)/2 = −2.5589969…, −3.4603357…, −4.2588965… at p = 167, 1013, 5003 (to 20 printed digits, 60-digit mpmath), its only pole at s = 2 with residue ζ(2)(1 − 1/p) = 1.6350841…, 1.6433102…, 1.6446052…. In the receipt's Sage model the centred series Z(s) − z(s)·I removes the whole photon eigenvalue and moves that s = 2 pole onto every cusp line (L(f, s) − z(s) has residue −ζ(2)(1 − 1/p) at s = 2). The pole at `s = 1` that is a Lean fact belongs to the photon target (L(η₀) = ζ·L(χ₋₃), `PhotonEta0.photonTarget_eta0_L`; `PhotonLevel.completed`), to L_* = L(η₀)·E on the CM row (residue L(1, χ₋₃)·E(1) = (π/3√3)(3/2) = 3π/√108, to 8e−62; E(1) = 3/2 exact; in `PhotonRenorm` not removed but cancelled against its dual, ε = −1), and to ζ(s) in the Grassmann product (`tendsto_wardProduct`: limit 1/((s − 1)ζ)). (2) Withdrawn: the first version of this item said the map put E on the photon line. "ζ(s)ζ(s−1)·E is the photon line" was the brief's hypothesis, tested here as candidate (γ), and it fails at n = 3 at all three levels (σ₁(3) = 4 against 3; also n = 4, 6, 8, 12, 15, 16), while ζ(s)ζ(s−1)(1 − p^{1−s}) agrees at every tested n. The map does not say it: its §7.5 and §7.9 sentences cite `heckeL_photon_zeta` for the Brandt line (the level factor is `photonPoly N`) and `E_eq_photon_div_ward` for the CM(−108) target's factors at 2 and 3, which are separate objects, and "same object in all three places" there refers to the pole at `s = 1`, not to E. §7.2 bit 9 (`PhotonRenorm`, L_* = L(η₀)·E) is correct and already places E on the target side: no change. E lives on the CM(−108) row, G₀(n) = Σ_{i,j∈CM} B(n)ᵢⱼuⱼ = 6·coeff(L(η₀)E) on the window (n ≤ 9 at 1013, first failure n = 10; n ≤ 46 at 5003, first failure n = 48), with photon component 216σ₁(n)/(p − 1) exactly, and no cusp eigenvector has a(2) = 0, a(3) = 1. (3) The register's H23 reading: "the Ward step is the mass shift μ = −3" is `PhotonRenorm`'s E at 2 and 3 (E_ℓ = photon_ℓ + 3X, `heckePoly_two`, `heckePoly_three`), not the Ward-centering subtraction ℓ + 1 (equal only at ℓ = 2, and only in the coefficient of ℓ); H23's "det M" is not reconstructible. (4) The li sign: the docstring identity e^{K_{log P}} = exp(li(P^{1−s}))·e^{E₁(log P)}/(s − 1) in `WardGrassmann` holds only for real s > 1 with the real-Ei convention; continued analytically (Ei entire) its sign flips (relative error exactly 2.0 at every non-real s), so the entire li-version R_P tends to −1/ζ(s) off the real axis (|R_P + 1/ζ| = 3.7e−7 at s = 1.5 + 2i, P = 10⁵; |R_P^li − 1/ζ| = 2.43 there), and the +1/ζ of `grassmann_ward` is a statement for real s > 1; it is invisible in |R_P|² means, and the Lean `wardProduct` (primes < n, counterterm K) is unaffected (|R − 1/((s − 1)ζ)| = 4.9e−7 at s = 2 and at 1.5 + 2i, P = 10⁵). (5) Wording note on §7.11, first bullet: the series over the primes ≠ N is (1 − N^{−s})(1 − N^{1−s})·ζ(s)ζ(s−1) on Re s > 2 (`heckeL_photon_zeta`); without the level factor, ζ(s)ζ(s−1) is `photon_LSeries`, the bare σ₁ series, which has no Brandt object. Record: `compute/receipts/2026-10-26_ward_identity/` (`RUN.md`, `RESULTS.md`, `RECONCILE.md`, `log.txt`, `identity.lean.txt`; code `compute/sage/ward_identity.sage`, `compute/sage/ward_identity/`; index `compute/INDEX.md`).
### 2026-10-26 (this repository; compute/receipts/2026-10-26_sector_split/)
- TEST (`sector_split`, receipt `compute/receipts/2026-10-26_sector_split/`, branch `exp/sector-split`; hints register H14 "Its the photon.. it perfectly colour balanced" and H10 "zeros moving to ½" with H6, H31, H7, H42, H2, H5, H35, §0.5, proposal written before the run; a Sage / numpy / mpmath run by an Opus agent, the exact part (part 0) rerun at packaging and byte-identical, parts (A) to (D) packaged without rerunning): the η row of the Brandt level p, split by the Fricke involution W = B(p) into x^± = ½(1 ± W)x_η, satisfies S = S⁺ + S⁻ and D = S⁺ − S⁻ with S(n) = Σ_f w_f λ_f(n), w_f ≥ 0, Eisenstein weight 0, Σ w_f = 6 and D(n) = Σ_f w_f a_f^W λ_f(n), line by line in exact arithmetic at p = 167 and 1013 (W² = 1, W commutes with T_q and is self-adjoint, ⟨x⁺, x⁻⟩ = 0, orbit weights rational and ≥ 0, factors matched to Sage's modular-symbols newforms by the T₂ polynomial) and numerically at 5003 (float64 eigenbasis from q ≤ 43, 2.7e−12 on 1936 smooth n), 20021 and 50021 (rows only), **with one sign corrected: the eigenvalue of the Brandt W = B(p) on a newform is a_p = −w_p = +ε_f, not −ε_f** (167: factors (dim 2, W = −1, w_p = +1) and (12, +1, −1); 1013: (36, −1, +1) and (48, +1, −1)). The sectors' functional equations, measured by A-independence of the split Mellin integral at all five levels, are Λ⁺(2 − s) = +Λ⁺(s) (error 5e−18 to 3e−17 against 0.97 to 1.9 for the wrong sign) and Λ⁻(2 − s) = −Λ⁻(s), so **Λ_S(s) = +Λ_D(2 − s) with D as Sage stores it**; the minus in the Lean (`completed_swap`, `theta_dual_fricke`) and in the derivation corresponds to D_Lean = −D: the Lean is not wrong, the convention differs. The forced central zero is in the W = −1 sector: Λ⁻(1) = 0 to machine zero at every level, and Λ⁺(1) = Λ_S(1) = 11.43, 24.64, 55.02, 110.07, 173.98. Gross's trivial row (the W-fixed vector e_D) has weight exactly 0 on the W = −1 forms, the L(f, 1) = 0 forms (0 exactly at 167 and 1013, 3.4e−24 at 5003); the η row is photon-free with w_f ≥ 0, Σ w_f = 6 and mass 3 / 3 on the two root numbers (automatic: D(1) = ⟨P_η, WP_η⟩ = 1 + ω + ω² = 0), and S⁺ = S⁻ = 3a_η(n) exactly for n ≤ N at all five levels, so the dual window D(n) = 0 is the colour balance. On Re s = 1, **Λ⁺(1 + it) = Re Λ_S(1 + it) and Λ⁻(1 + it) = i·Im Λ_S(1 + it)** (the other part 0 to machine precision): the two colours are the real and imaginary parts of one function on the level's line, and the unnamed pair (A, B) of `forward_zeros` §3 is this pair.
- NEG (`sector_split`, same receipt; parts A and D): the sectors do not carry L(η)'s zeros, and "a positive combination with one root number is Davenport–Heilbronn above the front" is not seen. Every zero of Λ⁺ and Λ⁻ in 0 < Re s < 2, 0 < Im s ≤ 40 is ON Re s = 1 at all five levels: 44 / 43, 55 / 55, 65 / 65, 74 / 74, 80 / 80 at p = 167, 1013, 5003, 20021, 50021 (boundary winding 44.000 … 80.000, none off the line), against L(η)'s 41 and the conductor-p smooth counts 44.7 … 81.0; none lies at ½ + iγ_η or at 1 + iγ_η (median distance to the nearest γ_η 0.19 – 0.26, mean spacing 0.50 – 0.93). The sector zeros are pinned to the phase of 6Γ(1 + it)(√p/2π)^{1+it}L(η, 1 + it), the zeros of its real part (Λ⁺) and imaginary part (Λ⁻), one-to-one, up to a front that grows with p (first sector zero further than 1e−6 from its prediction, Λ⁺ / Λ⁻: 5003 0.69 / 5.77, 20021 6.50 / 19.11, 50021 14.5 / 38.3; at 1013 the first zero is already off by 4e−3, at 167 none is pinned); the W = −1 sector tracks L(η) longer because the window-edge error is real to leading order on Re s = 1 and so moves the zeros of the real part first. The structural claim is NEG up to t = 40 across 44 sectors (2 η sectors × 5 levels and 34 control sectors of 17 random photon-free vectors at 167, 1013, 5003): every sector has all its zeros on its own line Re s = 1 at the conductor-p count, far above the fronts as well (deviation from the L(η)-phase prediction ≤ 0.36 at 167, ≤ 0.0038 at 50021); if Davenport–Heilbronn zeros exist for these sectors they lie above t = 40. The trivial row is one sector: Λ⁻ ≡ 0, FE sign +1, all zeros on the line (44 / 44, 55 / 55; `forward_zeros`: 65 / 74 / 80).
- TEST (`sector_split`, same receipt; parts B and C): interlacing of A(t) = Λ⁺(1 + it) and B(t) = Λ⁻(1 + it)/i on (0, 40] fails only at 167 (window N = 1): 12 failures (15.25, 16.09, 20.05, 20.89, 24.78, 25.26, 29.63, 30.41, 33.88, 34.74, 38.49, 39.16) exactly bracketing the six zeros of Λ_S with Re ≥ 1 (1.064 + 15.36i, 1.039 + 20.10i, 1.023 + 24.80i, 1.095 + 29.71i, 1.033 + 33.91i, 1.012 + 38.53i), where d/dt arg Λ_S(1 + it) goes to −80.3. There is no failure at 1013, 5003, 20021, 50021 (minimal gap 0.42, 0.74, 0.75, 0.79 of the mean spacing; minimal phase derivative 1.5, 2.3, 3.0, 3.4), and none at the collided pairs 11.25 / 11.33 (5003) and 15.70 / 15.86 (20021): ten and twelve sector zeros alternate across them; the pairs are zeros of the photon level Ξ_p, a different function. Interlacing is not produced by the window: random photon-free controls interlace too (5003: 4 of 4) and fail at 1013 on 4 of 7 supports, always at a zero of their own Λ_S with Re > 1; what the η window does is keep Λ_S's zeros off the line (max Re 0.903 at 1013 and 0.716 at 5003, against 0.946 – 1.031 and 0.888 – 0.953 for the controls), the CM-specific content being S/6 = a_η on the window, the pinning. Hermite–Biehler across the level's line is therefore the interlacing of the two colours, and it is generic for photon-free Brandt vectors at these heights. The squeezed Möbius-inverse signal (`tighten.sage`'s statistic; the row reproduces 0.255, 0.337, 0.407, 0.468 at N = 9, 46, 185, 463 against 0.26, 0.34, 0.41, 0.47) of the two sectors climbs at the same rate (Λ⁺ / Λ⁻ exponents 0.30 / 0.26, 0.23 / 0.36, 0.44 / 0.46, 0.53 / 0.52; μ⁺ = μ⁻ = μ_L for n ≤ N), but **neither sector's signal is 1/L(η)'s**: the median relative deviation is 0.57 – 1.56 at every level and does not shrink with p, against 0.44, 0.38, 0.087, 0.0026 for the row; the exponent at T = 0 is 0.99 – 1.07 for both sectors against 0.45, 0.28, 0.20, 0.16 for the row; the sector zeros are not resolved in T (Spearman |ρ| ≤ 0.11 at N ≥ 46, ≤ 0.31 at 167 and 1013). Read plainly: L(η)'s zeros are **produced by the balanced sum** (the zeros of Re + i·Im, a phase phenomenon) **and carried by neither colour**; "zeros moving to ½" is a property of the sum, not of a sector. Observation, untested (H58): at 167 the η vector puts exactly half its mass on the golden pair (the ε = −1 sector), with weights (3/2)(1 ± 1/√5) = 2.1708, 0.8292, where Gross's e_D puts 0. Not run or weak: heights ≤ 40 only; no Sage modular-symbols match at p ≥ 5003 (20021 and 50021 rest on the sectors' FE signs, and their W is the A-independence choice of `rows_afe.sage`); the controls stop at 5003 (no W cached at 20021) and are few (17 vectors on 11 supports, "4 of 7 at 1013" is a count, not a rate); the Gross weights were not compared with L(f ⊗ θ_η, 1)/⟨f, f⟩ (the central-value identity of H42 / §0.4 item 3); neither `FrickeParityGram` nor the explicit-formula conductor channels were evaluated (H35); the rows at 5003, 20021, 50021 were read from new-physics, not copied. Record: `compute/receipts/2026-10-26_sector_split/` (`RUN.md`, `RESULTS.md`, `proposal.md`, `tables.md`, `log.txt`, `data/`; code `compute/sage/sector_split.sage`, `compute/sage/sector_split/`; index `compute/INDEX.md`).
- FIX (`sector_split`): the map has **no clause that states the sector sign as "W eigenvalue = −ε_f" and none that puts a W-sector's zeros at ½ + iγ**; searched §0 and §2 to §7 (line numbers below are this file's at 3ef07ce, before this entry) for "sector", "W = ±1", "Fricke", "ε_f", "interlac" and "Davenport" and read each hit: both readings were the brief's, not the map's, so nothing is superseded on those two counts. Two things are not clauses to supersede but must be read with the correction. (i) §7.12.10, l.2392, "`Λ_S(s) = −Λ_D(2 − s)` with `D ≠ S`" is the Bridge's convention (D_Lean = −D); with D as Sage stores it the sign is + and §7.12.10 (i), "the measured Fricke symmetry is `Λ_S(s) = +Λ_D(2−s)` in the Sage normalisation", already says so; this run measures + at five levels and gives the reason (W = B(p) has eigenvalue +ε_f on a newform, so the root-number-(−1) sector is the W = −1 sector, which is also what §7.12.15's "the Möbius-fermion sector is its `−1` eigenspace" and "the golden pair … as the root-number −1 sector" use). (ii) The zeros of the η row at ½ + iγ_η (§7.5 step 2, "the η zeros pinned to `½ + iγ` inside the front"; §7.11) belong to Λ_S, the sum, and are not changed. **One clause the run does supersede, because it is the same sector fact:** the map's "one root number" for the level's own function. Quoted: §7.5 Potentials, "The level weights `w_f = |⟪P_η, f⟫|²/‖f‖²` are nonnegative and are central values `L(f ⊗ η, 1)` up to explicit factors; only one root number appears" and "This makes `𝒮_p(s) = Σ_f w_f L(f, s)` a positive combination with a common Γ-factor and sign"; §7.5 step 2, "a positive combination (Gross–Waldspurger, `w_f ≥ 0`, one root number) of entire weight-2 L-functions with a common Γ-factor"; §0.4 item 3, "nonnegative with one root number" and "a positive combination of `L(f, s)` with a common sign, the Davenport–Heilbronn shape that the collided pairs show"; and the same wording at §7.9 l.1533 ("`w_f ≥ 0` (Gross–Waldspurger), one root number only"), §7.10 l.1586 ("`w_f ≥ 0`, one root number, `θ_S^c`") and §7.11 l.1983 ("weights nonnegative with one root number (measured exactly at 167/197)"). What was measured on 2026-10-18 is that Gross's vector e_D has zero component on every root-number −1 orbit, and that is confirmed here with exact numbers (weight 0 on the W = −1 forms at 167, 1013, 5003). It does not carry to the level's own function: P_η puts mass 3 on the W = +1 (ε = +1) forms and 3 on the W = −1 (ε = −1) forms (exact at 167 and 1013; at 167 the W = −1 sector is the golden pair, which carries (3/2)(1 ± 1/√5)), so 𝒮_p(s) = Σ_f w_f L(f, s) of the η row is the sum of two nonnegative combinations with opposite functional-equation signs, Λ⁺ and Λ⁻, and has no common sign; "only one root number appears" is true of e_D, and read as the root number of the L(f, s) in 𝒮_p it is false for the η row. The nonnegativity (w_f ≥ 0, Σ w_f = 6) stands. The "Davenport–Heilbronn shape" sentence also loses its object: each one-root-number sector has all its zeros on its own line up to t = 40, and the collided pairs are zeros of Ξ_p, not of the sectors. The inherited text is left verbatim (the register is by date and is not rewritten); this item supersedes only the clauses named. `dag/plans/2026-10-26_hints_register.md` H42 and §0.4 item 3 carry the pointer.

### 2026-10-26 (this repository; compute/receipts/2026-10-26_fricke_parity/)
- TEST (`fricke_parity`, receipt `compute/receipts/2026-10-26_fricke_parity/`, branch `exp/fricke-parity`; hints register C3 / H35 "The ENTIRE log-conductor divergence lives in the Fricke-EVEN (trace) channel" with H33, H53, §0.4 item 4, proposal written before the run; a Sage / numpy / mpmath run by an Opus agent at p = 1013, 5003, 20021 and the module of 167, the exact-split part rerun at packaging and byte-identical, the rest packaged without rerunning): the Fricke split of the η row is an exact identity of the Brandt algebra. With e = U^{1/2}P_η (Eichler-orthonormal coordinates), W the Fricke involution B(p), e^± = ½(e ± We) and s^±(n) = ⟨e^±, S(n)e^±⟩: **S = s⁺ + s⁻ and D = s⁺ − s⁻**, D(n) = ⟨e, S(n)We⟩, to 1.4e−14, 7.1e−14 and 1.1e−13 out to n = 4K = 360, 8648, 137640 at p = 1013, 5003, 20021 (the Brandt columns of the three CM cells and of a control set rebuilt in Sage out to K = N₀N, matching the cached B_q exactly). So the level's row S is the trace over the two Fricke sectors and its Fricke dual D is the W-weighted trace, the difference. Below N₀ the sectors carry the same row (max |s⁺ − s⁻| = 4e−16, 9e−16, 9e−16 for n < N₀ = 10, 47, 186; their log-derivative coefficients agree with each other and with Λ_η to 2.5e−15); the first difference, the first n with D ≠ 0 and the first n with S ≠ 6a_η are all exactly N₀ at the three levels; s⁺(N₀) = +1 and s⁻(N₀) = −3 (so S(N₀) = −2, D(N₀) = 4) at all three, explained by I5 of the `gross_waldspurger` entry below (D(N₀) = 2·r_K(108N₀ − p); (1, −3) is the value at 88 of 174 primes, not a law). The Fricke sign is +1 (A-independence of the approximate functional equation, 3e−16, 1e−16, 3e−17 against 1.0, 0.40, 0.016 for the wrong sign). The trivial row is W-fixed (W P₀ = P₀ exactly), so it has no W-odd part.
- NEG (`fricke_parity`, same receipt; C3 (b) and the ghost claim): the conductor drop is not in the W-even sector, and the η row has no ghost in either Fricke sector. (i) Each sector function Λ^± = Λ_S ± Λ_D is self-dual (Λ^±(2 − s) = ±Λ^±(s)) with the full Γ-factor and conductor p, and the two sectors are the same form on the window, so the explicit-formula conductor term log p is in both equally; the −log N₀ that turns p into p/N₀ = |D| is the leading log-derivative of D = s⁺ − s⁻, the difference of the sectors, and is in neither of them. On Re s = 1 the zero counts of Λ⁺ / Λ⁻ follow conductor p, to within one zero, against the smooth counts N_sm(T; p) and N_sm(T; 108): 31 / 30 against 30.8 and 21.9 (p = 1013, T = 25), 28 / 28 against 28.4 and 16.2 (5003, T = 20), 14 / 14 against 14.3 and 6.0 (20021, T = 10); at 1013, T = 30 the Λ⁻ count is 36 against 39 for Λ⁺ and 38.7 smooth (a missed close pair or an off-line pair; agreement to T = 25), and the counts were cut to T = 20 at 5003 and T = 10 at 20021. W1's "the difference channel is negligible" does not carry to the η row: there the difference channel D carries exactly −log(p/108) + O(108/p). (ii) The Brandt pencil 4q − S(q)² (q = 2, 3) on the whole W = −1 eigenspace has no negative direction, inertia (2, 0, 0), (36, 0, 0), (194, 0, 0) at 167, 1013, 5003, and exactly one on W = +1, (12, 0, 1), (48, 0, 1), (223, 0, 1): forced, and already in Lean (`pen_frickeOdd_nonneg`, `weil_parity_split`). On the new odd (sine, 15 functions) window span Q_ζ and Q_{Z₀} have no negative square, and on the even (cosine, 16) span one, aligned with cosh(w/2) (cos 0.997 to 0.9999); but P_η has no photon component, so both Fricke sectors of the η orbit {S(n)e^± : n < N} are positive semidefinite in the Eichler, Pen₂ and Pen₃ metrics at 1013, 5003, 20021, and Q_η is positive definite on both spans (lowest eigenvalue even / odd 3.0e−4 / 0.085 at N = 46 and 5.8e−10 / 7.2e−7 at N = 185, inertia counted at ten times the quadrature difference, 40 digits). "The fermionic sector is ghost-free" is true and is a theorem; so is the same statement for the η row's even sector: the only ghost is the photon, which has no fermionic part and is not in P_η.
- NEG (`fricke_parity`, same receipt; C3 (a), H35, H53): `FrickeParityGram` is false at p = 1013 (N = 9), 5003 (N = 46) and 20021 (N = 185), for ℓ = 2 and ℓ = 3, for every Fricke-odd row, every c > 0 and every coefficient map. Its right side lies in span{T(ℓ^j)P_r : j < M}, M ≤ ⌊log(N−1)/log ℓ⌋ + 1 (powers ℓ^j below N), so a Gram on any family of test functions has rank ≤ M, while Q_η on the 15-dimensional odd span has rank 15 with the 7th and 9th largest eigenvalues of order 1 (7.57 / 7.01, 6.22 / 5.98, 5.84 / 4.31 at N = 9, 46, 185), against M_max (ℓ = 2 / 3) of 4 / 2, 6 / 4, 8 / 5. Whatever the coefficients, the best a rank-M Gram can do on the span (the distance of Q̃ to its rank-M truncation) is 0.781 (M = 4) and 0.892 (M = 2) at N = 9, 0.623 (M = 6) and 0.743 (M = 4) at N = 46, 0.381 (M = 8) and 0.610 (M = 5) at N = 185. With coefficient maps fixed in advance from the explicit formula (the agent's registered choices; only the rank test is independent of them), the Gram of the W = −1 sector of the η row on odd test functions is at distance 0.825 ("lit", Eichler; 0.838 with the dual switched off) / 0.718 ("lin") at 5003 and 0.697 / 0.687 at 20021, against the random photon-free row with the same W-structure 0.809 / 0.762 and 0.739 / 0.670, the swapped pairing (η, W = +1) 0.838 / 0.651 and 0.665 / 0.664, and the unsplit η row 0.810 / 0.550 and 0.673 / 0.658; the Lean-literal orbit recipe lands at 0.940 / 0.971 (5003) and 0.939 / 0.958 (20021) for η and for the random row alike; the polarized recipe stays at 0.99 to 1.00. The hint's pairing is never the best entry. The odd span gives smaller distances than the even span for every row, the trivial row included, because arch108 is positive definite on odd test functions and has one negative direction on even ones (a property of the target, not of W), which is why the odd numbers fall below the unsplit 0.88 to 1.00 of `gram_dual`; the dual component (full range now, Brandt columns to K = N₀N, which `gram_dual` could not reach) lowers the distance by up to 0.32 at 5003 and 0.14 at 20021 for the random row as for η. `oddSectorPositive_windows_of_frickeParityGram` is true and vacuous at these windows. Read plainly: Tom's "or is the Möbius work I did giving you this more mechanistically" points at the right operator (U_p = W), but the conductor drop is a statement about the W-weighted trace D = ⟨e, S(n)We⟩, not about a sector; the object to carry forward is D as a statement about the twisted trace, which `DualConductor.F_eq_conductor_form` already follows for the conductor. Not run or weak: zero counts to T = 30 / 20 / 10 only; the fixed maps are the agent's choices; no module-wide W-split at 20021 (no global W); the Fricke sign is measured, not matched to modular symbols (none at p ≥ 5003); the 20021 W = −1 orbit has one unexplained zero eigenvalue (inertia (183, 1, 0)), for η and for the random row; the throat measure and its Jacobi matrix were not compared with the Fricke data (H33 stays partial). Record: `compute/receipts/2026-10-26_fricke_parity/` (`RUN.md`, `RESULTS.md`, `proposal.md`, `tables.md`, `log.txt`, `data/`; code `compute/sage/fricke_parity.sage`, `compute/sage/fricke_parity/`; index `compute/INDEX.md`).
- FIX (`fricke_parity`): **no clause of the map is superseded.** Searched §0 and §2 to §7 (line numbers below are this file's at 84506ab, before this entry) for "Fricke", "fermion", "ghost", "FrickeParityGram", "conductor", "W = −1", "W-even", "W-odd", "bosonic", "parity", "twisted vector", "throat" and "W1" and read each hit: none states that the fermionic or W = −1 sector carries the conductor drop or the ghost, none states that the conductor lives in the Fricke-even channel of the η row, and none states that `FrickeParityGram` holds. The sentences the run refutes are W1's (the thesis note's "The ENTIRE log-conductor divergence lives in the Fricke-EVEN (trace) channel; the Fricke-ODD channel is asymptotically NEGLIGIBLE", about the Eisenstein scattering channels, which `ScatteringChannel` proves for those channels only; the map quotes the measured form at l.2410–2411, "the Fricke SUM channel → `−2 log p/π` … the DIFF channel → 0", as W1's result) and the register's reading of them for the η row; §7.12.10 (ix), l.2481–2485, "**W1 is a related but different object:** the Eisenstein scattering phase of Γ₀(p), `−(log p)/π` per channel as a density in r; ours is density `−log N₀/2π`", already says they are different objects, and this run measures it on the η row. Reading notes, not supersessions (the inherited text is left verbatim; the register is by date): (i) l.3029–3031, "Tonight's `LocalWeil.pen_frickeOdd_nonneg` is the theorem that **the fermionic sector is ghost-free** … so the one negative square lives entirely in the bosonic (`W = +1`, photon) sector", is true, for the module and for the Weil form's parity (Q_ζ, Q_{Z₀}); for the η row's own orbit it is stronger: there is no negative square in either sector (P_η is photon-free), so "locates the ghost by parity" locates a ghost that the η row does not have. (ii) Three sentences say the recipe is untested and are out of date as to that word only: l.1832–1833, "the one untested parity-respecting recipe `FrickeParityGram` (L9; expected false for the W1 reason)"; l.1852–1853, "Whether the recipe holds at 5003/20021 is a numerical question (transcendental arch integrals), not a `decide`; it has not been run"; and l.3031–3032, "and gives `OddSectorPositive`-on-windows from the named `FrickeParityGram` recipe (untested)". It was run on 2026-10-26: false at 1013, 5003, 20021 for every coefficient map, decided by a rank count (15 against M ≤ 8) and not by the arch integrals; the "expected false" stands, for the rank reason and not for the W1 reason; and the last sentence gives nothing at these windows because its premise is false there (odd-sector positivity on these windows is the measured positive definiteness of Q_η on the odd span, not a consequence of the recipe). The definitions and `oddSectorPositive_windows_of_frickeParityGram` in L9 stand as written. (iii) l.2840–2841, "the Fricke-parity recipe named", and l.3034–3036, "not done — the common-vector realisation, which is κ ≤ 1 itself", are unchanged. `dag/plans/2026-10-26_hints_register.md` H35, H33, H53 and C3, and §0.4 item 4, carry the pointers.
### 2026-10-26 (this repository; compute/receipts/2026-10-26_gross_waldspurger/)
- TEST (`gross_waldspurger`, receipt `compute/receipts/2026-10-26_gross_waldspurger/`, branch `exp/gross-waldspurger`; hints register C5 / H42 "Gross–Waldspurger … one root number" and H58 "the golden pair … carries the matter and the root number −1", with H57, H34, H59, §0.4 item 3, proposal and derivation written before the run, and Tom's "run c4 and c5 something is missing", "and nothing in the involution or sheet swap", "yeah but its' the phi golden twist the other non golder should be there"; a Sage / PARI / numpy / mpmath run by an agent in a scratch folder, the exact part (`compute/sage/gross_waldspurger.sage`) rerun at packaging at 167 and 197 and equal to the agent's, the survey, the 5003 scripts and the 167 PARI values rerun and equal, the rest packaged without rerunning): **the η row has an exact S₃ structure that the record carried as separate inputs.** The η row lives on the three CM points of O = ℤ[6ω] (disc −108, h = 3, O^× = ±1, ‖P_η‖² = 6 = `hmass`); the ring class field is ℚ(ω, ∛2) with Galois group S₃, η is the primitive cubic ring class character, ρ = Ind η the standard 2-dimensional representation, L(η) = L(ρ) = ζ_{ℚ(∛2)}/ζ (the a_η of the scripts), and the three points carry 1 ⊕ ρ. W = B(p) acts on them as Frob_p, a reflection: it fixes exactly one CM cell and swaps the other two at all 174 primes p ≡ 2 mod 3, 150 < p < 2600 (167: 7 ↔ 8, 14 fixed; 197: 10 ↔ 11, 14 fixed). (I1) W x_η = ζ₃·x̄_η exactly (ℚ(ω), 167 and 197), so D(1) = ⟨P_η, WP_η⟩ = 0 and the W = ±1 masses are (S(1) ± S(p))/2 = 3 and 3 (exact at 167 and 197; 3.000000000000 and 3.0 in float64 at 5003): the half/half split is tr ρ(Frob_p) = a_η(p) = 0; the trivial row P₀ and the j = 0 cell x₁ (D = −3) are W-fixed (exact), all their mass in one sector (a real character has WP_χ = ±P_χ; h = 3 has no real character but the trivial one, so no genus character was tested). (I2) P₀ = (T₃ − 1)·T₂·x₁/3 as vectors, hence w_f(P₀) = a₂²(a₃ − 1)²·w_f(x₁)/9 (exact on every orbit at 167 and 197; 5003: vector error 0.0, per form 5.2e−13). (I5) the first window break: **D(N₀) = 2·r_K(m) and S(N₀) = 6a_η(N₀) + 2a_η(m)**, m = 108N₀ − p, N₀ = ⌊p/108⌋ + 1, r_K(m) the number of ideals of ℤ[ω] of norm m; the same for every n with 108n < 2p, 1073 / 1073 for D and for S at 174 primes (167 ≤ p ≤ 2591), and in the cached rows at 5003 (m = 73: D = 4, S = −2), 20021 (m = 67: 4, −2) and 50021 (m = 91 = 7·13: D(464) = 8, S(464) = 2, so s₊ = 5, s₋ = −3), read at packaging (the agent's saved scripts do not read them); D(N₀) takes the values 0, 2, 4, 6, 8 at 15, 19, 121, 10, 9 primes. Equivalently s₊(N₀) − 3a_η(N₀) = Σ_{N𝔞=m}(1 + η(𝔞)) ≥ 0 ≥ −Σ_{N𝔞=m}(1 − η(𝔞)) = s₋(N₀) − 3a_η(N₀) (for s_± themselves the signs fail for s₊: s₊(N₀) < 0 at 17 of the 174 primes, all with N₀ ∈ {7, 13, 19}, where a_η(N₀) = −1; s₋(N₀) ≤ 0 at all 174). (I6) w_{σf}(P_η) = σ(w_f(P_η)) for σ fixing ω: at 167 the golden weights are w = (3/5)(2 − a₂), the a₂ = {1/φ, −φ} are the ζ₅ Gauss periods {ζ₅ + ζ₅⁴, ζ₅² + ζ₅³}, and σ = Frob₂ (ζ ↦ ζ², √5 ↦ −√5) swaps them and sends w ↦ 3 − w, (3/2)(1 + 1/√5) ↔ (3/2)(1 − 1/√5), ratio φ², exactly in ℚ(√5) and ℚ(ζ₅). Derivation (the agent's): S sees only the class-group-invariant (orientation-preserving) part of the CM block of B(n) and D only its orientation-reversing part, so D(n) = 0 below N₀ says that B(n) commutes with the class-group action below the Gross–Zagier norm p/108, and D(N₀) counts the first orientation-reversing homomorphisms, whose K-part has norm m/108. One extension did not hold: the all-k candidate Σ_k r_K(k)·r_K(108n − pk) fails at k ≥ 2 (D 1180 / 1218, S 1214 / 1218); the k ≥ 2 terms need a Möbius correction for non-optimal embeddings, not pinned down.
- TEST (`gross_waldspurger`, same receipt; hint C5 (a), H42): **Gross–Waldspurger holds for the η row in a corrected form**, with L(f ⊗ ρ_η, s) = L(f_K ⊗ η, s) of degree 4, Γ_ℂ(s)², conductor 108²p². (I3) w_f(P_η) = (2π√108/p)·L(f ⊗ ρ_η, 1)/L(Sym²f, 2) for every eigenform (Sym² in the arithmetic normalisation, ~ the Petersson norm), i.e. R_η = w_f(P_η)·L(Sym²f, 2)/L(f ⊗ ρ_η, 1) is the same for all f: at 167 (14 embeddings: the golden pair and the degree-12 orbit) R_η·p = 65.2967756 against 2π√108 = 65.2967771, relative spread 1.6e−7; at 197 (16 forms: 197a, the quintic, the degree-10 orbit) relative spread 1.3e−5, 3.9e−8 without the one form with w = 7e−5 (L(f ⊗ ρ, 1) = 4.3e−4, where 10-digit PARI is least accurate). The root number of L(f ⊗ ρ_η, s) is +1 for every f (derivation in `proposal.md`: the definite algebra ramified at p and ∞ is the one Tunnell–Saito allows, and ε_p(f_K ⊗ η) = −1 for Steinberg f because K_p is unramified; the numerical evidence is that every one of these L-functions, built from its Euler factors with root number +1, passes `lfuncheckfeq` at −17 or below, −21 to −26 for most, as do L(Sym²f, s) and L(f, s) with root number a_p = the W eigenvalue). (I4) the lost 10-18 setting, reproduced with a receipt: Gross for D = −3 on the trivial class-group character (x₁ = the j = 0 cell) gives w_f(x₁) = (3π√108/p)·L(f,1)·L(f ⊗ χ₋₃,1)/L(Sym²f, 2), **exactly 0 on every ε = −1 form** (167: the golden pair; 197: 197a and the quintic), R₁·p = 97.94524 (167) and 97.94519 (197) against 3π√108 = 97.94517, spread 6.5e−6 and 6.9e−6 in the agent's run (limited by the six-digit L(f,1), L(f ⊗ χ₋₃,1) of the log lines its parser read; 1.3e−8 at 167 and 1.9e−8 at 197 in the packaging rerun, which had full-precision values: R₁·p = 97.9451632 and 97.9451645, relative −2.6e−8 and −1.2e−8), and the ratio of the two constants, u²√|D| of the two orders, (2²·√108)/(6²·√3) = 2/3, measured R_η/R₁ = 0.6666661 (167) and 0.6666659 (197). The 10-18 e_D was the trivial class-group character: its only surviving trace is `thesis_final/09_strong_yangmills_qed_precision/review_checks_2026-10-18/defect_picture/README.md` l.36–49 ("⟨e_D, f⟩² ∝ L(f,1)L(f⊗χ_D,1), at forms with L(f,1) = 0"), and `cm_touch.sage`, `cm_touch_X2000.*` and `orbits_root_numbers.*` exist nowhere; the 149 fundamental discriminants |D| ≤ 2000 of that measurement were not rerun, only D = −3. Not done: I3 at 5003 (417 forms, about 10⁶ coefficients each; as registered), a 19-digit PARI run (stalled), the L-values of the 5003 cubic orbit.
- NEG (`gross_waldspurger`, same receipt; hint C5 (a) as registered): "w_f = 0 on every root-number −1 form, including the golden pair at 167" is false for the η row, and "w_f = c_p·L(f ⊗ θ_η, 1)/⟨f, f⟩" holds only as w_f = (2π√108/p)·L(f ⊗ ρ_η, 1)/L(Sym²f, 2) with root number +1 for all f. The ε = −1 weights: 167 the golden pair 2.1708 and 0.8292 (mass 3, exactly (3/2)(1 ± 1/√5)); 197 197a 3/5 and the quintic 0.109, 0.202, 0.150, 1.545, 0.395 (mass 12/5); 5003 one orbit of degree 194, mass 3.000000000000. The cause: "zero on ε = −1" belongs to the trivial character, where L(f_K ⊗ 1, s) = L(f, s)·L(f ⊗ χ_K, s) carries the root number ε_f of L(f, s) (I4); for the cubic ring class character the root number of L(f_K ⊗ η, s) is +1 for every f, so nothing forces a zero. The 10-18 measurement was carried from e_D to the η row in §7.5 and §0.4 item 3 without a test (FIX below). New at 5003: the cubic orbit x³ + x² − 2x − 1 (ℚ(ζ₇)⁺, W = +1) has eigenvectors vanishing (≤ 1.4e−15) on all three CM(−108) cells and on the j = 0 cell (9.6e−16), so w(P_η) = w(P₀) = w(x₁) = 0 for its three forms, which by I3 and I4 means L(f ⊗ ρ_η, 1) = 0 and L(f,1)L(f ⊗ χ₋₃,1) = 0 there (even-order central zeros, the signs being +1; not checked by an L-computation).
- NEG (`gross_waldspurger`, same receipt; hint C5 (b), the Davenport–Heilbronn reading of §0.4 item 3, "the Davenport–Heilbronn shape that the collided pairs show"): at the four off-line strip zeros of Λ_S at 5003 (0.534 + 7.201i, 0.557 + 8.648i, 0.560 + 9.825i, 0.470 + 10.725i; `zeros_5003.json` of `sector_split`), the terms t_f = w_f·Λ(f, s) of Λ_S(s) = Σ_f t_f over the 417 cusp forms (S_f(n) = w_f a_f(n) from the CM columns of B(n), n ≤ 800, and the eigenprojectors of the cached B_q, q ≤ 43) show no concentration: the top three carry 0.067–0.084 of Σ|t_f| (registered threshold 0.5), 43–44 terms are needed to reach half, the participation (Σ|t_f|)²/Σ|t_f|² is 112–122 of 417. The three on-line zeros below the front give 0.069–0.078, 40–45 and 112–119, and 20 random strip points (Re 0.45–0.6, Im 7–11) 0.066–0.094, 38–46 and 102–125: the off-line zeros cannot be told apart from random strip points. At every strip point the 417 terms already cancel to |Λ_S|/Σ|t_f| = 2e−3 to 4e−2 (4e−15 to 8.5e−11 at the zeros), against 0.47–0.57 on Re s = 1: a zero is a small extra cancellation inside a sum that already cancels heavily, not a few dominant terms. Checks: Σ_f S_f = S to 7e−14, Σ_f ε_f S_f = D to 1.5e−11, S_f(q) = w_fλ_f(q) to 2.5e−12, Σ_f t_f = Λ_S from the rows to 2e−13, mass 3.000000000000 / 3.0 on the two root numbers, joint-eigenvector residual 2e−9, generic eigenvalue gap 3.3e−5. A two-term DH shape exists one level up: Λ_S = Λ⁺ + Λ⁻ with each sector having all its zeros on Re s = 1 (`sector_split`), and |Λ⁺|/|Λ⁻| = 0.95–1.09 through the strip (1.88–2.41 on Re s = 1); an off-line zero of Λ_S is where these two nearly balanced self-dual functions point in exactly opposite directions, which is a tautology at the zero; the content is the balance throughout the strip.
- TEST (`gross_waldspurger`, same receipt; Tom's "and nothing in the involution or sheet swap" and "the phi golden twist the other non golder should be there"): **nothing new in the involution; one involution and one Galois action.** (1) W, s ↔ 2 − s and η ↔ η̄ act as one involution on the level data: the functional equation is Λ(2 − s; x, y) = Λ(s; x, Wy) because each L(f, s) has sign equal to its W eigenvalue ε_f, so (s ↔ 2 − s) ∘ W is the identity on the window data (derived; the sector functional equations were measured at 1e−17 in `sector_split` and not re-measured here), and on the row W x_η = ζ₃·x̄_η (I1), W is the conjugation η ↦ η̄ up to a cube root of unity; W leaves every weight unchanged (|ε_f|² = 1; Σ_f ε_f S_f = D to 1.5e−11 at 5003). (2) **The golden twist is Frob₂ restricted to ℚ(√5)**, Galois conjugation on the golden orbit, swapping (3/2)(1 ± 1/√5) exactly (I6). It is the only one of the three that moves a weight; it commutes with W, preserves each W sector and fixes the vector P_η. It is NOT the time mirror: W is −1 on both golden forms while σ exchanges them; the thesis's "the time mirror IS the place swap" (`thesis_final/12_cosmology_gravity/sage/29_time_mirror_counts_and_the_energy_budget.sage` header l.6–9 and H5 l.20–23, re-read at packaging) conflates a scalar with a permutation that act on the same 2-dimensional space at 167. (3) **There is no non-golden partner.** Galois never maps one orbit to another, and no orbit other than the golden one has a ℚ(√5) factor: 167: the W = +1 half (mass exactly 3) is the degree-12 orbit, whose Hecke field has no quadratic subfield; 197: the W = −1 half is 197a (ℚ, mass 3/5) plus the quintic (mass 12/5), not a conjugate pair, and the W = +1 half is the degree-10 orbit (mass 3), no orbit with a quadratic subfield; 5003: charpoly(B₂) is squarefree of degrees 1, 3, 194, 220, the W = −1 half is the degree-194 orbit (the power sums −20, 562, −137 of its roots equal trace(B₂ᵏ(1 − W)/2) exactly; mass 3.000000000000) and the W = +1 half the degree-220 orbit (3.000000000000) plus the ℚ(ζ₇)⁺ cubic (0); the subfields of the degree-194 / 220 fields were not computed. The "other half" of the η mass is there, but it is placed by tr ρ(Frob_p) = 0 (I1), the W-balance of a cubic character; no golden or φ symmetry is involved, and "golden = W = −1" is a dimension accident at 167, where the whole W = −1 cusp space is the golden orbit. (4) **D(N₀) = 4 is explained** (I5): it is 4 at 1013, 5003, 20021 because m = 67, 73, 67 are split primes with a_η(m) = −1; it is 8 at 50021 and takes 0, 2, 4, 6, 8 across the 174 primes; it is a count of ideals of norm 108N₀ − p, the K-components of the first homomorphisms that reverse the CM orientation, not 6 − 2 and not a fixed-point count (the fixed point is the 1 of I1).
- TEST (`gross_waldspurger`, same receipt; a conjecture with its evidence, not a test of it; §0.4 item 7, hint H78): **what the record is missing is the S₃ structure above, and it makes the level function a harmonic first moment.** The weights being L(f ⊗ ρ_η, 1)/L(Sym²f, 2) up to 2π√108/p (I3), the level function is 𝒮_p(s) = Σ_f w_f L(f, s) = (2π√108/p)·Σ_f [L(f ⊗ ρ_η, 1)/L(Sym²f, 2)]·L(f, s). The Deuring window S(n) = 6a_η(n) for n < p/108 is the statement that the twisted first moment Σ_f [L(f ⊗ ρ_η, 1)/L(Sym²f, 2)]·λ_f(n) equals its main term (p/(2π√108))·6a_η(n) with no error term below the Gross–Zagier norm, and the first error term is the explicit ideal count of I5. The record has the window, the Fricke dual and the positivity as three inputs (`RowFamily.window`, `DualRow`, `exists_cusp_spectral_data_full`); in this reading they are one object, S₃ = Gal(ℚ(ω, ∛2)/ℚ) on the CM points (the permutation representation 1 ⊕ ρ, W = Frob_p a reflection) plus Waldspurger's formula with sign +1. Exact averages of this kind are, to the agent's knowledge, the "stability of average L-values" of Michel–Ramakrishnan and the exact averages of Feigon–Whitehouse; the papers were not checked. For: I3 at 30 forms and two levels to 1e−7 with the explicit constant 2π√|D|/p; I4 with the predicted 2/3; I1 and I5 exact at 174 primes; I2 exact; the 3/3 split, D(1) = 0, the one fixed CM point, the window edge at p/108 and D(N₀) all follow from the one structure. Against, or not shown: nothing here connects the moment to the location of zeros; (b) shows the zeros of Λ_S are not shaped by a few terms; the positivity w_f ≥ 0 was already a theorem (Waldspurger) and moving the weights to L-values gives no new sign; the k ≥ 2 terms of the error are not pinned down; 5003 is structural only (no I3). In the Lean (the agent's reading through lean-lsp, not re-read at packaging): `exists_cusp_spectral_data_full` gives only w_f ≥ 0, Σ w_f = ⟨P,P⟩, λ_f(1) = 1, Deligne and S(n) = Σ_f w_f λ_f(n), with no W eigenvalue and no L-value; `StripLevel` / `DualRow` carry D as a separate field (`dual_window`, `fricke`) and nothing ties D to the weights; `RowFamily.photon_free` is labelled "Gross, measured 2026-10-18" but is character orthogonality (Σ_σ χ(σ) = 0); a statement "D(n) = Σ_f w_f ε_f λ_f(n) with ε_f the B(p) eigenvalue" is missing, without which the sector split, I1 and the Gross–Waldspurger sign cannot be stated in Lean. Record: `compute/receipts/2026-10-26_gross_waldspurger/` (`RUN.md`, `RESULTS.md`, `proposal.md`, `tables.md`, `log.txt`, `data/`; code `compute/sage/gross_waldspurger.sage`, `compute/sage/gross_waldspurger/`; index `compute/INDEX.md`).
- FIX (`gross_waldspurger`; line numbers below are this file's at 84506ab, before this entry): **no new clause is superseded beyond those `sector_split` already supersedes; this item adds the reason, supersedes one sentence of the `fricke_parity` receipt, and records reading notes.** Searched §0 and §2 to §7 for "root number", "common sign", "Gross", "golden", "time mirror", "sheet", "Wick", "mirror", "swap", "CPT" and "involution" and read each hit. (1) The "one root number / common sign" clauses, quoted: §0.4 item 3, l.135, "nonnegative with one root number", and l.138–139, "a positive combination of `L(f, s)` with a common sign, the Davenport–Heilbronn shape that the collided pairs show"; §7.5 Potentials, l.1175, "only one root number appears", and l.1179–1180, "This makes `𝒮_p(s) = Σ_f w_f L(f, s)` a positive combination with a common Γ-factor and sign"; §7.5 step 2, l.1271, "a positive combination (Gross–Waldspurger, `w_f ≥ 0`, one root number) of entire weight-2 L-functions with a common Γ-factor"; §7.9 l.1535, "`w_f ≥ 0` (Gross–Waldspurger), one root number only; measured exactly on"; §7.10 l.1588, "from positivity (`w_f ≥ 0`, one root number, `θ_S^c`"; §7.11 l.1985, "weights nonnegative with one root number (measured exactly at 167/197)". The `sector_split` FIX (on `exp/sector-split`, 8e3731b, not yet on main) supersedes them for the η row because the η mass is 3 / 3 on the two root numbers; **this run adds the reason, and that the clause is true of one family of L-functions and false of the other.** The root number of L(f ⊗ ρ_η, s), the central value that w_f is, is +1 for every f (I3): that is the "one root number" Waldspurger gives, and it is why no weight vanishes. The functions that 𝒮_p(s) = Σ_f w_f L(f, s) sums are the L(f, s), whose root numbers are the W eigenvalues ε_f, +1 on mass 3 and −1 on mass 3. "Zero on ε = −1" belongs to the trivial class-group character (L(f_K ⊗ 1, s) = L(f, s)·L(f ⊗ χ_K, s)), not to the η row. Left standing: nonnegativity (w_f ≥ 0, Σ w_f = 6), and "central values `L(f ⊗ θ_η, 1)` up to explicit factors" (l.134–135, l.1174–1175), which is now an identity with the explicit factor 2π√108/(p·L(Sym²f, 2)). (2) The conflation, quoted: §7.5, l.1175–1180, "**Measured exactly on 2026-10-18** (thesis `review_checks_2026-10-18/defect_picture/cm_touch.sage`, Ch7 Link 14b): for all 149 fundamental `|D| ≤ 2000` inert at 167 and 197, Gross's vector `e_D` has zero component on every root-number `−1` orbit (the golden pair at 167, the electron line and the quintic at 197) … This makes `𝒮_p(s) = Σ_f w_f L(f, s)` a positive combination with a common Γ-factor and sign": the measurement is a statement about e_D, the trivial class-group character (reproduced at D = −3, 167 and 197, with a receipt; the 149 discriminants were not rerun), and the "This makes" inference carries it to the η weights, which is superseded; the e_D statement stands. (3) The `fricke_parity` sentence, on `exp/fricke-parity` (56412b4; main does not have it), is superseded by I5: its §8 entry, "s⁺(N₀) = +1 and s⁻(N₀) = −3 (so S(N₀) = −2, D(N₀) = 4) at all three, measured and not explained", its RESULTS.md, "Unexplained, the same at all three levels: s+(N0) = +1, s-(N0) = -3, so S(N0) = -2 and D(N0) = 4", and "it is measured, not explained". The pair is true at 1013, 5003, 20021 (m = 67, 73, 67) and is not a law: (s₊, s₋) = (1, −3) at 88 of the 174 primes and one of nine other pairs at 86, (5, −3) at 50021, and S(N₀) = 6a_η(N₀) + 2a_η(m), D(N₀) = 2r_K(m) explain it; whoever merges the two branches should replace "measured and not explained" there with a pointer to this entry. (4) Golden pair, time mirror, sheet swap: no clause of the map states that the golden pair is the time mirror or the sheet swap (that identification is the thesis's, `29_time_mirror_counts_and_the_energy_budget.sage` H5, and the register H59). Reading notes, nothing superseded: l.1037–1038, "exponents swapped by √5 → −√5, which is the thesis's Wick as an exact quarter-turn on ℚ(ζ₅) with square CPT (`wick_zeta5.sage`: the orbit-a pair {1/φ, −φ} are the ζ₅ periods; σ₂ is Frobenius at 2)", is exact and is the σ of I6 (it acts on the golden orbit as √5 ↦ −√5 and on the η weights as w ↦ 3 − w); what the run adds is that this σ is not W, since W = −1 on both golden forms; "the sextic sheet" in the same passage (l.1039) is OpenAI's character sheet, another object. l.3013, "the golden pair straddling the sign (`1/φ` positive, `−φ` negative) as the root-number −1 sector", is a statement about the W = −1 eigenspace, which at 167 is the golden orbit by dimension (the Krein sign of a₂ is exchanged by σ, the W eigenvalue is not); l.1075–1076, Tom's "the golden pair … carries the matter and the root number −1", is half the η mass at every level, 3 of 6, placed by tr ρ(Frob_p) = 0, and is golden at 167 only. (5) "Gross" on the η rows: l.1466, "nonprincipal rows photon-free (Gross)" (the `RowFamily` diagram), and `RowFamily.photon_free`'s docstring "A nonprincipal row sees no photon (input; Gross, measured 2026-10-18)" (`intake/raw/brandt_bridge/BrandtBridge/BrandtProbe.lean` l.52): for the η row photon-freeness is character orthogonality, ⟨𝟙, P_η⟩ = Σ_k ω^k·u = 0 (0 exactly at 167 and 197), not Gross's formula, which is about e_D. l.2338, "(Gross: central values `L(f × θ_η, 1)`, nonnegative)", is right in the corrected form. §7.14 row 1, l.2778, "the Fricke / Atkin–Lehner involution `W = B_p(p)` acting on CM points by Frobenius `x ↦ −x`", agrees with I1 (Frob_p is a reflection of the three points) and stands. The inherited text is left verbatim (the register is by date and is not rewritten); this item supersedes only the clauses named. `dag/plans/2026-10-26_hints_register.md` C5, H42, H58, H57, H34, H59 and H78, and §0.4 items 3 and 7 and §0.5, carry the pointers.

### 2026-10-26 (this repository; compute/receipts/2026-10-26_front_law/)
- TEST (`front_law`, receipt `compute/receipts/2026-10-26_front_law/`, branch `exp/front-law`; hints register C4 / H11 "the front as a function of p from the level's own data", H10 "zeros moving to ½" and H2 "HB + pinning … whether it constrains the growth of the front in p", with H9, H12, §0.4 item 1, proposal written before the run (only `peek.py`, which reads array heads, ran before it) and Tom's "run c4 and c5 something is missing"; a Python / numpy / mpmath run (Sage for building the new levels) by an agent in a scratch folder, about 53 min on at most 4 workers; the closed-form part (`compute/sage/front_law.py`) rerun at packaging at 10007, 100019 and the six C(p) levels, every one of the agent's scripts except the exploratory four rerun unchanged and equal, the rest packaged without rerunning): **the level error of the η row is a K-Bessel function.** E(s) = Λ_S(s) − 6Γ(s)(√p/2π)^s L(η, s) = 6X^sΓ(s)(F − L) is the Mellin transform of the edge theta g = θ_S − 6θ_target over (0, ∞) (target weight 1, level weight 2): exactly the sealed `F_sub_L_eq` rearranged (three evaluations agree to 1e−12…1e−15 at 5003 – 20021; at 50021 – 100019 the QR − Φ leg is at the float64 floor and the Lean form with float coefficients reaches 1e−8…1e−10). To first order a sector zero of Λ_S on Re s = 1 moves from the phase point of L(η) by −Re E (Λ⁺ = Re Λ_S) or −Im E (Λ⁻ = i Im Λ_S) divided by |Φ|φ′, φ′ = log(√p/2π) + Re ψ(1+it) + ∂ₜarg L(η, 1+it) the archimedean term of the sealed level explicit formula (`logDeriv_Lam_right`): predicted/measured 0.980 – 1.015 (median 1.0000) over the 267 zeros with 1e−10 < |dev| < 1e−3 at 5003, 10007, 20021, 50021, 100019 (the agent's text says 339; its table sums to 267). The edge theta is g(t) = C t^{−k}e^{−X(t+1/t)}, X = 2π√p/108, C and k read at t = 1 only: k = 0.9997, 1.0000, 1.0000, 1.0000, 1.0002, log-residual on [1/3, 3] 0.052 / 0.003 / 0.001 / < 1e−3 / < 1e−3 at 5003 / 10007 / 20021 / 50021 / 100019, g of one sign on [1/5, 5] (it fails to give k = 1 at N = 1, 9). The Mellin transform of C t⁻¹e^{−X(t+1/t)} is 2C·K_{s−1}(2X), so **E(s) = 2C(p)·K_{s−1}(4π√p/108)**, to 4e−4 / 6e−6 / 2e−7 / 1e−6 (to t = 30) at 5003 / 10007 / 20021 / 50021 and 3e−6…2e−4 at 100019 (k read as 1.0002; 2e−8 with k = 1 at packaging) for t < 2X; K_{it}(2X) is real on Re s = 1, so the leading error goes only into Λ⁺. With the uniform asymptotic of K_{iν}, the displacement is ≈ |C|e^{−2X·G(t/2X)}/[6√t(4X² − t²)^{1/4}(√p/2π)|L(η, 1+it)|φ′], G(u) = √(1−u²) − u·arccos u: **the turning point is t = 2X = 4π√p/108 = 0.1164√p**, the error is evanescent below it and no longer grows above it (the first-order displacement has median 2.6 – 7.7e−3 on (2X, 2X+4)). The Λ⁺ fronts at δ = 1e−8…1e−3 are reproduced, the same zero each time, at five levels including the two new ones (δ = 1e−6: 0.69 / 1.75 / 6.50 / 14.53 / 23.87 at 5003 / 10007 / 20021 / 50021 / 100019, i.e. 0.08, 0.15, 0.39, 0.56, 0.65 of 2X, tending to 1 with an X^{1/3}(log)^{2/3} lag), and so are the `forward_zeros` fronts of |F − L| ≥ 10⁻⁶ at σ = ½ (20021 / 50021: exact E 3.15 / 9.73, Bessel 3.21 / 9.81, measured 3.11 / 9.71). **The three "fronts" had been joined and are three quantities**: F1, the register's 5.2 / 10.5 / > 20, was never measured: it is 8√p/108 = 0.0741√p (5.24, 10.48, 16.57, 23.43; transcript register l.133, "transcript only", and `Front.lean` l.15–17, where `hrate` is a hypothesis), quoted for the photon level Ξ_p, and "> 20" is the top of the 16/16 certificate box [0.3, 20]; F2 is `forward_zeros`' first height with |F − L(η)| ≥ ε; F3 is the first sector zero displaced by δ. F2 and F3 are functionals of the one quantity E; 0.0741√p = (2/π)·2X is the true law with G replaced by its tangent 1 − (π/2)u at u = 0 (the ‖1/Γ‖ ≈ e^{π|t|/2} heuristic), and at that height the true relative error is about e^{−0.42X}, not 1. **The sealed `norm_F_sub_L_le` decays at e^{−N/(4·scale q)} = e^{−(π/2)√p/108}, one eighth of the true exponent 4π√p/108** (both statements are quoted in the receipt's RESULTS.md): with the target-theta term at its best case (zero) it certifies no 10⁻⁶ front at any p ≤ 10⁶ (the bound at t = 0 is 2.2e6 … 7.4e6 at the five levels and 8.2e3 at 10⁶), and first falls below 10⁻⁶ at p = 7.7e6.
- TEST (`front_law`, same receipt; the W-odd channel is post-hoc, C(p) is pre-registered): P4 as pre-registered failed for Λ⁻ (with k = 1 the one-shell form has Im E ≡ 0, but Λ⁻ fronts exist: 5.77, 11.76, 19.11, 38.29 at δ = 1e−6 at 5003, 10007, 20021, 50021). Im E(1+it) vanishes at t = πk/log 2 = 4.53, 9.06, 13.6, 18.13, 22.66, 27.19, 31.72, 36.25 at every level, independent of p (exactly at 10007 to 22.65 and at 20021 to 36.24, down to the e^{−2X} floor at 5003 and 50021; |Im E/Re E| ≈ e^{−2X}, within a factor 3 at four levels), which pins the second shell pair (1, 4)/(4, 1): Im E(1+it) = 2(c₁₄ − c₄₁)·sin(t log 2)·K_{it}(8π√p/108), c₁₄ − c₄₁ read from the W-odd edge at the single point u = 2 (no zeros used). It reproduces every Λ⁻ front at δ = 1e−8…1e−3 at the four levels with a deviation, the deviations to pred/measured 1.0000 (IQR 0.99996 – 1.00001) at 50021 and 0.9967 – 1.0001 at 20021 (medians 0.72 and 0.97 at 5003 and 10007; found after the failure and checked on the same levels, so post-hoc): the Fricke-even channel carries the leading edge error and the odd channel an e^{−2X} remainder, W1's channel law (H35) in the front. C(p): |C|/√(p/108) depends only on p mod 27: 1.58432 (p ≡ 8), 1.14721 (≡ 14), 2.38863 (≡ 17), 3.5745 (≡ 11), read from five levels, and the six unseen levels 29033, 29303 (≡ 8), 29147, 29201 (≡ 14), 29123, 29231 (≡ 17) were predicted before they were built and came true to 5 digits (differences 5.9e−7 … 2.6e−6, pass line 1e−3, rebuilt and recomputed at packaging with identical rows); the sign of C is not fixed by p mod 27 (+ at 29033, 29147, 50021; − at the other eight, 29033 and 29303 opposite) and no small Legendre symbol fixes it; C is the same for the trivial (photon) row and the η row (−10.776 against −10.783 at 5003, equal to 5 digits at the four larger levels), so the front law does not see the character.
- NEG (`front_law`, same receipt; hint C4 as registered, H10, H2): the collision condition on the symmetric photon level Ξ_p. The line counts on [0.3, 20] reproduce `PHOTON_RESULTS` (12, 14, 16 of 16 on the line at 5003, 20021, 50021; 12 and 16 at the new 10007 and 100019). The unsigned rule "|e|/|Λ_*′| ≥ g/2" (the level error exceeds half the gap) over-predicts at 4 of 5 levels (t ≤ 26: 7, 7, 8, 4, 0 false positives at 5003, 10007, 20021, 50021, 100019): 6.80/6.88 at 5003 has |e|/|Λ_*′| = 0.24 against g/2 = 0.042 and both zeros stay on the line; 11.25/11.33 at 10007: 0.63 against 0.041, on; 24.04/24.06 at 20021: 0.57 against 0.010, on. "The pair separates back onto the line as p grows" is not monotone: 11.25/11.33 is off at 5003 and on at 10007; 6.80/6.88 on at 5003 and off at 10007; 24.93/25.01 (E₂/ζ) on at 20021 and off at 50021. What decides is the sign: a pair leaves the line only when e(t) has the sign opposite to Λ_*'s hump between its two zeros and is larger than it, and e(t) ≈ Re[(p/108)^{−s/2}·2C K_{s−1}(4π√p/108)]/6 turns its sign with (t/2)·log(p/108) and with the sign of C(p); with the closed-form error this rule has no false positive or negative at 10007 (t ≤ 17.5), 20021, 50021, 100019 (t ≤ 26) and 5003 (t ≤ 16), and fails beyond 1.5 – 2 × the turning point at the smallest levels, where the error exceeds Λ_* by orders of magnitude. Collisions also occur below the turning point (6.80 < 11.64 at 10007; 15.70 < 16.46 at 20021; 24.93 < 26.02 at 50021): for Ξ_p the "front" is pair-dependent (the first t where |e| reaches the hump ≈ |Λ_*′|g/4 with the closing sign), not one curve in p. The photon edge is Bessel too, E_R ≈ 2C_ph K_{s−1}(2X) to 1.7e−3 / 1.6e−5 / 7e−7 / 5e−9 / 2e−4 for t < X. H2: the front law uses no Hermite–Biehler input; on Re s = 1 HB is the equality |Λ_D| = |Λ_S|, inside the front HB + pinning restates L(η)'s functional equation (`hb_region`), and the growth in p comes from the window edge at norm p/108, so HB + pinning does not constrain the front; the window length does, through 2X.
- TEST (`front_law`, same receipt; a conjecture with its evidence, not a test of it; §0.4 item 8, hint H79): **what the record is missing is the Bessel turning point and the sign of the error, and the edge is a sum of shells.** θ_S − 6θ_target = t⁻¹ Σ_{j,m} c_jm(p)e^{−(2π√p/108)(jt + m/t)} over shell norms 1, 4, …, equivalently Λ_level − Φ_target = Σ 2c_jm(m/j)^{(s−1)/2}K_{s−1}(4π√(jm·p)/108), with c₁₁ = C(p) = ±κ(p mod 27)·√(p/108) for every character row; the W-even part carries c_jm + c_mj, the W-odd part c_jm − c_mj. Consequences: the heights H_k a tower needs are ≈ 0.116√p·u*, not 0.074√p; above the turning point the error does not grow; collisions of Ξ_p are sign conditions, not monotone in p. For: the leading shell to 1e−6 … 1e−9 at N ≥ 185, every Λ⁺ and F2 front at five levels (two new), the p-independent (1, 4) nodes at four levels, 5-digit C(p) predictions at six unseen levels, C_photon = C_η. Against, or open: c_jm, κ and the sign of C are measured, not derived from the quaternion lattice (the coset decomposition of O ⊃ ℤ[6ω] ⊕ ℤ[6ω]j); at N = 46 the two-shell model leaves residuals of 5% on [1/3, 3] and 24% on [1/5, 5]; the shell set {1, 4, …} rests on one node frequency, log 2; nothing about zeros of L(η) or L_* above t = 40 (resp. 26) or about RH (the law describes how a level approaches its limit; pinning to an off-line zero of the limit would look the same). Noted, not tested: the frequency log 4 of the (1, 4) pair is also that of the Ward factor E₂ = 1 + 2·4^{−s}. Lean candidates, not nodes: ∫₀^∞ t^{s−2}e^{−X(t+1/t)} dt = 2K_{s−1}(2X) (Bessel K in Mathlib at 0df444a not checked), and "edge theta within ε(t) of C t⁻¹e^{−X(t+1/t)} ⇒ |E(s) − 2C K_{s−1}(2X)| ≤ ∫ε(t)t^{σ−1}dt", which would sharpen `norm_F_sub_L_le` from rate e^{−(π/2)√p/108} to e^{−4π√p/108}. Not done: H12 (the front against the hiding radius), the derivation of c_jm and κ, any Lean, Ξ_p at 167 and 1013 and above t = 26, Λ⁻ at 100019 (no deviation above 1e−10 to t = 40, nothing to test). Record: `compute/receipts/2026-10-26_front_law/` (`RUN.md`, `RESULTS.md`, `proposal.md`, `c_prediction.md`, `tables.md`, `log.txt`, `data/`; code `compute/sage/front_law.py`, `compute/sage/front_law/`; index `compute/INDEX.md`).
- FIX (`front_law`; line numbers below are this file's at 84506ab, before this entry): **the "5.2, 10.5, > 20" and "half the gap / separates back as p grows" clauses are superseded; no clause is found that gives `norm_F_sub_L_le` the true rate.** Searched for "front", "0.074", "8√p/108", "collision", "collided", "hiding radius", "norm_F_sub_L_le", "F_sub_L_eq", "half the gap", "separates back", "e^{−c√p}" and read each hit. (1) Superseded: §0.4 item 1, l.122–126, "Below a height (5.2, 10.5, > 20 at p = 5003, 20021, 50021) the level's zeros are L(η)'s to 1e−7; above it, collided pairs (an L zero next to a Ward zero of E at 2 or 3)", "Status: three measured points" and "Test: the collision condition on the cached levels, and the predicted front against the measured one". Correction: 5.2 and 10.5 are not measurements; they are the formula 8√p/108 (5.24, 10.48; 16.57 at 50021), and "> 20" is the top of the 16/16 certificate box; the measured fronts are F2 (|F − L(η)| ≥ 10⁻⁶ at σ = ½: empty (t = 0.011) / 3.11 / 9.71) and F3 (Λ⁺ 0.69 / 6.50 / 14.53, Λ⁻ 5.77 / 19.11 / 38.29 at δ = 1e−6), both functionals of E = 2C(p)·K_{s−1}(4π√p/108) with turning point 0.116√p; "to 1e−7" belongs to F2's heights (l.1289, a reading note below); the collision condition was tested and is NEG (above). (2) Superseded: the "front at 5.2 / 10.5" of the collided pairs: §7.12.5, l.2158 "above that level's front at 5.2", l.2160 "above the front at 10.5", l.2161–2162 "above the level's front"; the same wording at l.1826 "(off-line zeros only at 11.25 vs front 5.2, 15.70 vs 10.5)", l.2803 (row 26, "above the front") and §8 l.3131–3132 "above the front at 5.2 … above the front at 10.5"; and l.2165, "collisions happen above the front where `hidden_zero_le` hides them". Correction: the numbers are the formula; the pairs 11.25/11.33 (5003) and 15.70/15.86 (20021) are above 5.24 and 10.48, but 15.70 is below the turning point 16.46, and collisions of Ξ_p happen below it (6.80 < 11.64 at 10007, 24.93 < 26.02 at 50021): the "front" of a pair is the first height where |e| reaches the hump with the closing sign, pair-dependent, not one curve in p; the comparison with the hiding radius (H12) was not run. (3) Superseded: "separating back onto the line as p grows": l.1506–1507 (map, "separating back onto the line as p grows (12/16 → 14/16 → 16/16 identified at p = 5003, 20021, 50021)"), l.2161–2162 "as p grows the error shrinks and the pair separates back onto the line", l.2803 "returning to the line as p grows (12/16 → 14/16 → 16/16)", l.3133–3134 "separating back onto the line as p grows". Correction: the error does shrink with p (e falls), and the line count is non-decreasing (12, 12, 14, 16, 16 at 5003, 10007, 20021, 50021, 100019), but the pairs are not monotone (11.25/11.33 off at 5003, on at 10007; 6.80/6.88 on at 5003, off at 10007; 24.93/25.01 on at 20021, off at 50021): whether a close pair is on the line is decided by the sign of the error against the hump, not by half the gap and not by p alone. (4) Not superseded, searched: nothing states that the rate of `norm_F_sub_L_le` is the true rate (l.59–60 and l.2679 list it; l.1266, 1587, 1989, 2023 say "up to `e^{−c√p}`" with c unspecified). Reading notes: c = 4π/108 in the measured data (the l.1266 values |F − L| = 6.8e−5, 1.3e−8, 1.8e−12 at s = 0.55 are reproduced from E as 6.82e−5, 1.27e−8, 1.82e−12) and c = (π/2)/108 in the sealed bound, one eighth; l.1289 "inside the front (height 3.1, 9.7 at 20021, 50021) the zeros are at ½ + iγ_η to 2.2e−7, 4.8e−8" is F2, reproduced (3.15, 9.73 from E); l.1479–1481 ("the fronts (Oct 20, PROVED) … above the √q front") and l.2792 (row 15) are Bridge theorems; `Front.lean` (read at packaging) takes the rate as a hypothesis `hrate`, the constant being the photon level's (`FrontStrip` and `StrongFrontExp` were not re-read); the √p scaling stands (the turning point is 0.116√p); l.790 and l.2085 (`e^{−c√q}` for the photon level) are the OpenAI tree's, not the sealed bound. The inherited text is left verbatim (the register is by date and is not rewritten); this item supersedes only the clauses named. `dag/plans/2026-10-26_hints_register.md` C4, H11, H10, H2, H9, H12 and H79, and §0.4 items 1 and 8 and §0.5, carry the pointers.
- TEST (`front_law` addendum, 2026-10-26, after the merge; Tom: "there is two shells that is known read the theiss. on Λ⁻ front needed a second shell. complex time" and "the two shells swap in the involution"; a read-only thesis read, saved as `compute/receipts/2026-10-26_front_law/THESIS_READ.md`, with the algebra checked by hand and in mpmath to 12 digits): **the shell swap is an identity, and it is the derivation of the second shell.** On the theta side s ↔ 2 − s is ι: g(u) ↦ u⁻²g(1/u); ι sends the shell (j, m) = u⁻¹e^{−X(ju + m/u)} to (m, j), so it fixes (1,1) and swaps (1,4) ↔ (4,1). For real g on Re s = 1, Re E is the Mellin transform of (g + ιg)/2 and i·Im E that of (g − ιg)/2, so an ι-fixed edge has Im E ≡ 0 exactly: the one-shell form's failure for Λ⁻ was a parity fact, not an approximation. The swapped pair's Mellin factor is (m/j)^{(s−1)/2} − (j/m)^{(s−1)/2} = 4^{it/2} − 4^{−it/2} = 2i·sin(t log 2) at s = 1 + it, with Bessel argument 2X√(jm) = 4X = 8π√p/108, which is the receipt's Im E = 2(c₁₄ − c₄₁)·sin(t log 2)·K_{it}(8π√p/108) term for term; at 5003 the closed form reproduces the measured g_odd(2) ≈ −9.9e−7. That ι is the Fricke W on the edge rests on the `gross_waldspurger` identity "(s ↔ 2 − s) ∘ W = identity on the window data" (not rerun). **In the thesis** the sentence "the two shells swap in the involution" is present in two other senses, neither for this edge: (i) `thesis_final/16_riemann_hypothesis/Classical RH from Wick Rotation …` §5.2a l.432–437, the two Elser–Sloane shells of the golden fold of E₈ (norms 1 and τ²) under the Galois map √5 ↦ −√5 (a different involution on different shells; Ch.4 l.1526–1528 says that map fixes the rational shell and sends the golden one off the root set, so "swaps" is imprecise as written); (ii) `thesis_final/16_riemann_hypothesis/sage/70_poisson_dual_is_fricke.sage` with Ch.4 l.1617: at p = 167, Poisson duality u ↦ 1/u on the Hom lattices IS the Fricke W, which fixes 11 classes and swaps the pairs {4,6}, {7,8}, and the W = −1 sector is supported on exactly those four swapped cells — the same mechanism (fixed elements carry the even part, the odd part lives on swapped pairs), on lattices at one level. "Complex time" in the thesis means the Wick rotation t → −iτ, the Galois map, η ↦ iη or a complex phase z in an involution family (KISSING §4), and in the bridge the shift s → s + iT; none is u ↦ 1/u, and none produces a second shell; the pair's Mellin multipliers 2^{±it} are the one theta-side realisation of KISSING's two-flip phase at q = 2, which that note says was never realised. Not in the thesis: sin(t log 2), the nodes πk/log 2, the E₂ tie (sin²(t log 2) = 1 − |E₂(½ + it)|²/4, forced by 2² = 4; the odd amplitude peaks at E₂'s zeros). **Open, and stated as such:** the shell set {1, 4, …} rests on one node frequency; if the shells are ℤ[ω]-ideal norms a (1,3)/(3,1) pair at argument 2√3·X would decay more slowly than (1,4) and put nodes at 2πk/log 3, and the run does not say why it is absent; c₁₄ − c₄₁ is measured, and script 70's method (dual Hom lattices = Fricke partners by exact isometry) is the tool for deriving it from the CM(−108) order, not yet done anywhere. Record: `compute/receipts/2026-10-26_front_law/THESIS_READ.md`; H79 carries the citations.

### 2026-10-26 (this repository; compute/receipts/2026-10-26_shell_lattice/)
- TEST (`shell_lattice`, receipt `compute/receipts/2026-10-26_shell_lattice/`, branch `exp/shell-lattice`; §0.4 item 9 and hint H80, with H79, H78; Tom: "they are different or the same thing seen different?" and "or the pencil but write the above down in the logs and lets chase/test it"; proposal written before the run (`proposal.md` 12:19:48, first computation 12:22:14); a Sage run by an agent in a scratch folder, 45 min from proposal to report ("about 25 min of CPU on at most 2 workers" by the agent's count); the exact part (`compute/sage/shell_lattice.sage`) rerun at packaging at 167, 1013, 5003 (the json byte-identical to the agent's) and at the five survey primes 173, 191, 257, 431, 911, the numeric scripts, the survey and the Galois check packaged without rerunning): **the edge θ_S − 6θ_η is the half-Poisson summation, in the CM plane only, of the 9 Hom lattices L_ab = I_a·conj(I_b) between the three CM(−108) cells.** With μ_a² = −27, σ(x) = μ_a x μ_b⁻¹ is an isometric involution of L_ab; it splits L_ab ⊗ ℚ into a CM plane (σ = +1, Λ_ab = L_ab ∩ K, a primitive form of discriminant −108, Gram determinant 27) and a J plane (σ = −1; in units p/108 again a primitive disc −108 form, so j = 108·n(β)/p is an integer). Poisson summation on Λ_ab only gives exactly g(u) = θ_S(u) − 6θ_η(u) = u⁻¹ Σ_{j,m≥1} c_jm e^{−X(ju + m/u)}, X = 2π√p/108, with c_jm = √(p/108)·Σ_{a,b} ζ₃^{b−a} Σ_{β: (108/p)n(β)=j} Σ_{ξ: Q*(ξ)=m} e(ξ·c_ab(β)) (Q* the adjugate disc −108 form of the CM plane, c_ab(β) the coset of the α with α + β ∈ L_ab), and, by Mellin, E(s) = Σ 2c_jm (m/j)^{(s−1)/2} K_{s−1}(2X√(jm)). Checked exactly at 13 levels (167, 1013, 5003, 10007, 20021, 29033, 29123, 29147, 29201, 29231, 29303, 50021, 100019): the CM-plane part is 6θ_η coefficient by coefficient to n = 60; j is integral; the zero modes c_{j,0} are 0; the split reproduces Sage's `theta_series_vector` of all 9 lattices to n = 60; and the three recorded checks (theta split, CM part = 6θ_η, j integral) at 503 primes 167 ≤ p < 20000 (498 as run; the five failures, 173, 191, 257, 431, 911, were an enumerator float-boundary bug at n = 60, fixed and rerun: they pass). Nothing fitted: the lattice series reproduces the measured edge (`fl_common.g_edge` on the cached rows) on u ∈ [1/3, 3] to 2.9e−15 (167), 1.7e−14 (1013), 8.3e−14 (5003), 6.6e−13 (10007), 1.5e−11 (20021), 5.5e−10 (50021), 2.5e−7 (100019), the largest differences at u ≈ 1 where the measured g has a float64 cancellation floor; mpmath at 5003: g to 4.7e−16, and the Bessel series equals the Lean three-piece E to 1e−16…1e−15 for t ≤ 22 (5e−12 at t = 30); g(1)e^{2X} equals the measured C to 1.3e−16 (167), 2.1e−15 (1013), 1.2e−14 (5003), 7.7e−15 (10007), 1.0e−12 (20021), 1.9e−10 (50021), 1.3e−8 (100019, float floor), so the front_law's I3 and I4 are the (1,1) term of an exact series and its k ≠ 1 at 167 and 1013 is the other shells. Two bugs, both caught by the run itself and fixed before any reported number: Sage's `QQ % 1` is not the fractional part (the first exact run gave p-independent c_jm; caught by the float cross-check `dbg.py`; every level rerun; no copy of that run survives), and the enumerator boundary above (the pre-fix survey logs, json and rows are kept and labelled in `RUN.md`).
- TEST (`shell_lattice`, same receipt; the closed forms, the sign of C, κ): **c₁₁ = 4√(p/108)·cos(πb/27) with b² ≡ −p (mod 27), b ≡ (p−1)/2 (mod 2); c₁₄ = 8√(p/108)·cos(2πb/27), c₄₁ = −c₁₄/2.** c₁₁ is one Weil-representation coefficient: 2√(p/108)·Σ_{Q*(ξ)=1} e(⟨ξ, γ_p⟩) at the class γ_p of the discriminant group ℤ/2 × ℤ/54 of ℤ[6ω] with q(γ_p) ≡ −p/108 (mod 1), unique up to sign. j = 1 needs a principal J plane and m = 1 a principal dual CM plane; at every level exactly one of the 9 pairs has both, it is a diagonal pair (a, a) with weight ζ₃⁰ = 1, so c₁₁ does not see the character row (the front_law's C_photon = C_η); and that cell a is the W-fixed (Frob_p-fixed) cell at 13/13 levels (checked at packaging, `sl_carrier_check.sage`: 167 and 1013 against B(p), 5003/20021/50021 and the other eight against the front_law's dual cell) — read off, not derived from Frob_p. κ(p mod 27) = 4|cos(πb/27)|: 1.58432 (p ≡ 8), 1.14721 (14), 2.38863 (17), 3.57453 (11); it takes 9 distinct values on the 9 classes p ≡ 2 mod 3 (mod 27) (survey rows), and is a quadratic Gauss-sum-type quantity, **not the cubic residue symbol** of p, 2 or 3: the cubic character η enters only through the weights ζ₃^{b−a}, which drop out of c₁₁. The sign of C is set by p mod 4 (the parity of b, the 2-part of the discriminant group), not by a Legendre symbol: all 13 signs are reproduced, including 29033 (+) against 29303 (−), both ≡ 8 mod 27. Δ = c₁₄ − c₄₁ = 12√(p/108)·cos(2πb/27); against the front_law's one-point readings of g_odd(2) (which assume only the two shells (1,4), (4,1)): 5003 −56.048 vs −55.905, 10007 −33.129 vs −33.145, 20021 −136.506 vs −136.51, 50021 −74.068 vs −74.068, 100019 218.072 vs 218.07; the 0.26% at 5003 is the reading (the same reading applied to the lattice g gives −55.905376; the difference is the (1,7), (7,1) and higher shells), and g_odd(2) itself agrees to 7 digits at 5003 – 20021. The whole table depends only on p mod 108: at each of 12 levels it is σ_a(table at 5003) for one σ_a ∈ Gal(ℚ(ζ₅₄)/ℚ), times ε = ±1 on the entries with j, m both odd (a fixed by p mod 27, ε by p mod 4; j, m ≤ 28). Holdout: the closed forms of c₁₁, c₁₄, c₄₁ hold exactly (in ℚ(ζ₅₄)) at 503/503 primes 167 ≤ p < 20000, all 18 classes mod 108 occurring, each giving one value (none of the primes used to find the forms except 167, 1013, 5003). Support: no entry with j and m both even occurs at any of the 13 levels, and m = 16 and j = 27 occur at none although they are values of disc −108 forms (read from the stored tables at packaging, not explained); some cells vanish exactly (c₄₄, c₄,₂₈, c₉₉, c₉,₂₇, c₁₆,₄, c₁₆,₂₈, c₂₈,₄, c₂₈,₂₈ at 5003).
- NEG (`shell_lattice`, same receipt; H80 and §0.4 item 9 as registered: "the two shells are one conjugation … the same at the real place, different over ℚ", Tom's "they are different or the same thing seen different?"): **different things; the shells are not a ℚ(√5)-type conjugation.** (a) There is no split rank-2 sublattice with norm form jm. The edge is the theta of the rank-4, signature-(2,2) lattice (J plane) ⊕ (dual CM plane) with form (108/p)n(β) − Q*(ξ), glued by e(ξ·c(β)), weighted by ζ₃^{b−a}, evaluated on the majorants u·j + u⁻¹·m; j is the norm, in units p/108, of the part of a quaternion that anticommutes with the CM element, m the dual norm of the commuting part. Script 70's full 4-dimensional Poisson summation is the Fricke map; the edge is the half-Poisson in the CM plane, and ι = u ↦ 1/u moves the Poisson from the CM plane to the J plane. (b) The plane of a single term (β, ξ) is split over ℚ exactly when jm is a square ((1,1), (1,4), (4,1), (1,9), …) and otherwise non-split (ℚ(√7) for (1,7), ℚ(√13) for (1,13), ℚ(√3) for (1,27)): the run already contains both kinds, so "split versus non-split over ℚ" does not separate the pictures. (c) ℚ(√5) never occurs: 5 is inert in ℚ(ω), 5 divides every value of a disc −108 form to an even power, so jm ≠ 5·□ (the agent checked the values < 200 of the three forms; the packaging driver checks the stored table at 167, 1013, 5003 and five survey primes), and the coefficients lie in ℚ(ζ₂₇)⁺, which has no √5. (d) The Galois group that acts on the edge is Gal(ℚ(ζ₅₄)/ℚ), through p mod 108, not Gal(ℚ(√5)/ℚ). (e) ℚ(√d) ⊗ ℝ = ℝ ⊕ ℝ holds for every one of those planes and turns the Galois conjugation into the null-line swap, so the real-place coincidence is generic and carries nothing specific to √5; the golden ℚ(√5) of 167 lives in the spectral weights (3/2)(1 ± 1/√5) (`gross_waldspurger`), which cancel in S(n), not in the shells. What H80 gets right, now concrete: the window is the definite CM theta, the edge an indefinite (2,2) Siegel theta whose Mellin transform is K-Bessel, and the map exchanging the two definite planes is Fricke/Poisson, not Galois (the item's "the right map was W" stands in that sense; the thesis's Ch.4 §4.5.2c shells, "Shell 1 | 4 = σ₁ … Shell 2 | 4φ²" of the E₈ golden fold, are a different object).
- TEST (`shell_lattice`, same receipt; the (1, 3) question): **there is no (1,3) or (3,1) shell, for a lattice reason, and it is the conductor.** j and m run over the values of primitive forms of discriminant −108, {1, 4, 7, 9, 13, 16, 19, 25, 27, 28, 31, 36, 37, …}; 3 is never one, because a form [3, b, c] of discriminant −108 is forced to b = 6b″, c = 3b″² + 9, which is imprimitive: the cause is the conductor 6 of ℤ[6ω] (3 | 6; the order has no proper ideal of norm 3 although √−3 has norm 3 in ℤ[ω]), not the Möbius correction. The item's guess "if the shells are ℤ[ω]-ideal norms it should" fails because the shells are norms of the conductor-6 order and of its dual. H78's naive sum Σ_k r_K(k)·r_K(108n − pk) fails at k ≥ 2 for the related reason that the ℤ[ω] counts r_K(k) are nonzero at k = 3 whereas the true J-shell counts, those of disc −108 forms, vanish there; I5 of `gross_waldspurger` is the j = 1 shell read before the Poisson step. Numerically, with nothing fitted: the measured edge leaves room for |c₁₃|/√(p/108) < 2e−11 (5003), 5e−10 (10007), 3e−7 (20021), against |c₁₄|/√(p/108) = 5.49, 2.29, 6.68; the next odd-channel pairs after (1,4)/(4,1) at 4X are (1,7)/(7,1) at 2√7·X = 5.29X and (1,9)/(9,1) at 6X.
- TEST (`shell_lattice`, same receipt; a conjecture with its evidence, not a test of it; hint H81): **the level error of the η row is a finite Weil-representation sum.** For every prime p ≡ 2 mod 3, E_p(s) = Σ_{j,m} 2√(p/108)·w_jm(p mod 108)·(m/j)^{(s−1)/2}·K_{s−1}(4π√(jmp)/108), with w_jm ∈ ℤ[ζ₅₄] ∩ ℝ given by a finite Weil-representation (theta-lift) formula on the discriminant forms of the two disc −108 planes: the Siegel–Weil / Kudla–Millson lift of the (2,2) lattice restricted to the SO(1,1) torus; the CM-cell structure (S₃ on the three cells, W = Frob_p) would enter only through which pair carries which classes. For: I1 (the series is exact), c₁₁, c₁₄, c₄₁ in closed form, the Galois covariance at 12 levels against 5003, the holdout 503/503. Against, or open: the general w_jm was not written down; "the carrier is the W-fixed cell" is read off at 13 levels and not derived; the exact zeros are unexplained; the D row (the Fricke dual) and the trivial (photon) row were not computed (its c₁₁ = the η row's is argued from the weight-1 carrier, matching the front_law's 5-digit C_photon = C_η); nothing here bears on zeros of L(η) or RH (the series describes how the level approaches its limit). Lean candidates, not nodes: the half-Poisson identity Σ_{x∈L} e^{−λu n(x)} = Σ_{β∈π(L)} e^{−λu n(β)}(π/(λu√det Λ))Σ_ξ e(ξ·c(β)) e^{−π²Q*(ξ)/(λu)} (needs a rank-2 version of Mathlib's `Complex.tsum_exp_neg_quadratic`, `Analysis/SpecialFunctions/Gaussian/PoissonSummation.lean`); Mathlib at 0df444a has no Bessel K (the agent's `grep -i bessel` hits only Bessel's inequality and a docstring; the Prove2me FLT `besselKernel` cluster is being ported as unit 6 on `replan/unit6-bessel`); neither `StripLevel.fricke` (the full Poisson) nor the sealed `F_sub_L_eq` (the three-piece Mellin) sees the lattice split. Record: `compute/receipts/2026-10-26_shell_lattice/` (`RUN.md`, `RESULTS.md`, `proposal.md`, `tables.md`, `log.txt`, `data/`; code `compute/sage/shell_lattice.sage`, `compute/sage/shell_lattice/`; index `compute/INDEX.md`).
- FIX (`shell_lattice`; line numbers below are this file's at 2470a33, before this entry; the register's are `dag/plans/2026-10-26_hints_register.md` at the same commit): **four clauses of §0.4 items 8 and 9, of H79 and of the `front_law` addendum are answered or superseded; one sentence about the Möbius correction is corrected where it stands; nothing else is touched.** Searched §0.4, §0.5 and §8 for "shell", "(1, 3)", "cubic residue", "real place", "split", "node frequency", "not derived", "measured, not derived", "Möbius correction", "ℤ[ω]-ideal norms" and "Wick" and read each hit. (1) Superseded as a claim of identity, §0.4 item 9, l.179, title: "**The two shells are one conjugation: the same at the real place, different over ℚ.**", and l.182–184, "Since ℚ(√5) ⊗ ℝ = ℝ ⊕ ℝ through the two real embeddings, Galois conjugation IS the swap of the two factors, so over ℝ the two involutions are one map". Correction: the real-place statement is true and generic (it holds for ℚ(√d) of every plane the run contains, ℚ(√7), ℚ(√13), ℚ(√3) included) and carries nothing specific to √5; the two pictures are different objects (NEG above). (2) Superseded, §0.4 item 9, l.185–186: "the run's algebra is split (j, m rational, present at every level); the thesis's is ℚ(√5), non-split". Correction: the run's planes are split only when jm is a square and otherwise non-split over ℚ(√jm) (jm ≠ 5·□ always); the run is not "the split algebra". (3) Answered, §0.4 item 9, l.192, "exhibit the split rank-2 sublattice whose norm form is jm (or show there is none)": there is none; the edge is a signature-(2,2) Siegel theta. (4) Answered, l.193–194, "decide whether a (1, 3) shell exists for a lattice reason (if the shells are ℤ[ω]-ideal norms it should, at argument 2√3·X with nodes at 2πk/log 3, and it is not seen)": it does not exist, because 3 is not represented by a primitive form of disc −108 (the conductor 6 of ℤ[6ω]); the shells are norms of the conductor-6 order and its dual, not ℤ[ω]-ideal norms. (5) Answered, l.194, "and whether κ(p mod 27) is the cubic residue symbol of p": no; κ = 4|cos(πb/27)|, a quadratic Gauss-sum-type quantity, 9 values on the 9 classes mod 27. (6) Superseded, §0.4 item 8, l.175–176: "Status: measured, not derived; c_jm, κ and the sign of C are not read off the quaternion lattice (the coset decomposition of O ⊃ ℤ[6ω] ⊕ ℤ[6ω]j), the shell set rests on one node frequency", and its test "derive c₁₁, κ(p mod 27) and the (1, 4) coefficient from the lattice" (l.176–177). Correction: c₁₁, c₁₄, c₄₁, κ(p mod 27) and the sign of C are derived (exact at 13 levels, 503/503 holdout), the shell set is the set of values of disc −108 forms; the general c_jm is not (H81); the node frequency log 2 is the (1,4) pair, now with its coefficient. The same wording in the register's H79 (l.841, "c_jm, κ and the sign of C are measured, not derived from the quaternion lattice … the shell set rests on one node frequency", and its Status line l.845, "Open: why no (1,3) shell; derive c₁₄ − c₄₁ from the CM(−108) order by script 70's method") and in this file's `front_law` TEST bullet at l.3363 ("c_jm, κ and the sign of C are measured, not derived from the quaternion lattice … the shell set {1, 4, …} rests on one node frequency, log 2") and in the receipts' `RUN.md` of `front_law` ("c_jm, kappa and the sign of C are measured, not derived from the quaternion lattice") are superseded in the same words. (7) Answered, the `front_law` addendum at l.3365: "Open, and stated as such: the shell set {1, 4, …} rests on one node frequency; if the shells are ℤ[ω]-ideal norms a (1,3)/(3,1) pair at argument 2√3·X would decay more slowly than (1,4) and put nodes at 2πk/log 3, and the run does not say why it is absent; c₁₄ − c₄₁ is measured, and script 70's method … is the tool for deriving it from the CM(−108) order, not yet done anywhere": the (1,3) pair is absent because of the conductor 6; c₁₄ − c₄₁ = 12√(p/108)·cos(2πb/27) is derived from the CM(−108) order; the Hom lattices were rebuilt from `BrandtModule`, script 70 itself was not run. (8) Corrected where it stands, §0.4 item 7, l.168–169: "Test: pin the k ≥ 2 terms (the Möbius correction for non-optimal embeddings) at the 174 surveyed primes", and the `gross_waldspurger` report (RESULTS.md l.81, inherited unchanged): "The k ≥ 2 terms need the Möbius correction for non-optimal embeddings, which is not pinned down here": the attribution is superseded; the k ≥ 2 failure of Σ_k r_K(k)·r_K(108n − pk) is that the ℤ[ω] counts r_K(k) are nonzero at k = 3, where the true shell counts are those of the disc −108 forms (see the (1,3) bullet); H78's own text (register l.831) says only that "the k ≥ 2 terms of the error are not pinned down", which stays true, and the exact k ≥ 2 terms were not computed here either. Reading notes, nothing superseded: item 9, l.186–190, "the CM window is the definite part (ℚ(ω) imaginary quadratic, weight-1 theta), the edge shells the indefinite part (a two-sided exponential is the theta of a split rank-2 form; its Mellin transform is K-Bessel) … the right map was W": the definite/indefinite statement is confirmed in the sharper form (rank-4, signature (2,2), not a rank-2 split form) and the map exchanging the planes is Fricke/Poisson (W), not Galois, which is the item's own conclusion; "the thesis's Euclidean/Lorentzian dictionary … a proposal" is untouched. The `front_law` addendum's "ι = W on the edge rests on the `gross_waldspurger` identity … not rerun" is not rerun here either (the D row was not computed). The inherited text is left verbatim (the register is by date and is not rewritten); this item supersedes only the clauses named. `dag/plans/2026-10-26_hints_register.md` H80, H79, H78 and H81 (new), and §0.4 items 8 and 9 and §0.5, carry the pointers.

### 2026-10-26 (this repository; compute/receipts/2026-10-26_w_in_strip/)
- NEG (`w_in_strip`, receipt `compute/receipts/2026-10-26_w_in_strip/`, branch `exp/w-in-strip`; §0.4 items 8 and 9, hints H79, H80, H81, with H82 new; Tom: "w in the strip should be obvious is the connextion holds"; the prediction tested is the orchestrator's, written in conversation and copied into `proposal.md` before the run (proposal 13:04:45, first computation 13:05:27); a Sage/Python run by an agent in a scratch folder, 24 min from proposal to report ("about 30 min wall time, ≤ 3 processes, load 5 – 8" by the agent's count); the closed-form part (`compute/sage/w_in_strip.sage`) rerun at packaging at 5003 and 20021 and to t ≤ 52 and 70, and the agent's scripts rerun from the regenerated node arrays: the arrays and every json compared are byte-identical to the agent's): **"every zero of E₊ and of E₋ in 0 < Re s < 2 lies on Re s = 1" is false.** E(s) = Λ_S(s) − 6Γ(s)(√p/2π)^s L(η, s) is the Mellin transform of the edge θ_S − 6θ_target (the sealed `F_sub_L_eq` rearranged), ι: g(u) ↦ u⁻²g(1/u) is s ↔ 2 − s, E± = (E(s) ± E(2−s))/2 is the Mellin transform of g± = (g ± ιg)/2. The orchestrator's prediction was that the two W-parity parts are line-zeroed by Pólya for a single shell plus the sinh factor, so that the off-line zeros of the level come only from 6Φ_target + E₊ + E₋. In the registered box 0 < Re s < 2, 0 < Im s ≤ 40 (cell winding on a 0.02 grid and Newton refinement, equal to the boundary winding at step 0.002 and to the number of distinct zeros): **5003** (2X = 8.23, 4X = 16.46): E₊ 12 zeros, 12 on the line; E₋ 14 zeros, 12 on the line and **a pair off it at 0.0425 + 32.8794i and 1.9575 + 32.8794i** (mpmath, incomplete-Gamma closed form: |E₋| = 7.3e−36 at the zero against 9.4e−23 … 1.06e−22 on a circle of radius 0.03 around it, winding 1.000; small-rectangle winding 1.00), so the registered P1 fails; **20021** (2X = 16.46, 4X = 32.93): E₊ 6/6 and E₋ 9/9 on the line, P1 passes in the box. On-line zeros sit at |Re s − 1| ≤ 7e−15. Post-registration, same code, nodes at 256 bits and again at 384 (midpoints equal to the last float64 bit): 5003 to t ≤ 52, a second off-line E₋ pair at 0.6233 + 50.7044i (mpmath |E₋| = 2.5e−47 against 1.5e−34 at distance 0.05); 20021 to t ≤ 70, E₋ pairs inside the strip at 0.6744 + 55.5048i (|E₋| = 2.3e−51 against 2.6e−38), 0.3451 + 63.3686i, 0.0724 + 66.7477i (mirrors at 2 − Re s); wide strip −2 < Re s < 4 to t ≤ 40: E₊ pairs at −0.4286 + 18.4036i (5003; |E₊| = 9e−27 against 5e−13 at distance 0.05) and −0.0136 + 31.2113i (20021, 0.0136 outside the strip; 2.7e−36 against 5e−22), and E₋ at −0.5422 + 36.3575i (5003). So at both levels E± have off-line zeros; inside the registered box only at 5003, and at 20021 from t = 55.5. Registered verdict: negative.
- TEST (`w_in_strip`, same receipt; the closed forms and the line test): **the ι-parity parts of the edge have closed forms from the `fricke` field, and E± are half-line integrals.** With S± = (S ± D)/2, θ_c(u) = Σ c(n)e^{−(2π/√p)nu} and θ_S(1/y) = y²θ_D(y) (D as Sage stores it): for u ≥ 1, g₊(u) = θ_{S⁺−3a}(u) − 3√(p/108)·u⁻¹θ_a(up/108), g₋(u) = θ_{S⁻−3a}(u) + 3√(p/108)·u⁻¹θ_a(up/108), g±(u) = ±u⁻²g±(1/u) for u < 1; both coefficient vectors vanish on the window (S⁺ = S⁻ = 3a for n ≤ N), so E±(s) = ∫₁^∞ g±(u)(u^{s−1} ± u^{1−s})du = Σ_n (S^± − 3a)(n)[(λn)^{−s}Γ(s, λn) ± (λn)^{s−2}Γ(2−s, λn)] ∓ 3√(p/108)·Σ_m a(m)[(μm)^{1−s}Γ(s−1, μm) ± (μm)^{s−1}Γ(1−s, μm)], λ = 2π/√p, μ = λp/108. Checked: at real u = 1.1, 1.25, 1.5, 2 (mpmath dps 60, ι g from the direct sums θ_S(1/u) − 6θ_a(1/u) with no use of the fricke relation) g₊ + g₋ = g to 8e−57 and g± = (g ± ιg)/2 to 3.9e−54 (5003) and 4.6e−46 (20021) relative to g±, so the rows satisfy θ_S(1/u) = u²θ_D(u) and the window dual to that accuracy; E(2−s) by the D row, E± from node values of g± on rotated rays (ball arithmetic, 256 and 384 bits) against the mpmath incomplete-Gamma closed form and against the Lean three-piece form at s and at 2−s: 2e−17 … 2.6e−15 at 8 points per level on and off the line, t = 2 … 38; the line test (E₊(1+it) = Re E, E₋(1+it) = i·Im E against the receipt's float `EdgeMellin`, an independent code path, 0.1 ≤ t < 40): 2.7e−13 and 1.5e−13 of |E| (3.3e−14, 4.0e−14 at 5003), |Im E₊|/|E₊| ≤ 6e−13, |Re E₋|/|E₋| ≤ 2.6e−12; band-edge continuity 7e−14. This is `RH.Mellin.inv_eq` and `RH.Mellin.im_eq_zero_of_inv_fixed` read on the η row's edge, numerically; that ι is the Fricke W on the edge (the `gross_waldspurger` identity "(s ↔ 2 − s) ∘ W = identity on the window data") is not rerun here. Sage's ball radii are not rigorous at large rotation angles (relative radius 1 from t ≈ 24); correctness rests on the 256/384-bit agreement and the mpmath references.
- TEST (`w_in_strip`, same receipt; Pólya, the single shells, the turning points): **Pólya's protection is per shell, and below the turning points the on-line zero sets of E± are exactly the single-shell ones.** The winding of K_ν(x) over 0.05 ≤ Re ν ≤ 40, 0 ≤ Im ν ≤ 40 is 0.0000 for x = 2X and x = 4X at 5003 and 20021 (adaptive boundary, 1600 – 1900 mpmath evaluations each), with 16, 8, 8 and 1 zeros on Re ν = 0 to t ≤ 40 (first 12.03, 21.22, 21.22, 38.91): Pólya 1926 / de Bruijn 1950, the known theorem, checked. So 2C·K_{s−1}(2X) has all its zeros on Re s = 1, and so has the odd pair 2Δ·sinh((s−1) log 2)·K_{s−1}(4X) (Pólya plus the zeros of sinh). Off the line, at σ ∈ {0.5, 0.75, 1.25, 1.5}: E₊ against 2C·K_{s−1}(2X), C = g(1)e^{2X} = −10.7832 / −15.6198, for t < 2X: max 7.5e−6 at 20021 (P3 PASS), 2.5e−3 at 5003 (90th percentile 9.5e−4; FAIL by the registered 1e−3; the known N = 46 residual of the one-shell fit); E₋ against 2Δ·sinh((s−1) log 2)·K_{s−1}(4X), Δ = c₁₄ − c₄₁ = −55.9054 / −136.5058 read from g₋(2) (−55.761 / −136.504 from E₋(1+2i)), for t < 4X: max 5.1e−3 at 20021 (P2 PASS; median 5e−5), 6.2e−2 … 9.6e−2 at 5003 (FAIL by 1e−2). On the line, below the turning points, E₊ has no zeros at all until 11.995 (5003) and 21.229 (20021), where those of K_{it}(2X) begin (12.03, 21.22); E₋ vanishes at the sinh nodes (20021: 4.5324, 9.0647, 13.5971, 18.1294, 22.6618, 27.1946, 31.7277, 36.2441 against πk/log 2 = 4.5324, …, 31.7265, 36.2589) and then at 38.8976, the first zero of K_{it}(4X) (38.91). Both single-shell forms fail above the turning points (E₊ median relative error 0.14 on t ∈ [10, 15) at 5003 and 0.19 on [25, 30) at 20021; E₋'s two-shell form holds longer at 20021, 2.6e−3 on [30, 35), 6e−2 on [35, 40)). The single-shell regime is the range t ≲ 2X – 4X = 0.116√p – 0.232√p, which grows like √p.
- TEST (`w_in_strip`, same receipt; P5, the cancellation; hint H82): **below about 2X the off-line zeros of Λ_S are the balance Φ + E₊ = 0, and no piece vanishes.** Φ = 6Γ(s)(√p/2π)^s L(η, s) computed independently of E (Λ_η from a(n) by the mpmath incomplete-Gamma split, weight 1, conductor 108, ε = +1; equal to PARI's ζ_{ℚ(∛2)}/ζ at three points to all float digits). At every one of the 39 off-line zeros of Λ_S at 5003 and 40 at 20021 (`sector_split`'s `zeros_<p>.json`), Φ + E₊ + E₋ = 0 to ≤ 2.4e−12 of the largest piece (2e−9 at 20021) and Λ_S itself (`fz_common.QR`) is ≤ 1.2e−12 (4.3e−9) of it. At 5003 the seven zeros with t ≤ 10.73, among them the four named, have |Φ| and |E₊| equal to within 0.006% … 5.8%, arg E₊ − arg Φ = π to 0.051, and |E₋|/|E₊| = 6e−4 … 7e−2: 0.534 + 7.201i (|Φ| 1.074e−4, |E₊| 1.073e−4, |E₋| 5.3e−7), 0.557 + 8.648i (2.283e−5, 2.288e−5, 1.1e−7), 0.560 + 9.825i (4.52e−6, 4.58e−6, 7.8e−8), 0.470 + 10.725i (9.41e−7, 9.96e−7, 7.4e−8); at 20021 the 21 zeros with t ≤ 24.1 likewise (|E₋|/|E₊| = 2e−7 … 5.6e−2, phase to 0.030). Above 2X all three pieces are comparable (|E₋|/|E₊| = 0.25 … 4.4 at 5003, 0.14 … 10 at 20021), a three-way balance. The smallest piece-to-largest ratio at 5003 is 6.2e−4 at 0.5019 + 4.5361i, where E₋ is near its own sinh node 1 + 4.5408i: under the registered 1e−3, so "none vanishes" holds at 38 of 39 zeros by the letter and at 39 of 39 in substance; P5 was registered for 5003 only, and by the same line 16 of the 40 zeros at 20021 have E₋ below 1e−3 of the largest (smallest 2.1e−7). Read plainly: the brief's "the off-line zeros come from 6Φ + E₊ + E₋" is right, and in the low range the sum is effectively Φ + E₊, the zeros near ½ + iγ_η where the W-even edge error cancels the target, with E₋ a correction of 1e−3 … 1e−1; this describes the zeros, it does not say why Φ and E₊ are opposite in phase (H82, UNTESTED).
- NEG/TEST (`w_in_strip`, same receipt; the controls): **the line-zeroing of W-parity parts is generic for rows with no target and is broken by subtracting the target.** The three random photon-free vectors of `sector_split` at 5003 (raw and bal; 6 runs, the bal ones are per-sector rescalings of raw and have the same zeros) have no CM window and no target, so E := Λ_S and E± are their two W-sectors: all 65 zeros of each sector are on Re s = 1 (|Re s − 1| ≤ 5.6e−14), reproducing `sector_split` part D with this code; the η row's own sectors Λ± are too (`sector_split`: 65/65 at 5003). The η edge parts E± = Λ± − Φ± are not. The control answers the brief's question "does the window matter" with yes, in the opposite sense to the prediction: removing the window part makes the parts worse, not better, and line-zeroing is a property of the sectors (positive combinations of same-sign L-functions, `sector_split`), not of the edge. A control with a fake target (to separate "window" from "target subtraction") was not designed.
- TEST (`w_in_strip`, same receipt; post hoc, two points, and a cross-check; nothing registered): **the mechanism is the sum of shells.** The (1,4)/(4,1) pair carries 2^{±(s−1)}, whose size 2^{±(σ−1)} grows off the line, so a sum of K's with different arguments has zeros where the two terms balance, and these approach the line as t grows past the turning points. The two-term model 2C·K_{s−1}(2X) + 2Σ·cosh((s−1) log 2)·K_{s−1}(4X), Σ = c₁₄ + c₄₁ = −45.50 from g₊(2), has a zero at −0.01360 + 31.2097i at 20021 against the measured off-line E₊ zero −0.01358 + 31.2113i (the two terms equal in size there, ratio 1.001); at 5003 it has −0.558 + 18.765i against −0.429 + 18.404i (ratio 1.09). The off-line E₋ zeros need a third shell (about 2.0 × 4X at 5003, 1.7 × 4X at 20021), not fitted. Cross-check at packaging (`compute/sage/w_in_strip/cross_sigma_delta.py`): the run's Σ and Δ against the `shell_lattice` closed forms Σ = c₁₄ + c₄₁ = 4√(p/108)cos(2πb/27), Δ = c₁₄ − c₄₁ = 12√(p/108)cos(2πb/27) (b² ≡ −p mod 27, b ≡ (p−1)/2 mod 2): at 20021 (b = 16) Σ = −45.502066, Δ = −136.506198 against the run's −45.501812 (relative −5.6e−6) and −136.505774 (−3.1e−6); at 5003 (b = 17) Σ = −18.682734, Δ = −56.048202 against −18.650656 (−1.7e−3) and −55.905376 (−2.6e−3), the one-point reading that assumes only the (1,4)/(4,1) shells (`shell_lattice` found the same 0.26%); re-solving the model with the lattice constants moves the 20021 zero by 1e−5 and the 5003 zero to −0.56097 + 18.76537i, no closer to the measured one.
- TEST (`w_in_strip`, same receipt; Lean candidates, not nodes): (a) for X > 0 and Re s ≠ 1, ∫₀^∞ u^{s−2}e^{−X(u+1/u)}du ≠ 0, i.e. `mellin (fun u => u⁻¹ * exp(−X(u + u⁻¹))) s ≠ 0` (Pólya; classical proof through the modified Bessel equation in x for f(x) = ∫₀^∞ u^{ν−1}e^{−x(u+1/u)/2}du: multiply by f̄/x and integrate over (x₀, ∞) to get Im(ν²)∫_{x₀}^∞|f|²dx/x = boundary term at x₀, which vanishes if f(x₀) = 0, so Re ν·Im ν = 0, and real ν is excluded by positivity; no Bessel library needed; whether Mathlib at 0df444a has Bessel K was not checked, the Prove2me FLT `besselKernel` cluster is being ported as unit 6 on `replan/unit6-bessel`). (b) The ι-odd part of u⁻¹(a e^{−X(ju+m/u)} + b e^{−X(mu+j/u)}) has Mellin transform 2(a − b)·sinh(((s−1)/2) log(m/j))·K_{s−1}(2X√(jm)), vanishing only on Re s = 1 and at s = 1 + 2πik/log(m/j); the even part is 2(a + b)·cosh(…)·K. (c) NOT to be stated: "every zero of E± in 0 < Re s < 2 lies on Re s = 1" (false at 5003 for E₋ at 0.0425 + 32.8794i); no statement about sums of two shells is line-zeroed in general, and a true replacement would need a single-shell-dominance hypothesis (an inequality between consecutive shells in a region of the s-plane), not formulated. Not run, not done: other levels (167, 1013, 10007, 50021, 100019); a third-shell fit; the lattice derivation of c₁₄ ± c₄₁ in the agent's run (it is `shell_lattice`'s); controls at 20021 (no W cached) and with a fake target; any Lean. Nothing here bears on the zeros of L(η) or on RH: the run describes how the level error E sits between Φ and Λ_S, and its parity parts. Record: `compute/receipts/2026-10-26_w_in_strip/` (`RUN.md`, `RESULTS.md`, `proposal.md`, `tables.md`, `log.txt`, `data/`; code `compute/sage/w_in_strip.sage`, `compute/sage/w_in_strip/`; index `compute/INDEX.md`).
- FIX (`w_in_strip`; line numbers below are this file's at de50f30, the head of branch `exp/w-in-strip` before this entry; the register's are `dag/plans/2026-10-26_hints_register.md` at the same commit): **no clause of the committed text states or implies that the ι-even and ι-odd parts of the edge have their zeros on Re s = 1 in the strip, or that "W in the strip" follows from the shell swap; nothing is superseded.** Searched this file and the register for "Pólya", "line-zeroed", "zeros on Re s = 1", "every zero", "W in the strip", "sinh", "Hermite", "even part", "odd part", "ι-even", "ι-odd", "E₊" and "E₋" and read each hit in §0.4 items 8 and 9, in §8 2026-10-26, and in H79, H80, H81, H2, H35. The claim is recorded here as the superseded one, with its source: **orchestrator, 2026-10-26, before the run (in conversation, on Tom's "w in the strip should be obvious is the connextion holds", and in `proposal.md`): "EVERY zero of E₊ and of E₋ in 0 < Re s < 2 lies on Re s = 1 … the off-line zeros of the level come only from the sum 6Φ_target + E₊ + E₋".** The sentence that the W-parity parts make the finite level a Hermite–Biehler object is not in §0.4 item 9 (l.182 – 203 contain no "Hermite"); the only Hermite–Biehler sentence on the W-colours is in the `sector_split` bullet at l.3349, "Hermite–Biehler across the level's line is therefore the interlacing of the two colours, and it is generic for photon-free Brandt vectors at these heights", which is about Λ± and which the control above confirms (65/65 line-zeroed for random rows); left as written. Clauses read and left standing, because they are about Re s = 1 or about the coefficients and not about zeros in the strip: (1) l.3372, the `front_law` addendum, "For real g on Re s = 1, Re E is the Mellin transform of (g + ιg)/2 and i·Im E that of (g − ιg)/2, so an ι-fixed edge has Im E ≡ 0 exactly" — true, now also checked numerically on the η row (E₊ = Re E, E₋ = i·Im E to 3e−13); (2) l.3370, "the W-even part carries c_jm + c_mj, the W-odd part c_jm − c_mj" — consistent with the Σ and Δ of this run (cross-check above); (3) l.187 – 188, §0.4 item 9, "in both the even part is the symmetric combination and the odd part the antisymmetric one, and the −1 sector lives in the odd part" — a statement about the involution, untouched; (4) l.3348, the `sector_split` bullet, "Every zero of Λ⁺ and Λ⁻ in 0 < Re s < 2, 0 < Im s ≤ 40 is ON Re s = 1" — true for the sectors Λ± and confirmed by the control; the edge parts E± = Λ± − Φ± are a different object and do not inherit it (that is the NEG above, not a correction of this clause); (5) register l.839 and l.846 (H79), "The W-odd channel carries the second shell pair (1, 4)/(4, 1) (Im E(1+it) = 2(c₁₄ − c₄₁) sin(t log 2) K_{it}(8π√p/108) …)" and "Im E is the Mellin transform of the ι-odd part" — on the line, true. The inherited text is left verbatim (the register is by date and is not rewritten). `dag/plans/2026-10-26_hints_register.md` H79, H80, H81 (a line each) and H82 (new), and §0.4 items 8 and 9 and §0.5, carry the pointers.

### 2026-10-26 (this repository; compute/receipts/2026-10-26_diagonal_shells/)
- NEG (`diagonal_shells`, receipt `compute/receipts/2026-10-26_diagonal_shells/`, branch `exp/diagonal-shells`; §0.4 items 8 and 9, hints H79, H81, with H83 new; Tom: "is 5 at where they swap?" and "run it"; the conjecture tested is the orchestrator's, written in conversation and copied into `proposal.md` before the run (proposal 13:24:55, first build 13:25:25); a Sage run by an agent in a scratch folder, 12 min from proposal to report ("about 2 min of CPU on at most 2 workers" by the agent's count); the exact part (`compute/sage/diagonal_shells.sage`, the `shell_lattice` machinery at JM = 100 with a 12-item rule) rerun at packaging at 167, 1013, 5003 and at the other 16 levels, the tables byte-identical to the agent's and the rule `hold` at all 19, and the agent's scripts rerun from them with every json and log byte-identical): **"c_jj = 0 for every j > 1, so the ι-fixed part of the edge is the single leading shell (1,1)" is false.** ι: u ↦ 1/u swaps (j,m) ↔ (m,j), so the ι-fixed shells are the diagonal j = m. At 19 levels (167, 1013, 5003, 20021 and the smallest prime above 1013 in each of the 15 other classes of p ≡ 2 mod 3 mod 108: all 18 classes), exactly in ℚ(ζ₅₄): c_jj ≠ 0 for j = 1, 7, 13, 19, 25, 31, 37, 43, 61, 67, 73, 79, 91, 97 and c_jj = 0 for j = 4, 9, 16, 27, 28, 36, 49, 52, 63, 64, 76, 81, 100 (the 27 diagonal values j ≤ 100 of the primitive disc −108 forms). The smallest counterexample is c₇₇ = −2σ₇(c₁₁); the one derived before the run, c₂₅,₂₅ = σ₂₅(c₁₁) = 4√(p/108)cos(25πb/27), is never 0. Registered verdict: negative.
- TEST (`diagonal_shells`, same receipt; the closed form of the diagonal, found after the run, exact at the same 19 levels): **c_jj = λ(j)·σ_j(c₁₁) = λ(j)·4√(p/108)·cos(πjb/27)**, b² ≡ −p (mod 27), b ≡ (p−1)/2 (mod 2), σ_j: ζ₅₄ ↦ ζ₅₄^j, with λ multiplicative on the j seen: λ(ℓ) = −2 at the primes ℓ ≡ 1 mod 3 where 2 is not a cube (7, 13, 19, 37, 61, 67, 73, 79, 97), λ(ℓ) = +4 where 2 is a cube (31, 43), i.e. λ(ℓ) = 2a_η(ℓ); λ(25) = 1, λ(91) = 4 = λ(7)λ(13), λ(49) = 0 (a_η(49) = 0). cos(πjb/27) ≠ 0 for j prime to 6, so the ι-fixed part of the edge has infinitely many shells. λ is matched to the 14 values, not derived.
- TEST (`diagonal_shells`, same receipt; where the exact zeros come from, P2, and the zero rule, P3): **with P_ab the pair sums of the coefficient formula and Q_k their sum over the pairs with b − a ≡ k mod 3, Q₁ = Q₂ at every (j,m), so c_jm/√(p/108) = Q₀ − Q₁, and c_jm = 0 ⇔ Q₀ = Q₁ = Q₂**: the shell is spread evenly over Cl(ℤ[6ω]) ≅ ℤ/3 and 1 + ζ₃ + ζ₃² kills it (checked at every zero at 19 levels). No zero comes from one pair's ξ-sum or from the gluing phase alone (all 194 zeros at 5003 have nonzero pair sums); at 172 of the 194 the photon (trivial) row 3Q₀ is nonzero, so those zeros are specific to η; the other 22 are the row j = 27 with 9 ∤ m, where the photon row vanishes too. **The zero rule, frozen after reading only 167, 1013, 5003 (`rule_frozen.md`, 13:30:06) and exact on all 729 cells of the square V × V (V the 27 values ≤ 100 of the disc −108 forms) at the 16 held-out levels, 194 zeros each:** c_jm = 0 ⇔ (2|j and 2|m) or (9|j and 9|m) or j = 27 or m ∈ {16, 49, 64, 81}. The zero map is level-independent (I5 of `shell_lattice` extended to j, m ≤ 100). The column law beyond 100 (pre-registered, met, 5003, m ≤ 1000, j ∈ {1, 7, 13, 19, 25}): a column vanishes for every j or for none, and for m prime to 6 exactly when a_η(m) = 0 (49, 169, 361, 637, 931; predicted 169 and 361 zero, 961 nonzero: all as predicted); the ring class field is ℚ(ω, 2^{1/3}), so the three ideals of norm ℓ² at such an ℓ fall in three classes (a sketch, not a proof). **Not derived:** the 2- and 3-adic part (columns with v₂ ≥ 4 or v₃ ≥ 4 vanish; the row j = 27 is η-zero for all m ≤ 1000; "both even" and "both divisible by 9" have only a class-number-one heuristic) needs the local Weil-representation computation at 2 and 3; the rule is asymmetric (the m side, the dual CM plane, carries the Hecke law).
- TEST (`diagonal_shells`, same receipt; 5, P4, with two identities derived before the run; the answer to Tom's question): **5 is never a shell index, and 25 crosses the swap at no cost.** 5 is inert in ℚ(ω) and prime to 108, so 5 | Q(v) ⇒ 5 | v for a primitive disc −108 form and a value divisible by 5 is 25·(a value). (S) c_{25j,m} = c_{j,25m} (β = 5β′, c(5β′) = 5c(β′), ξ·5c = (5ξ)·c) and (G) c_{25j,25m} = σ₂₅(c_jm) are exact at 19 levels; c_{1,25} = c_{25,1} = σ₅(c₁₁) = 4√(p/108)·cos(5πb/27), never 0 (over √(p/108): −2.3886 at 167, −3.9730 at 1013, −3.5745 at 5003). **"Is 5 at where they swap?": yes, in this sense — 5 lives only on the swap's fixed locus:** 5 itself never appears; the pair (1,25)/(25,1) is ι-symmetric and feeds only Re E; the ι-fixed shell (25,25) = σ₂₅(c₁₁) is never 0 and is a counterexample to the empty diagonal. None of it involves √5: the coefficients stay in ℚ(ζ₂₇)⁺ and 25 acts through σ₅ ∈ Gal(ℚ(ζ₅₄)/ℚ).
- TEST (`diagonal_shells`, same receipt; c₁₇ and c₇₁ against the measured edge, P5, and the swap ratio, post hoc): **c₁₇, c₇₁ read fit-free off the measured g** (`fl_common.g_edge` on the cached rows, minus the three closed-form shells, times u*·e^{X(ju*+m/u*)} at the shell's saddle u* = √7, 1/√7) equal the same reading of the lattice series at 2.4e−11 and 2.0e−12 at 5003 and 1.8e−7 and 3.5e−6 at 20021 (the float floor of g − closed forms), and each reading minus the lattice coefficient is the lattice's own contamination by the other shells (1.35332784 against 1.35332784 at 5003); c₁₇/√(p/108) = 3.34195 (5003), 2.38863 (20021), c₇₁ = −2c₁₇. **The swap ratio ρ(j,m) = c_{m,j}/c_{j,m} is rational and level-independent for 161 of the 213 swapped pairs j < m with both entries nonzero** (the agent's examples of the others have 9 | m); ρ(1,ℓ) = −2 when 2 is not a cube mod ℓ and +1 when it is (31, 43); ρ(1,4) = −1/2, ρ(1,25) = 1, ρ(1,91) = 4; multiplicative on these m. So the ι-odd part of the pair, c_{1m} − c_{m1} = (1 − ρ)c_{1m}, vanishes exactly for m = 25 (by S) and m = 31, 43, and it feeds Im E(1+it) at frequency ½ log m: the cubic residue symbol of 2 decides whether a swapped pair is odd (κ itself was not that symbol, `shell_lattice`). Post hoc; two levels for P5.
- TEST (`diagonal_shells`, same receipt; a Lean candidate, not a node): the `decide` certificate that 5 never divides a value of a primitive disc −108 form without dividing the vector, `(∀ x y : ZMod 5, x^2 + 27*y^2 = 0 → x = 0 ∧ y = 0) ∧ (∀ x y : ZMod 5, 4*x^2 + 2*x*y + 7*y^2 = 0 → x = 0 ∧ y = 0) ∧ (∀ x y : ZMod 5, 4*x^2 − 2*x*y + 7*y^2 = 0 → x = 0 ∧ y = 0)` (the agent's text, not compiled here; a `Certificates/` candidate); S would need the half-Poisson set-up of `shell_lattice`, which does not exist. Not done: the D row, the derivation of λ and of the 2-/3-adic rules, the column law beyond 100 at any level but 5003; no Lean. Record: `compute/receipts/2026-10-26_diagonal_shells/` (`RUN.md`, `RESULTS.md`, `proposal.md`, `rule_frozen.md`, `tables.md`, `log.txt`, `data/`; code `compute/sage/diagonal_shells.sage`, `compute/sage/diagonal_shells/`; index `compute/INDEX.md`).
- FIX (`diagonal_shells`; line numbers below are this file's at 6c9b18e, the head of branch `exp/diagonal-shells` before this entry; the register's are `dag/plans/2026-10-26_hints_register.md` at the same commit; the receipts' are those of the committed `RESULTS.md`): **the clauses that call the exact zeros of the coefficient table unexplained are answered by the zero rule; no clause of the committed text states that the ι-fixed part of the edge is one shell; nothing else is superseded.** Searched this file, the register, `dag/plans/2026-10-26_lean_candidates.md` and the `front_law`, `shell_lattice`, `w_in_strip` receipts for "fixed locus", "single shell", "one shell", "one-shell", "ι-fixed", "fixes (1,1)", "diagonal", "leading shell", "unexplained", "not explained", "not understood", "both even", "never occur" and "third shell" and read each hit. (1) **Superseded as "unexplained" (answered, with the 2-/3-adic part still not derived):** l.3382, the `shell_lattice` H81 bullet, "Against, or open: the general w_jm was not written down; … the exact zeros are unexplained;"; l.3379, the `shell_lattice` closed-forms bullet, "Support: no entry with j and m both even occurs at any of the 13 levels, and m = 16 and j = 27 occur at none although they are values of disc −108 forms (read from the stored tables at packaging, not explained); some cells vanish exactly (c₄₄, c₄,₂₈, c₉₉, c₉,₂₇, c₁₆,₄, c₁₆,₂₈, c₂₈,₄, c₂₈,₂₈ at 5003)"; the register's H81, l.859, "some entries vanish for reasons not understood (c₄₄, c₉₉, … at 5003; no entry with j and m both even at any of the 13 levels; m = 16 and j = 27 never occur)"; the `shell_lattice` `RESULTS.md` l.11, "some exact zeros (c44, c99, ...) are unexplained", l.231, "Some cells vanish (c₄₄, c₉₉, …) and that is not explained", and the packaging note l.26, "no entry with j and m both even occurs at any of the 13 levels, and m = 16 and j = 27 occur at none of them although 16 and 27 are values of disc -108 forms (I2 is an inclusion, not an equality). Not explained here." Correction: the zero set on the square of values ≤ 100 is c_jm = 0 ⇔ (2|j and 2|m) or (9|j and 9|m) or j = 27 or m ∈ {16, 49, 64, 81}, exact at 19 levels (194 zeros of 729 cells each), and each zero is a class-group cancellation, Q₀ = Q₁ = Q₂ (so "no entry with j and m both even" and "m = 16 and j = 27 never occur" are two clauses of the rule, and the eight cells named are 8 of its 194 zeros); the 2-/3-adic clauses are read off, not derived, and the general w_jm of H81 is still not written down. The inherited text is left verbatim. (2) **Reading note, nothing superseded:** l.3391, the `w_in_strip` bullet, "The off-line E₋ zeros need a third shell (about 2.0 × 4X at 5003, 1.7 × 4X at 20021), not fitted": it names a Bessel argument, not a shell; at 2.0 × 4X, jm = 16, the lattice has only (16,1) (c/√(p/108) = −0.6977 at 5003, +4.753 at 20021) with (1,16) = (4,4) = 0 by the zero rule, i.e. a purely ι-odd entry; at 1.7 × 4X no jm is that value (the nearest, jm = 13, is 1.80 × 4X); not tested against the E₋ zeros here (no E₋ computed). (3) **The superseded claim, recorded with its source:** **orchestrator, 2026-10-26, before the run (conversation, copied into `proposal.md`): "c_jj = 0 for every j > 1, so the ι-fixed part of the edge is the single leading shell (1,1) and everything else is swapped pairs."** No committed clause states it: l.3375, the `front_law` addendum, "ι sends the shell (j, m) = u⁻¹e^{−X(ju + m/u)} to (m, j), so it fixes (1,1) and swaps (1,4) ↔ (4,1)" and "so an ι-fixed edge has Im E ≡ 0 exactly: the one-shell form's failure for Λ⁻ was a parity fact", the register's H79, l.846, "swaps (1,4) ↔ (4,1), fixes (1,1), so Im E is the Mellin transform of the ι-odd part", and `front_law` `RESULTS.md` l.499 are true and not exhaustive ("fixes (1,1)" does not say "fixes only"; the "one-shell form" is the (1,1) shell alone, the leading term of an edge whose ι-fixed part is the whole diagonal); the parity fact stands because every diagonal shell is ι-fixed. (4) Clauses read and left standing: l.3380 (c), "5 is inert in ℚ(ω), 5 divides every value of a disc −108 form to an even power, so jm ≠ 5·□" (sharpened by this run: 5 divides no index except through 25, and S, G hold); l.3375 on "(i) … the Galois map √5 ↦ −√5" (a different involution on different shells; 5 and √5 do not meet in this table). The inherited text is left verbatim (the register is by date and is not rewritten). `dag/plans/2026-10-26_hints_register.md` H79, H81, H82 (a line each) and H83 (new), and §0.4 items 8 and 9 and §0.5, carry the pointers.

### 2026-10-26 (this repository; compute/receipts/2026-10-26_far_left_zeros/)
- TEST (`far_left_zeros`, receipt `compute/receipts/2026-10-26_far_left_zeros/`, branch `exp/far-left-zeros`; §0.4 items 7 and 10, hints H84, H78, H82, with H85 new; Tom: "is the far left windows just 2 and 3" and "write it up in the notes unless you can find something else that connects"; registered verdict positive; the prediction tested is the orchestrator's, committed on `notes/far-left-zeros` (f9326ca) and copied verbatim into `proposal.md` before the run (proposal 20:45:10, first computation 20:48:01); a Python / numpy / mpmath run (Sage only for r_K) by an agent in a scratch folder, 25 min from proposal to report; the cheap part (`compute/sage/far_left_zeros.py`, a 6-item rule) rerun at packaging in 33.5 s and every one of the agent's scripts rerun from the same rows, every zero list bit-identical and `tables.md` byte-identical): **the far-left zeros of Λ_S are the zeros of the ideal-count series Σ_{108n<2p} 2·r_K(108n − p)·n^{−w}.** With P_D(w) = Σ_{n≥N₀} D_Sage(n) n^{−w} = −Σ D_Lean(n) n^{−w} (from the Lean's `fricke` and `completed`, and `sector_split`'s sign), the zeros of Λ_S at s = 2 − w are the zeros of P_D. P1: at 5003 on [5, 20] × (0, 1200] the argument-principle count is 23 = the number located, on two grids; the 23 zeros of the `dual_remainder` receipt are reproduced to 1.2e−13, no extra zero (the receipt missed none there), no real zero, floats against mpmath (dps 30) 1.1e−12. P2: the ideal-count series alone (30 nonzero terms, n = 47 … 92, no Brandt data) has exactly 23 zeros on the box, and every zero with Re w ≥ 8 is within 0.025 of the full row's (pass line 0.5; median difference 0.19 on Re w ∈ [5, 6), 2.6e−3 on [10, 16), 2e−4 on [16, 20)); at 20021 (Re w ≥ 19.8) 23 / 23 to 1.2e−5 and at 50021 (Re w ≥ 20) 46 / 46 to 3.7e−5. **I5, D(n) = 2·r_K(108n − p), holds for every n ≥ N₀ with 108n < 2p at 5003, 20021, 50021: 46, 185, 463 values, 0 mismatches**; r_K against Sage 0 mismatches. P5 (control): the photon row's dual has no zeros on the box, and none for Re w > 1.64.
- NEG (`far_left_zeros`, same receipt; the clauses of §0.4 item 10 and H84 that the positive result does not carry): **"march left linearly in p" as registered fails, and so do the two-term heuristic and the polynomial approximation.** P3a (box [5, 20] × (0, 1200·N₀/47]): 23, 76, 202 zeros; median Re w 7.35, 7.66, 8.62 (÷N₀: 0.156, 0.041, 0.019); mean spacing 52, 62, 59 (÷2πN₀: 0.177, 0.053, 0.020): FAIL (a constant density of about 1/55 per unit height on a fixed band; the proposal had said in advance that the first clause could not pass on a band capped at Re w = 20). P3b (the scaled box, added to the proposal before the run): 20021 PASS (23 zeros as at 5003, spacing/2πN₀ 0.177, median τ +11 %), 50021 FAIL (5 zeros, ratio 0.81: m₀ = 91 = 7·13 gives D(N₀) = 8 against neighbours of 4, the leading term dominates, and 41 zeros sit left of the box). The two-term values N₀·log|D(n+1)/D(n)| on the I5 range at 5003 are 13.52, 19.06, 32.58: 1 of the 23 zeros within 0.5, median distance 6.2; the Newton polygon (1.36, 8.14) does not locate them. The linearised ideal-count polynomial Σ c_k z^k, w = −N₀ log z + 2πiN₀ℓ, puts 20 points at Re w 5.1 – 6.1 while the zeros reach 17.9, 1 of them within 1 of a zero (E1): at N₀ = 47 the correction log(1 + k/N₀) ≠ k/N₀ is not small; the dominant zero 14.20 + 145.6i is a limit zero at Re τ = 0.116 pushed right by a factor 2.6.
- TEST (`far_left_zeros`, same receipt; the mechanism was written in `proposal.md` before the run and tested as E2 and E2b; numerical, with a proof sketch that assumes I5 for every p): **the law is per residue class m₀ = 108N₀ − p, in the scaling τ = w/N₀.** On the I5 range D(N₀ + k)/D(N₀) = r_K(m₀ + 108k)/r_K(m₀) does not depend on p, (1 + k/N₀)^{−N₀τ} → e^{−kτ}, and the Brandt terms n ≥ 2N₀ are O(poly·2^{−N₀ Re τ}); so F(N₀τ) → Q_∞^{(m₀)}(e^{−τ}) = Σ_k r_K(m₀ + 108k) e^{−kτ}/r_K(m₀), the m₀ mod 108 component of the weight-1 theta series of ℤ[ω] (the identification is the standard theta / ideal-count dictionary, checked only through r_K), and by Hurwitz the rescaled zeros converge to its zeros. Measured: max |τ − τ_∞| 0.32 → 0.0018 (m₀ = 73) and 0.70 → 0.0013 (m₀ = 67) as N₀ goes 47 → 20000, halving per doubling; all 18 admissible classes (p prime ≡ 2 mod 3 ⇒ m₀ ≡ 1 mod 6) have 8 – 20 limit zeros per period, largest Re τ from 0.084 (m₀ = 91) to 1.27 (m₀ = 25); the zero-free bound x_max/N₀ = 0.6235, 0.6251, 0.3484 against the classes' 0.600, 0.619, 0.346, so no zeros with Re s < −27.3, −114.3, −159.6. In s the zeros recede linearly in p along a class (s ≈ 2 + N₀ log z_j). Not zeros of ζ_{ℚ(ω)} or of a Hecke L-series scaled.
- TEST (`far_left_zeros`, same receipt; P4, the weights, and the answer to Tom's question): **the obstruction does not thin and is not monotone in p; it is not the Ward zeros at 2 and 3.** Dominant single-zero weight on the cosine span (M = 16): 8.31e13 at 5003 (s = −12.20 + 145.6i), 1.1e114 at 20021 (−56.03 + 406.9i), 4.5e113 at 50021 (−59.20 + 4781.6i; mpmath dps 60); the weight code reproduces the `dual_remainder` values (8.31e13, 2.56e9, 4.49e8, 1.10e8) and the record's two 20021 zeros (6.9e13, 3.3e14). Over the zeros located only (heights ≤ 1200·N₀/47; at 50021 zeros out to Re w = 162 could exist higher and were not searched); the 5003 strip Re w ∈ [20, 29.3] to Im 30000 (42 zeros, s down to −25.1 by Im 4317, exploratory) has weights O(1) or smaller. 2 and 3 enter only through the modulus 108 = 2²·3³ and ℚ(√−3); the obstruction to a uniform window positivity is the arithmetic object above (ideal counts of ℤ[ω] along m ≡ −p mod 108) and grows with p.
- TEST (`far_left_zeros`, same receipt; Lean candidates, not nodes; the agent's text, not compiled): (a) I5 as `∀ n, N ≤ n → 108 * n < 2 * p → D_Lean n = -(2 * rK (108 * n - p))` with `rK m = Σ_{d ∣ m} χ₋₃(d)`: a `StripLevel` field would make it an input like `dual_window`, a theorem needs the concrete Brandt module in Lean (absent); the r_K values are `decide` candidates for `Certificates/` (r_K(73) = 2, r_K(67) = 2, r_K(91) = 4). (b) Its consequence that Λ_S has zeros with Re s ≤ 2 − c(m₀)·N₀, so a statement that assumes 0 ≤ β on all zeros fails at every large p (Hurwitz / Rouché, not in Mathlib in this form). Not done: no completeness certificate (the sampling rule is a heuristic, not a certificate); Re w < 5 (the band −3 < Re s < −0.99) and heights above 1200·N₀/47 not searched except the 5003 strip; no window form or inertia recomputed (P4 is single-zero weights); the theta identification only through r_K; the k ≥ 2 extension of I5 (n ≥ 2N₀) still unknown (not needed for Re w ≥ 8); no Lean. Record: `compute/receipts/2026-10-26_far_left_zeros/` (`RUN.md`, `RESULTS.md`, `proposal.md`, `tables.md`, `log.txt`, `data/`; code `compute/sage/far_left_zeros.py`, `compute/sage/far_left_zeros/`; index `compute/INDEX.md`).
- FIX (`far_left_zeros`; line numbers below are this file's at f9326ca, the head of branch `exp/far-left-zeros` before this entry; the register's are `dag/plans/2026-10-26_hints_register.md` at the same commit): **two clauses of §0.4 item 10 and H84 are superseded, with a third (the height spacing); nothing in the `dual_remainder` entry or its RESULTS.md is superseded; one reading note on `TowerProbe.visible_zero_le`.** Searched this file, the register, `dag/plans/2026-10-25_kappa_to_rh_assessment.md`, `dag/plans/2026-10-26_dual_remainder_audit.md` and the `dual_remainder` and `gross_waldspurger` receipts for "far-left", "far left", "far zero", "unexplained", "not explained", "spectral", "uncertified", "unlocated", "Ward zeros", "visible_zero_le", "0 ≤ β", "hidden_zero_le", "TowerProbe" and "march", and read each hit. (1) **Superseded:** l.211 (§0.4 item 10), "the far zeros sit where consecutive terms balance, Re w ≈ N₀·log|D(n+1)/D(n)| with N₀ = ⌊p/108⌋ + 1 and height spacing ≈ 2πN₀, so they scale with N₀, i.e. march left linearly in p", and the register's H84, l.788, "at Re w ≈ N₀·log|D(n+1)/D(n)| with height spacing ≈ 2πN₀; they scale with N₀ = ⌊p/108⌋ + 1, so the obstruction marches left linearly in p and its window weights grow". Correction: (i) "Re w ≈ N₀·log|D(n+1)/D(n)|" is NEG (1 of 23 zeros within 0.5; the two-term values are 13.52, 19.06, 32.58): the zeros are those of the ideal-count series, and for large N₀ the roots of Q_∞^{(m₀)} in τ = w/N₀, not a two-term balance; (ii) "height spacing ≈ 2πN₀" is false at 5003 (mean spacing 52.2 against 2πN₀ = 295): 2πN₀ is the period in height of the limit object, which has 8 – 20 zeros per period; (iii) "march left linearly in p" holds only per residue class m₀ = 108N₀ − p, in τ = w/N₀ (s ≈ 2 + N₀ log z_j(m₀)), not uniformly in p: on the fixed band the median Re w is 7.35, 7.66, 8.62, and at 50021 the class m₀ = 91 puts the zeros near the line (largest Re τ 0.084); the dominant weight is not monotone in p (8.3e13, 1.1e114, 4.5e113). The clauses in the same l.211, "so the obstruction should be computable from the ideal counts of ℤ[ω] alone, with no Brandt data" and "and their window weights e^{|β−½|L/2} grow with p: the obstruction worsens, it does not thin", stand (P2; 1e14 → 1e114), with "not monotone in p" added. The inherited text is left verbatim (the register is by date and is not rewritten). (2) **Nothing superseded in the `dual_remainder` §8 entry (l.3322 – 3324) or its RESULTS.md:** no clause calls the far-left zeros unexplained or spectral, and none ties them to the uncertified band or the strip; the entry's "The cause is the far-left zeros of Λ_S (Re s down to −18.2)" is now explained (they are the zeros of the ideal-count series, mirrored by s ↦ 2 − w). The clauses that mention the uncertified band, RESULTS.md l.112, "That pair comes from structure left of Re w = 5 (the uncertified band or the strip)", this file's l.3338, "third negative square of Q_level (−56.4) comes from unlocated zeros left of Re w = 5", and the audit's l.165, are about the −56.4 / +139 pair and zeros left of Re w = 5, which this run did not search: left standing, not tested. (3) **Reading note, nothing superseded (a Lean statement is not superseded; its hypothesis is noted):** `TowerProbe.visible_zero_le` assumes `0 ≤ β` (this file l.2539, "which these zeros violate"; l.1736 – 1737, "Fix or scope the `0 ≤ β` hypothesis"; l.3277; the Lean source is not in this repository and was not read here). By the limit law the zeros of Λ_S reach Re s ≈ 2 − c(m₀)·N₀ at every large p (exploratory −25.1 at 5003; zero-free bound −27.3, −114.3, −159.6 at the three levels), so the hypothesis is not met by the level at any large p, not only at 5003; the Gaussian weight that makes the 5003 zeros harmless at the standard spans does not help for window-supported tests (8.3e13 at 5003, 1.1e114 at 20021). `hidden_zero_le` (l.2230, 2768) was not examined. `dag/plans/2026-10-26_hints_register.md` H84 (to TOUCHED), H78 and H82 (a line each) and H85 (new), and §0.4 items 7 and 10 and §0.5, carry the pointers.

### 2026-10-27 (this repository; compute/receipts/2026-10-27_link5/)
- TEST (`link5`, receipt `compute/receipts/2026-10-27_link5/`, branch `exp/link5`; §0.4 items 7, 10, 11 and the new item 12, hints H84 – H86 and H87 new; Tom: "are you sure it fails or not done properly ... we I bleive showed that weights cancel in total, and rleated that to the kriene and stuff"; registered verdict: link 5 false on spans of κ(Q_level) ≥ 2; the derivation (F1, F2) and the refinements were written in `proposal.md` before any computation (proposal 10:11, first computation 10:12 EDT); a Python / numpy / mpmath run (Sage for the Brandt module and the arb forms) by an agent in a scratch folder, about 50 min at load 3 – 5; the cheap part (`compute/sage/link5.py`, a 6-item rule) rerun at packaging and the agent's scripts rerun from its kept intermediates): **the Krein cancellation Tom remembered is real: the conductor, the Γ-shift and the second comb copy cancel, and they are not where the defect is.** R_level = Q_level − Q_η = Γcorr + log(p/108N₀)·A0 + comb_η^{1s} − comb_D^rem: the conductor term that survives has log(p/108N₀) = −0.01449 / −0.00334 / −0.00182 at 5003 / 20021 / 50021 (norm 0.0145 on the 5003 spans), Γcorr is positive definite with norm 0.37 – 1.1, the second comb copy has norm ≤ 1.07 (zero below support log 7). Both forms were put on the same spans (cosine M = 16 and thesis M = 6, support |w| < a for a = (log 46)/2, /4, /8, the first being `dual_remainder`'s), in the Lean's normalisation, with the dual in; Q_level by a contour shift (X = 5 and X = 6) and independently by the binned arb log of 1 + R (agreeing to 1e−7 … 4e−6 in the dual remainder, on every negative eigenvalue to at worst 5 on −4.45e4); the rows were extended by the theta series of the three CM cells (gate: the cache reproduced exactly on n ≤ 7560) and every pencil Gram is an exact integer combination of the rows (checked Brandt-direct to 1e−17).
- NEG (`link5`, same receipt; link 5, the passage from the pencil Gram to the level's own Weil form, step (4) of §0.4 item 12): **Q_level is not a pencil Gram, and by Sylvester the Lean hypothesis is exactly κ ≤ 1.** At 5003 Q_η is positive definite on all six spans and Q_level has κ = 3 (cosine L/2: −1.53e13, −7.23e5, −56.4), 2 (thesis L/2: −1.52e12, −4.45e4), 3 (cosine L/4: −1.96e5, −24.6, −0.886), 1 (thesis L/4: −7.68e3), 2 (cosine L/8: −55.1, −2.30), 0 (thesis L/8); a pencil Gram has κ ≤ 1 (0 photon-free), and `pen ℓ` has inertia (417, 0, 1) at ℓ = 2, 3 (numerics and an exact Sturm count; the photon the one negative direction, z = 0), so `RH.PencilGaps.poleFreeForm_noNegPlane_of_pencilGram`'s hypothesis (∃ vec with matForm Q = gramForm (pen ℓ) vec; there is no `poleFreeForm` definition, Q is any Hermitian matrix) holds iff κ(Q) ≤ 1 and, for photon-free vectors, iff Q ⪰ 0, with every vec missing Q by at least −λ₂(Q) (−λ₁), attained (explicit vectors built and checked). It is therefore false on 4 of 6 spans for every ℓ and every vec (minimal defect 7.23e5, 4.45e4, 24.6, 2.30), true on thesis L/4 only by spending the photon slot on one far-left zero (−12.20 + 145.6i), photon-free false on 5 of 6. The whole difference R_level is the dual remainder (‖R_level‖ = 1.53e13 / 5.43e12 / 1.96e5 / 7.69e3 / 148 / 1.85; the 34 located far-left zeros plus the strip correction account for it to 2.4e3 / 3.0e2 / 13 / 6.9 / 1.75 / 1.56; the third negative square of the cosine spans is unlocated structure). The pencil's "dual at frequency log n" (Gram test E) is identically zero on these windows (the autocorrelation has support < 2a ≤ log N), so the pencil looked fine; in the Weil form the dual enters at log(n/N₀), inside every window. The Krein picture fits the target L(η) (Q_η positive definite on every span tested) and not the finite level, whose L-function breaks RH far left and in the strip.
- NEG (`link5`, same receipt; the refinements asked for, registered before the run, predictions held): (i) the Fricke-twisted pencil T(n)(1 ± W)P (rows S ± D) has κ ≤ 1 as a theorem, leaves the defect against Q_level unchanged (1.53e13, 7.7e3) and changes the distance to Q_η by about 2×: W enters only at product indices mn/d² ≥ N₀ and supplies neither log N₀·A0 nor the dual remainder. (ii) The conductor-normalised pencil (the W-orbit from N₀ at log(n/N₀), gram_dual's candidate as a true pen-Gram) has κ = 0 (η) / 1 (P₀) and ‖Q_level − Gram‖ = 1.5e13 / 2.1e5 / 1.2e4 at cosine L/2, L/4, L/8 against the lower bounds 7.2e5 / 24.6 / 2.3, negative definite difference at L/4 and L/8. The sampling map has rank 6 / 2 / 1 and the autocorrelation map (Gram test E literal) rank 16 / 6 / 2 on the cosine spans; the distance to Q_η after the best scale is 0.85 – 0.96 on the cosine spans (0.60 – 0.96 over all spans). **(iv) The limit-compatible form Q_η + (Z_strip,level − Z_η) (same height cut, 40): the registered prediction (at least one negative square at 5003) FAILED**: it is positive definite on all six spans at all three levels; it is not a pencil statement and its positivity amounts to GRH for L(η) on the span (truncation at height 40).
- TEST (`link5`, same receipt; P2, fixed support, growing p; Q_level by the binned route in mpmath dps 110; κ at 5003 / 20021 / 50021): cosine a = L/8 2 / 3 / 1 (most negative −55 / −1.1e14 / −1.4e3), thesis L/8 0 / 2 / 0, cosine L/4 3 / 4 / 2 (−2e5 / −1.7e35 / −3.7e11), thesis L/4 1 / 2 / 1, cosine L/2 3 / ≥ 3 / ≥ 1 (−1.5e13 / −3.0e80 / −1.3e51), thesis L/2 2 / 3 / ≥ 1: **at fixed support the level's form does not converge to Q_η as p grows** (the distance goes 1e2 → 1e14 → 1e3 at L/8), so closedness of "κ ≤ 1" under limits has nothing to act on; the sealed convergence of the levels to L(η) is of the functions on compacta, not of their Weil forms. The located far zeros alone give the same scale (single-zero weights 1e2.1 / 1e13.9 / 1e2.8 at cosine L/8, 1e5.0 / 1e35.0 / 1e11.7 at L/4). The swings follow the class m₀ = 108N₀ − p (post hoc, not tested on another level); the strip-zero part of the defect never broke positivity on these spans (18 span-level pairs, post hoc). The agent's first 50021 weights above height 1500 were float64 artefacts (1e71 → 1e53.6 at a = L/2, 1e18 → 1e11.7 at L/4, mpmath) and were replaced; the `far_left_zeros` 50021 dominant weight (4.5e113, a different, longer span) was not rechecked and is an open check.
- TEST (`link5`, same receipt; the plain answers). "Are you sure it fails or not done properly?" It fails, and it is now done properly: both forms on the same spans with the dual in, two independent evaluations, three supports, three levels; the cancellation Tom remembered is exact and is not the defect. "Can't you refine and test and make this fit?" Not from the pencil side: every pencil Gram has κ ≤ 1, so every refinement is bounded below by −λ₂(Q_level), and the two derived refinements sit far above that bound; the hypothesis fits only on spans too small to see two off-line pairs (thesis L/8; thesis L/4 by spending the photon slot), not uniformly in p. Changing the Weil side to the limit-compatible form moves the open input to "the level's window forms converge to Q_η on fixed spans", which P2 shows false as things stand. Not done: Q_level by contour shift at 20021 and 50021 (the far-zero lists are complete only on boxes), ℓ = 3 for refinement (ii) at a = L/2 (the lower bound does not depend on ℓ), odd (sine) spans and the Fricke-odd sector (not registered), H86 (out of scope), Lean.
- TEST (`link5`, same receipt; Lean candidates, not nodes; the agent's text, not compiled): (a) the equivalence: for m + 1 < H and no cusp form with |a_ℓ| = 2√ℓ, (∃ vec, ∀ a b, matForm Q a b = gramForm (B.pen ℓ) vec a b) ↔ (#negative eigenvalues of Q ≤ 1 ∧ #positive ≤ H − 1) — it makes explicit that `poleFreeForm_noNegPlane_of_pencilGram`'s hypothesis is its conclusion; (b) a finite-level Weil obstruction: if Λ_S has two off-line zero pairs, then for every a > 0 there is a span with support |w| < a on which the level's Weil form has at least two negative squares (with I5 and the far-left zeros: link 5 is ruled out for the η level at every large p, without numerics). Record: `compute/receipts/2026-10-27_link5/` (`RUN.md`, `RESULTS.md`, `proposal.md`, `tables.md`, `log.txt`, `data/`; code `compute/sage/link5.py`, `compute/sage/link5/`; index `compute/INDEX.md`).
- FIX (`link5`; line numbers below are this file's at 7ea1b65, the head of branch `exp/link5` before this entry; the register's are `dag/plans/2026-10-26_hints_register.md` at the same commit): **one clause is superseded in part, with a reading note on a sealed Lean statement; nothing else.** Searched this file, the register, `dag/plans/2026-10-25_kappa_to_rh_assessment.md`, `dag/plans/2026-10-26_dual_remainder_audit.md` and the `dual_remainder` and `far_left_zeros` receipts for "term by term", "cancels `log p`", "Gram test E", "Not computed", "poleFreeForm", "pencilGram" and "Q_level", and read each hit. (1) **Superseded in part:** l.2576 – 2578 (§7.12.10, the `level_explicit` result), "**Verdict:** `weight_aspect` items (2)/(4) are superseded as statements about the level; the level's own formula cancels `log p` through the dual window and equals L(η)'s explicit formula term by term, with the dual remainder `1 + R(2−s)` the object that carries the second comb copy and the Γ-shift." *Kept (TEST here):* the conductor cancellation, "cancels `log p` through the dual window", with the Γ-shift and the second comb copy carried by the dual remainder (log(p/108N₀) = −0.0145 / −0.0033 / −0.0018; Γcorr and comb_η^{1s} O(1); receipt T2). *Superseded:* "equals L(η)'s explicit formula term by term" read as an equality of forms, as a statement about the window forms Q_level and Q_η: the dual remainder carries, besides those three terms, the finite level's off-line zeros, which a window test function weights exponentially, and the forms differ by ‖R_level‖ = 1.5e13 / 5.4e12 / 2.0e5 / 7.7e3 / 148 / 1.85 on the six 5003 spans (Q_level has 3, 2, 3, 1, 2, 0 negative squares where Q_η has none). The 2026-10-26 audit FIX (l.3349 – 3367) had already limited the same sentence of row 6 (l.2871) and of the κ assessment to Gaussian-type test functions; this FIX supplies the size on window-supported spans and does not widen what is superseded. The sibling statements (l.2542 – 2543 "The level's own explicit formula equals L(η)'s term by term" in the heading of the same result, l.2871, l.3298 – 3299) are not separately superseded: read them with this FIX and the audit's. (2) **Nothing else superseded:** l.2573 – 2576, "(x) Not computed: the window matrices `Q_level` (the full remainder is dominated by the far-left zeros and needs a large power-series run) and the Gram test E (the dual component `Σ_{n≥N} A_g(log n)…` is identically zero on windows of support `(log N)/2`, so E is `pontryagin_index` F unchanged)": the first half was answered by `dual_remainder` (5003, support (log N)/2) and is now computed at three supports at 5003 and at fixed support at 20021 and 50021; the second half is correct, and is why the pencil looked fine. (3) **Reading note, nothing superseded (a Lean statement is not superseded; its hypothesis is noted):** `RH.PencilGaps.poleFreeForm_noNegPlane_of_pencilGram` (sealed; `Theorems/Thm_RH_PencilGaps_poleFreeForm_noNegPlane_of_pencilGram.lean`; §7.10 L5, l.1838 – 1843, and L6, l.1849 – 1850) is true as stated, and its hypothesis is, by Sylvester on `pen ℓ`'s inertia (H − 1, 0, 1), equivalent to its conclusion (κ(Q) ≤ 1) for photon-allowed vectors and to Q ⪰ 0 for photon-free ones: it is a reformulation, not a reduction. L5's sentence, l.1840 – 1843, "the bare existential ... is equivalent to positive-semidefiniteness by Cholesky", is the positive definite case of the same fact. `dag/plans/2026-10-26_hints_register.md` H84, H85 and H86 (a line each) and H87 (new), and §0.4 items 7, 10, 11 and 12 and §0.5, carry the pointers.

### 2026-10-27 (this repository; compute/receipts/2026-10-27_positive_chase/)
- TEST (`positive_chase`, receipt `compute/receipts/2026-10-27_positive_chase/`, branch `exp/positive-chase`; §0.4 items 10, 12, 13 and the new item 14, hints H84, H85, H87, H88 and H89 new; Tom: "chas ethe positive results;; I think you're missing the headline here from the data and being too narrow"; the orchestrator's headline, registered before the run: every obstruction is one explicit object, the edge, and with it removed positivity holds everywhere tested; the proposal with both readings and the pre-run estimate (residual ≈ 2a × weight × δ ≈ 1e11 at 5003 L/2) was written before any computation (proposal 11:28, first computation 11:31 EDT); a Python / numpy / mpmath run (Sage for the Brandt module and the arb forms) by an agent in a scratch folder, 11:28 – 12:28 at nice 10, load 7 – 16; the cheap part (`compute/sage/positive_chase.py`, a 7-item rule) rerun at packaging, with the agent's row builder and its sweeps rerun from the kept scripts): **VERDICT PARTIAL: the headline holds only with two qualifications and breaks in its Brandt-free form.** Which parts are TEST and which NEG: NEG (A) removing the explicit ideal-count (I5) dual remainder leaves no positive form except at the shortest support; NEG the brief's "Q_corr positive definite at every level and class" and "the corrected form stays PD" at 5003 for a ≥ 2.49; TEST (B, C) the form Q^(2.5) (every zero of Λ_S with Re s > −½ kept, from the prime side with the full Fricke-dual row, no zero list) is positive definite on all 18 classes at a ≤ (log N)/2 with λ_min (0.82 … 1.20) × Q_η's, and converges to Q_η on fixed spans; TEST (E) the sensitivity control shows these spans are blind to the strip; TEST (F) the 50021 weight 4.5e113 stands. The two qualifications: the removal that works is "every zero left of Re s = −½", not the I5 object; and a ≤ (log N)/2 (at 5003 a ≤ 2.30). The rows were rebuilt from the CM Hom-lattice thetas (gates: the fixed cell of W by the ideal-count law and the theta functional equation, S = 6a_η below N₀, the rebuilt 5003 / 20021 / 50021 rows equal to the cached rows bit for bit); the new FFT contour engine `pcore.py` reproduces the link5 Q_level at 5003 to 6e−12 (L/4) and 6e−5 on entries of size 1e13 (L/2); floats against mpmath ≤ 7.2e−14 at 7 levels.
- NEG (`positive_chase`, same receipt; (A), the Brandt-free decomposition; the brief's prediction REFUTED except at a = (log 46)/8, my registered estimate held): Q_corr = Q_level + comb_I5 is positive definite at a = (log 46)/8 at 5003 / 20021 / 50021 (cosine: Q_level −55.1 → Q_corr 2.24; −1.1e14 → 2.25; −1356 → 2.26; Q_η 1.96) and at no larger support: at (log 46)/4 the cosine span keeps −14.19 ± 4e−5 at 5003 (thesis positive definite, 0.89), −8.8e19 at 20021, −105.5 at 50021; at (log 46)/2 κ = 3 at 5003 cosine (−1.98e10, −3.9e5, −57.75; thesis −2.8e10, −5.6e3), −5.0e65 at 20021, −7.9e42 at 50021; and at the level's own (log N)/2, 12 of the 17 class levels (cosine) keep a negative square. The residual Res = Q_corr − Q_lim40 has norm 0.3 – 1.6 (3 – 16 % of ‖Q_lim40‖ ≈ 10, indefinite) at (log 46)/8 and 1e3 – 1e65 above. Cause: I5 places each far-left zero only to δ ≈ 1e−3 … 4e−5 (item 10), and the Weil form multiplies δ by the zero's window weight (1e13 … 1e80): the pre-run estimate 1e11 at 5003 L/2 against 3e11 measured. The 5003 L/4 residual (−14.19) is not I5 displacement at all: it is one zero I5 cannot see (post hoc, below).
- TEST (`positive_chase`, same receipt; (B) uniformity across classes and (C) beyond height 40): rows built here for 17 class levels (p = 1013 … 1889; class 59 is p = 1571, because 167 has N = 1 and no window) plus the cached 5003, 20021, 50021, all 18 classes of p mod 108. At the class levels' own L/2 (cosine; thesis in brackets) the number of levels with a negative square: Q_level 13 (10), Q_corr 12 (9), Q^(5) 10 (6), Q^(3.5) 2 (1) (1091: −3.30; 1571: −0.139), Q^(3) 1 (0) (1571: −0.150), **Q^(2.5) 0 (0)**; at L/4 only Q_corr at 1163 cosine is indefinite (−20.5). Over the 68 cases (17 levels × 2 supports × 2 spans) λ_min(Q^(2.5))/λ_min(Q_η) ∈ [0.815, 1.200], the half-row change ≤ 5e−7 relative. At the three large levels' own L: Q^(2.5) is positive definite at 5003 (a = 1.91) and 20021 (a = 2.61), and at 50021 (a = 3.07) the thesis span is positive definite (2.099e−7 against Q_η's 2.12e−7) while the cosine span is at the float floor (Q_η itself reads −4e−14) and undecided. On a fixed span Q^(X) converges to Q_η as p grows (λ_min at a = (log 46)/2, X = 3.5: 5.1 / 1.1 / 0.6 % cosine, 5.0 / 1.5 / 0.03 % thesis at 5003 / 20021 / 50021) and Q_corr does not (its residual grows with p). Beyond height 40: for X ≤ 3.5 at a ≤ (log 46)/2, Q^(X) (prime side, every height, no truncation) has the inertia of Q_lim40 (positive definite) with λ_min to ≤ 0.3 % (5003 cosine L/2: 3.1647e−4 against 3.1562e−4), including 20021, whose Q_level reaches −3e80; at 20021 and 50021 Q^(X) is positive definite for every X up to 8 on the fixed spans (all of the 1e14 – 3e80 negativity is in zeros with Re s < −6); at 5003 larger X brings negatives back (X = 4: −55.13 cosine L/2; X = 5: −2155 and −16.0 there, −6.11 cosine L/4). My registered "κ(Q^(5)) = 1 at cosine L/2" was wrong in count (2); "X ≤ 3 positive definite" held at the three large levels and at every class level for X = 2.5, and failed at 1571 for X = 3. The Brandt-free twin Q^(X)_I5 is positive definite at X = 3.5 on every span tested (λ_min 0.27 – 0.41, nearly independent of a and p), far from Q_η, indefinite at X ≥ 4 on L/2 (−190 at 5003), and not the Weil form of anything: no evidence.
- NEG and TEST (`positive_chase`, same receipt; (D) larger spans): Q^(X) (X = 2.5 … 3.5) at 5003 (rows to 410000) is positive definite up to a = 2.30 (cosine) and 3.83 (thesis); the first failure is cosine a = 2.49 (−5.834e−8; −2.4e−4 at 2.87; −0.141 at 3.83), carried by the level's strip zeros ≤ 40 (Q_lim40, computed independently, gives −5.831e−8, −2.355e−4, −0.1406; unchanged from X = 3.5 to 2.5): **the brief's "the corrected form stays PD" is refuted at 5003 (a ≥ 2.49); "the failing support grows with p" is consistent** (2.49 at 5003; no failure to 3.25 at 20021 (rows to 150000) and at 50021 (rows to 600000)). At a = 3.83 the 20021 value depends on the dual row's length (−0.18 / −0.10 / −0.027 with the row to 34275 / 75000 / 150000, trending to positive definite; 50021: −1.0e−3 with 600000 against −7.3e−2 with 300000): undecided. The first-pass values at 20021 and 50021 for a ≥ 2.87 (−0.057, −0.18) came from the cached rows and were row-end tail artefacts, caught by the half-row check and retracted; cutting the row changes the function whose zeros are summed independently of X, so only the half-row check tests the tail. At a ≥ 3 the cosine span is ill-conditioned (Q_η's λ_min ~1e−13): the large-a verdicts rest on the thesis span and on resolved negatives.
- TEST (`positive_chase`, same receipt; (E) controls and (F)): (E1) κ(Q_DH) = 0 on all six spans (λ_min 4e−17 … 0.45), as registered: the DH off-line zeros (85.70, 114.16) are out of reach of spans with 2π·15/2a ≤ 24.6, so the control cannot separate the readings. (E2), registered: displacing every L(η) zero below 40 uniformly by y gives κ ≥ 1 only from y = 0.05 at (log 46)/2, 1.5 at (log 46)/4, and not at all up to 3 at (log 46)/8; extended after the first E2 run (labelled): single-zero thresholds y*_j rise from 0.045 (γ = 2.82) to 0.6 – 0.9 (γ = 7 – 20) and 1.0 – 2.0 (γ = 25 – 40), the nearest level strip zero is displaced by |β − ½| ≤ 0.06 below height 15 and ≤ 0.216 / 0.571 / 0.103 above (5003 / 20021 / 50021), y*_j/|β − ½| ≥ 2.45 everywhere, and putting the level's own displaced zero on Q_η one at a time gives κ = 0 in all 240 cases: **on a ≤ (log 46)/2 the positivity of Q_lim40 or Q^(X) is "spans too short" with respect to the strip** (my registered y* ≤ 0.2 on the L/2 spans and > 0.5 at L/8 held). (F) the 50021 dominant weight of `far_left_zeros` (w = 61.19632 + 4781.568i, N = 463, cosine span): log10 = 113.654503 at mpmath dps 60 and 120 and trapezoid 2^16 and 2^17, equal to the receipt's 113.6545027: **it stands; the open check of H85 is closed.**
- TEST (`positive_chase`, same receipt; post hoc, not registered): (a) a third family of obstructing zeros of Λ_S, shallow and low (Re w = 3.0 – 4.25, below I5's range Re w ≥ 8), located by an abscissa scan of Q^(X) and the argument principle on the full P_D (residuals ≤ 4e−14): s = −1.72211 + 39.0746i at 5003 (single-zero form −62 cosine L/2), −2.24621 + 22.8222i at 5003 (−13.2 cosine L/4), −1.38138 + 10.7059i at 1091 (−8.5 own L/2), −0.99237 + 15.2061i at 1571 (−5.4); three of the four heights are within 0.04 – 0.11 of an L(η) ordinate (10.706 / 10.663, 22.822 / 22.927, 39.075 / 39.148; 15.206 is not), noticed and not tested (chance level about 0.2 per zero); they are the "−56.4 unlocated structure" of `dual_remainder` and `link5`. (b) Removing zeros can create negativity: at 1889 thesis L/2 Q_level is positive definite (0.048) while Q^(5) has −0.30; "the far-left zeros are the negativity" is false as a statement about a set of zeros, what holds is that removing everything left of Re s = −½ leaves a positive form. (c) I5 can over-correct: at 1571 cosine L/2 Q_corr is positive definite (0.39) while Q_level, Q^(5) and Q^(3.5) are all −0.139.
- TEST (`positive_chase`, same receipt; the strongest positive statement the data support, and the plain answer): for p ≡ 2 mod 3 one of the 20 levels 1013, 1019, 1049, 1061, 1091, 1097, 1103, 1109, 1151, 1163, 1181, 1187, 1193, 1283, 1361, 1571, 1889, 5003, 20021, 50021 (all 18 classes mod 108), N = ⌊p/108⌋, and V the cosine-16 or thesis-6 span of support a ≤ (log N)/2 (at 5003 also every a ≤ 2.30, at 20021 and 50021 every a ≤ 3.25: thesis; cosine to the precision floor), the form Q^(2.5) = Σ_{ρ: Λ_S(ρ) = 0, Re ρ > −½} ĝ(γ_ρ)² (computed as arch_p − comb_S − log N₁·A₀ − I_{2.5}[−(log P_D)′ − log N₁]) is positive definite on V with λ_min(Q^(2.5)|V) = (0.82 … 1.20) × λ_min(Q_η|V); exception: 50021, own L/2, cosine, undecided at the float floor; it fails at X = 3 (1571), 3.5 (1091), 4 (5003) (the shallow band zeros) and at a ≥ 2.49 at 5003 (the strip). It says nothing about the strip (a level zero would have to sit 2.5 – 40× further off the line to be seen) and is GRH(L(η))-strength numerics. Answer to Tom's "you're missing the headline … too narrow": the broader headline is the truncated form Q^(X) (item 14), not the single explicit object: every obstruction is a zero of Λ_S left of Re s = −½ and removing them as a set leaves a form that is positive on every level and class tested and converges to Q_η on fixed spans, whereas the one explicit object (the ideal-count dual remainder) does not suffice; the headline as stated is tautological in the sense that every off-line zero is a zero of Φ + E, "caused by" the edge. Not done: no completeness certificate for the band zeros (the positive statement does not need one: Q^(X) is zero-list free); class-level (A) is binned only (2^14 / 2^15; no contour-shift cross-check; error 1e3 on −9.2e7 at 1163); the cosine span at large a; a = 3.83 at 20021 and 50021 (rows to 1e6 – 1e7 needed); the band zeros as a Φ + E₊ balance (the `w_in_strip` test); a random photon-free-row control; Lean.
- TEST (`positive_chase`, same receipt; Lean candidates, not nodes; the agent's text, not compiled): (a) `level_explicit_truncated`: for a test function g of support < 2a and X > 2, the level's Weil sum over the zeros with Re s > 2 − X equals arch_p − comb_S − log N₁·A₀ − (1/2π)∫_{Re w = X} H_g(2 − w)·(−P_D′/P_D − log N₁)(w) dw (inputs: the residue theorem on rectangles, growth of Λ_S in vertical strips, absolute convergence of P_D for Re w > 3/2 + ε; RH-free; the existing `level_explicit` (vi) is its X → ∞ case); (b) `truncated_forms_converge`: on a fixed span V, ‖Q^(X)_p|V − Q_η|V‖ → 0 as p → ∞ through p ≡ 2 mod 3, for fixed X ∈ (2, 3) (inputs: the sealed convergence Λ_S → Φ on compacta, the sharpened edge bound of H79, |E(s)| ≤ 2|C(p)|·|K_{s−1}(4π√p/108)| + tail, a uniform bound on the height tail; the band zeros near Re s = −1 at 1571 show X close to 3 needs care); (c) Weyl stability: if Q_η|V ⪰ λ·A₀ with λ > 0 and ‖Q^(X)_p|V − Q_η|V‖ < λ then κ(Q^(X)_p|V) = 0. None gives RH: positivity of Q_η on every span is GRH for L(η) = ζ_{ℚ(∛2)}/ζ, and the strip zeros at 5003 (a ≥ 2.49) mean no fixed X survives once a grows with log N. Record: `compute/receipts/2026-10-27_positive_chase/` (`RUN.md`, `RESULTS.md`, `proposal.md`, `tables.md`, `log.txt`, `data/`; code `compute/sage/positive_chase.py`, `compute/sage/positive_chase/`; index `compute/INDEX.md`).
- FIX (`positive_chase`; line numbers below are this file's at 44f8603, the head of branch `exp/positive-chase` before this entry; the register's are `dag/plans/2026-10-26_hints_register.md` at the same commit): **one claim is superseded (a conversational one, in no committed file), one open check is closed, and one clause family gets a reading note; nothing else.** Searched this file, the register and the `link5`, `far_left_zeros` and `dual_remainder` receipts for "does not converge to", "open check", "not rechecked", "4.5e113", "the edge" and "only large-field", and read each hit. (1) **Superseded:** the orchestrator's headline of 2026-10-27 before the run (conversational; recorded in `proposal.md` of this receipt, l.4 – 5, and in no committed file): "every obstruction found 2026-10-26/27 is one explicit object, the edge theta of the η row; with it removed, positivity holds everywhere tested." *Kept (TEST here):* the removal of every zero of Λ_S left of Re s = −½ (Q^(2.5), the prime side with the full dual row) leaves a positive definite form on the 20 levels (all 18 classes) at supports a ≤ (log N)/2, with λ_min (0.82 … 1.20) × Q_η's. *Superseded:* "one explicit object … removed": the explicit Brandt-free object (the ideal-count dual remainder, I5) does not suffice (Q_corr is indefinite above (log 46)/8 and at 12 of 17 class levels, because I5 locates the zeros only to δ ≈ 1e−3 … 4e−5 against weights 1e13 … 1e80); a third family of shallow zeros at Re s ≈ −1 … −2.3 is not in I5's range; "positivity holds everywhere tested" is false for larger supports at 5003 (the strip zeros break it from a = 2.49) and says nothing about the strip (the sensitivity control). The nearest committed clauses are read with this FIX, not separately superseded: §0.4 item 13, l.242 "the chase of 2026-10-27 tests whether the edge is the only large-field contribution" (answer: the large-field part is the set of zeros left of Re s = −½, which has three families; the explicit I5 object is only the deep one) and H88, register l.806 "with the edge as the large-field part" (same reading). (2) **Closed (an open check, nothing superseded):** register l.905 (H85) "The 50021 dominant weight of this entry (4.5e113, support (log 463)/2) was not rechecked after `link5` found float64 artefacts in its own 50021 weights above height 1500 on the shorter fixed span (open check)", register l.801 (H87) "the 50021 weights of `far_left_zeros` (a longer span) not rechecked after the float-floor artefact found here for the fixed spans", and l.3456 (§8 `link5`) "the `far_left_zeros` 50021 dominant weight (4.5e113, a different, longer span) was not rechecked and is an open check": the weight **stands**, log10 = 113.654503 at dps 60 and 120 and grids 2^16 and 2^17, equal to the receipt's 113.6545027 (the `link5` receipt files, append-only, keep their wording). (3) **Reading note, nothing superseded:** l.239 (§0.4 item 12) "at fixed support the level's form does not converge to Q_η as p grows, so step (5) has nothing to act on (the sealed convergence is of the functions on compacta, not of their Weil forms on window spans)", l.3456 (§8 `link5`, P2) "at fixed support the level's form does not converge to Q_η as p grows", l.3457 "moves the open input to \"the level's window forms converge to Q_η on fixed spans\", which P2 shows false as things stand", register l.801 (H87) "At fixed support the level's form does not converge to Q_η as p grows" and l.905 (H85) "the level's window form does not converge to Q_η on fixed spans": each is a statement about Q_level, the level's own Weil form (every zero of Λ_S), and stands; the truncated form Q^(X) (the zeros with Re s > 2 − X) does converge to Q_η on fixed spans (5 % → 1.3 % → 0.3 % from 5003 to 20021 to 50021 in λ_min at (log 46)/2), so step (5) of item 12 has something to act on for Q^(X) (not for Q_level), though Q^(X) is positive by observation and not by construction (item 14, H88, H89). §0.4 items 10, 12, 13, §0.5 and the register's H84, H85, H87, H88 carry the pointers.

### 2026-10-29 (this repository; compute/receipts/2026-10-29_flow_entropy/)
- NEG (`flow_entropy`, receipt `compute/receipts/2026-10-29_flow_entropy/`, branch `exp/flow-entropy`; Tom: "the zeros get squeezed at the limit and vanish/show up — it's Ricci flow on the spectral graph", plus "cone rigidity theory"; proposal registered 09:29 EDT before computing): along the abscissa X the truncated form Q^(X) is a **step function** (it is the sum over the zeros of Λ_S with Re s > 2 − X), so there is no flow to have a maximum principle or an entropy. At 5003 (45 X in [2.5, 8]), 20021 (23 X), 50021 (4 X), supports (log 46)/2, /4, cos16 / thesis6: dQ/dX is never resolved between jumps (central differences at h = 0.02 and 0.05 agree to noise; at a jump they scale as 1/h, a point mass); the resolved jumps are mostly of signature (1,1) (2(aaᵀ − bbᵀ) of an off-line zero), the rest small rank-1 of both signs. (A) the bottom eigenvector is pushed out of the cone at small λ_min in the flow direction X ↓ (5003 cos L/2 −46.7 at 4.375 → 4.25; 50021 −7.9e−5 at 5 → 3.5); under X ↑ the cone is left at 5003 (X = 3.75, the band zero −1.722 + 39.07i). (B) log det, weighted Σ log λ, −log λ_min and the Bregman divergence D(Q^(X)‖Q_η) are each non-monotone wherever they are defined on the whole grid; none has a square derivative. (C) every functional is constant on intervals where ‖Q_η^{−1/2}Q^(X)Q_η^{−1/2} − I‖ = 0.2 / 0.055 / 0.056 (cos L/2 at 5003 / 20021 / 50021): "constant ⇒ cone point" is false; deficit/distance² ∈ [0.39, 1.74] is only the Stein loss's own quadratic bound. D(Q^(2.5)‖Q_η) falls with p (0.0665 → 0.0039 → 0.0016, cos L/2): the known convergence in p, not in X. Controls: a fake in-strip off-line pair (½ ± 0.5, γ = 10) leaves every derivative / jump diagnostic unchanged (they cannot see it; it is also invisible to λ_min on these spans); a sign-shuffled dual row gives the same qualitative flow picture (only its static distance to Q_η, ≈ 1e3, differs). 5003 used the cached 7560-row dual row (extended rows absent); 50021 grid shrunk.
- NEG and TEST (`brandt_sos`, receipt `compute/receipts/2026-10-29_brandt_sos/`, branch `exp/brandt-sos`; Tom: "go for it" on transferring the YMClosure sum-of-squares identity xᵀG(rI − B)x = ½Σ d_iB_ij(x_i − x_j)² (`ForMathlib/.../BrandtShiftedPosDef.lean`) to Weil positivity; proposal registered 10:52 EDT before computing; **VERDICT MIXED**): at p = 101, 167, 389, 1009 (5003 skipped, Brandt matrices > 3 min), the Weil operator on the Brandt module is 𝒲(g) = A(g)·I − 2P(g), P(g) = Σ log ℓ g(k log ℓ) ℓ^{−k}[B(ℓ^k) − ℓB(ℓ^{k−2})] (normalisation checked: Σ_γ ĝ(γ) over PARI zeros of 11a1 / 37a1 equals A − 2P_f to ≤ 3.4e−6 relative; Brandt charpolys = Eisenstein × S₂(Γ₀(p)) for ℓ ≤ 47). TEST (ii): P(g) is d-reversible with constant row sum r = Σ log ℓ g(k log ℓ)(1 + ℓ^{−k}) and, for every positive-type g = h * h̃ with h ≥ 0 unimodal, has nonnegative off-diagonals (proof registered: P = Σ_ℓ log ℓ Σ_m c_m A_m, A_m = primitive ideal counts ≥ 0, c_m ≥ ℓ^{1−m} g(m log ℓ)/(ℓ + 1) when g ≥ 0 is non-increasing; 0 negative entries found; negatives from X = 2.78 for an h with a sign change), so xᵀG𝒲x = (A − 2r)‖x‖²_G + Σ_{i<j} 2d_iP_ij(x_i − x_j)² holds exactly (≤ 4e−14). NEG (iii, iv): that identity makes the certificate equivalent to positivity — the needed cusp gap (2r − A)/2 is 99.5 – 100 % of the true gap at X = e^{2a} = 100, Cheeger gives 10 – 24 % of it, the trivial (YMClosure) gap certifies only X ≤ X_free = 6.4 – 18.6 (growing with log p; beyond the empty-prime-sum range X < 2), Cheeger extends this by ≤ one scan step, and the certificate range never exceeds the Deligne-bound range (X_D = 6.8 – 20.9, X_D/X_free = 1.04 – 1.12), while actual positivity holds to X = 100 at every level (min W_f > 0, by cancellation across primes). Controls: random d-reversible reweightings (same support and row sums) satisfy the identity and go indefinite from X = 9.5 – 57 (arithmetic 𝒲 positive to 100): the gap is arithmetic, not structural; g_bad (ĝ changes sign) is indefinite from X = 3.7 – 5.8 and never certified (0 soundness violations). The YMClosure lemma worked because its shift β > q + 1 sits above the row sum; the Weil shift A sits below 2r once the prime sum has weight.
- NEG and TEST (`phi_spiral`, receipt `compute/receipts/2026-10-29_phi_spiral/`, branch `exp/phi-spiral`; Tom: "so the golden levels are showing you something" — "try it"; H90's registered test; proposal 11:26 EDT and a prior-record addendum 11:28 EDT, both before computing; **VERDICT MIXED**; the thesis's results (138, 144, 154, 193, 332, 334, 364) reproduced and labelled as such). TEST (Part 1, POS, new as stated): on the ℤ^H-saturated lattice L of the golden pair (V = ker(B₂² + B₂ − I), dim 2) at 23, 67, 107, 167, 191, 199, every T_ℓ, ℓ ≤ 47, is a·I + b·T₂ with a, b ∈ ℤ (89 matrices; a_ℓ = (a − b) + bφ for a₂ = 1/φ), the multiplier order is ℤ[T₂] ≅ ℤ[φ] (index 1), and T₂ = −[[1,1],[1,0]] in an explicit lattice basis at all six. TEST (signs, the thesis's, reproduced to 6 digits): B(p) = −I on L, w_p = +1, ε = −1, analytic rank 1 (L′(f,1) = 0.634/0.843, 0.820/1.117, 0.782/1.228) at 107, 167, 191; B(p) = +I, w_p = −1, ε = +1, rank 0 (L(f,1) = 0.450/0.552, 0.595/1.131, 1.080/1.895) at 23, 67, 199; at 107, 167, 191 the whole w_p = +1 part of S₂(Γ₀(p)) is the golden pair (dim 2). NEG (Part 2): no registered residue feature separates the ε = −1 golden levels from the ε = +1 ones: p mod 5 {2, 2, 1} vs {3, 2, 4}, mod 8 {3, 7, 7} vs {7, 3, 7}, mod 12 {11, 11, 11} vs {11, 7, 7}, (5/p) and ±1 mod 5 the same pattern in both groups; mod 120 separates only because the six residues are distinct. On the thesis's 28 golden primes ≤ 3600 (154's signs) no class mod 4, 5, 8, 12 or by (5/p) is sign-pure; mod 20 only 11 (191, 251, 1811, 1831, all ε = −1; probability 0.089 for a fixed class of 4). NEG (Part 3, new): over the 86 newform orbits of prime level 11 … 199, the 15 quadratic orbit fields are ℚ(√5) × 11, ℚ(√2) × 2, ℚ(√13), ℚ(√3); only ℚ(√3) (level 113) has a fundamental unit of norm +1; N(u) = −1 vs ε = −1: [[7, 7], [0, 1]], Fisher p = 1.00 (no power: one "cylinder" field); K = ℚ(√5) vs ε = −1: [[7, 4], [0, 4]], p = 0.077 (all 7 quadratic ε = −1 orbits are ℚ(√5), a₂ = −φ or −φ²). The strict golden levels ≤ 199 are exactly 23, 67, 107, 167, 191, 199; orbit fields containing ℚ(√5) occur at 12 levels (adding 31, 73, 103, 137, 173, 193). H90 TOUCHED; H92 line added.
- NEG (`photon_limit`, receipt `compute/receipts/2026-10-29_photon_limit/`, branch `exp/photon-limit`; Tom: "so go try it" on Route 1, positivity transport, for the photon target η₀, L(η₀) = ζ_{ℚ(√−3)}; proposal registered 13:22 EDT before computing; **VERDICT NEG**): the Weil form Q_K of ζ_K (Γ_ℂ, conductor 3, poles +2vvᵀ, v = ĝ(i/2)) matches the zero sums of ζ and L(χ₋₃) (PARI, T = 1000) to 4e−14 … 7e−12 relative and is PD on v⊥ on the six fixed spans (cos/thesis, a = (log 46)/8, /4, /2; cos L/2 at the float floor). The photon row G[0][0] of the cached Brandt rows **is its own Fricke dual** (D_r0 = G[0][0], N₁ = 1), so the level conductor is never cancelled: at 8 levels (1013 … 50021; 5 class-level photon rows built here) Q0^(X) = Q_η₀ + log(p/108)·A0 + C with C independent of p, so rel. distance to Q_K **grows** with p (cos L/2 1.40 → 1.60 → 1.73 at 5003 / 20021 / 50021; cos L/8 1.64 → 2.23). Q0 is PD on v⊥ at every level, but only because of the growing log p·A0 term. The row's own limit Q_η₀ (window series ζ_K·(1 + 2·4^{−s})(1 − 3^{−s} + 3·9^{−s}), conductor 108) differs from Q_K by the PSD sum over the local factors' on-line zeros (identity to 7e−14). Ramanujan-only bound (|α_q| ≤ 1): certifies Q_K only at L/8, where the true prime sum is empty; it fails at L/4 (−4.5) and L/2 (−23) against true margins 0.02 and ~0. Fallback "truncation → limit": the truncations of ζ_K's prime side are indefinite at L/2 for every cut X ≤ 27 and become Q_K exactly from X = 37, so the steps are not positive. The η-row control in the same code reproduces positive_chase (λ_min 3.165e−4; X = 5 negatives −2155, −6.111).
- NEG and TEST (`fricke_parity_v2`, receipt `compute/receipts/2026-10-29_fricke_parity_v2/`, branch `exp/fricke-parity-v2`; Tom: "the fricke parity gram might not be done properly with the shift or complex time or the same proof harness"; proposal registered 15:02 EDT before any run; **VERDICT: POS by the registered rule, and empty; NEG on every informative variant**): the odd (sine) window form, as Q_η (40-digit, 2026-10-26) and as the shifted Q^(X) of the positive_chase harness on the sine span (X = 2.5, 3.5, 5), fitted by Gram matrices of η-row level vectors at 1013, 5003, 20021, in the Eichler and Pen₂ metrics, for the η row and (1013, 5003) its W = −1 sector. **Free coefficients (TEST, tautology):** real time e^{itH₂}P, complex time e^{i(t+i/2)H₂}P, imaginary time e^{−βH₂}P and the unrestricted Hecke monoid of {2, 3, 5, 7} all reach d ≈ 1.5e−15 at all three levels (family ranks 15 … 256, fits PSD (15, 0, 0); pencil PSD since P_η is photon-free), and **the random control (Ramanujan-band spectrum, random P) reproduces every d to the last digit**: the 2026-10-26 refutation was the rank cap M alone, and a free-coefficient realisation of rank ≥ 15 exists for any PD target, so it carries no Brandt information (imaginary time: analytic d at the floor, explicit float64 construction fails, residual up to 6e4). The window-limited several-primes orbit (7-smooth n < N, Lean's ℓ^j < N clause) is rank 8 at 1013, d = 0.540; it fits at 46 and 185 (ranks 28, 63), the control identically. The single-prime window orbit reproduces the 2026-10-26 floors 0.781 / 0.623 / 0.381. **Fixed maps (NEG):** 2π g(sH₂)P, its heat / complex-time weight g(sH₂)e^{−βsH₂}P and Σ_{n<N} g(s log n)n^{−½}T(n)P, with best scalar and best s, β: d ≥ 0.392 at every level, target, row and metric (Q_η: 0.47–0.81), and the random spectrum does as well or better (≥ 0.311). **Shift:** Q^(2.5), Q^(3.5) are PD on the odd span at all three levels (λ_min 2.80 / 2.08 / 1.76, not close to Q_η's 2.56 / 0.085 / 7e−7); Q^(5) has one negative square at 1013 (−14.8) and 5003 (−1513), which blocks every realisation (d = 0.37, 0.54). `FrickeParityGram` as written stays false by rank; the KreinLanger realisations exist exactly when the target is PSD, so they add nothing beyond positivity itself.
- NEG (2026-10-30, Lean, `dag/plans/2026-10-29_closing_shot.md` §16): the Euler-product doors are vacuous. `not_eulerProduct_converges` (standard axioms): the partial Euler products of ζ cannot converge locally uniformly on Re s > 1/2 (Σ 1/p diverges forces the product to 0 on (1/2, 1]; the limit at 2 is 1/ζ(2)); `not_deepRHAt`: Σ p^{−s₀} cannot converge on the line. The sealed `zeta_ne_zero_of_eulerProduct_converges` and both golden Euler doors are true but vacuous; the 2026-10-29 claim that their hypothesis is RH-strength was wrong (the pole's main term ≈ li(x^{1−s}) persists under RH). Deep RH must be stated for pole-free L-functions or with the main term removed.

### 2026-10-30 (this repository; compute/receipts/2026-10-30_deep_bridge/)
- NEG (`deep_bridge`, receipt `compute/receipts/2026-10-30_deep_bridge/`, branch `exp/deep-bridge`; Tom: "the only way to solve is deep RH and finding that connection between fields of math", "go deep and do both"; proposal registered 18:09 EDT before any computation; **VERDICT NEG**): Deep-RH-type convergence on the finite side does not transfer. (B1) The cusp Hecke Euler product of the Brandt graph at ℓ = 2, 3 converges on its critical circle at 1013, 5003, 20021, 50021 with error ≈ C_p/M (fitted exponent −0.87 … −1.05), C_p = (0.66 – 1.20)·H, and the M for error 0.01 grows ∝ H (8.7e3 → 4.4e4 → 1.3e5 → > 1.8e5); Kesten–McKay random spectra do exactly the same, so it is finiteness plus |α| = √ℓ, not arithmetic, and not uniform in the level; one eigenvalue at |α| = ℓ^{½+0.05} diverges (1e22 at M = 1778); ε > 0 is geometric. (B2) The η-row and photon-row Euler-product proxies (log-coefficients of the cached rows) equal L(η) / the window series ζ_K(1 + 2·4^{−s})(1 − 3^{−s} + 3·9^{−s}) only for n < N₀ (to 4e−15) and deviate from n = N₀ on (X_tol/N₀ = 1.00 at 5003, 20021, 50021); post hoc, the sup error on x ≤ 10N₀ is 1.53 / 1.86 / 1.56 (not decreasing in p; random beyond-window rows 1.6 – 2.9); beyond the window the coefficients grow (exponent 0.6 – 0.7 η row, ≈ 1 photon row). (A) ζ's plain partial Euler product diverges at ε = 0, 0.01, 0.05 (max_t |log|P_x/ζ|| = 48.4 / 40.3 / 19.3 at x = 10^8, the pole term li(x^{1−s})); pole-normalised, the error decays slowly (median over 8 heights 0.146 → 0.068 from 10^3 to 10^8, ~(log x)^{−1.1}; ζ_K the same; L(η) 0.87 → 0.44, ~(log x)^{−0.7}); Cramér primes and Steinhaus phases do not settle (0.29 – 0.40 per decade against ζ's 0.05 – 0.08). Normalisation against 649 ζ zeros: 5e−5 … 5e−4 at σ = ¾.
- NEG (same receipt; a corollary registered in its proposal §0): **the hypotheses of the sealed Euler-product doors are unconditionally false**, so `RH.Shot.zeta_ne_zero_of_eulerProduct_converges`, `RH.Shot.goldenRH_of_eulerProduct_converges` (and `zeta_ne_zero_of_goldenEulerProduct`) are vacuous. For real σ ∈ (½, 1), Σ_p p^{−σ} = ∞, so ∏_{p<N}(1 − p^{−σ}) → 0 (for ℚ(√5) the split primes suffice); a locally uniform limit g on the connected half-plane Re s > ½ then vanishes on (½, 1), hence g ≡ 0, contradicting g(2) = 1/ζ(2). Off the axis |∏| oscillates like exp(±Re li(x^{1−s})), unbounded (e^{48} measured at 10^8). Under RH the convergent object on Re s > ½ is Σ μ(n)n^{−s}, not the Euler product; an RH-strength door would carry the pole normalisation exp(−li(x^{1−s})). No Lean was written.
- MIXED (`band_sweep`, receipt `compute/receipts/2026-10-30_band_sweep/`, branch `exp/band-sweep`; Tom: "okay do it and get back"; proposal registered before any computation, commit 16b40c3; **VERDICT MIXED**): the thesis's band base (Weil positivity for every window at `1 < y ≤ 2.99`) has no cheap `hM` certificate. In the even-Legendre basis the pencil is **indefinite for every cutoff `T ≤ 30`** (`λ_min = −9.9e−3, −5.2e−3, −2.4e−3, −4.6e−4, −1.2e−8` at `T = 18, 20, 22, 25, 30`); it is feasible only at `T = 35` (`J ≥ 32`, `λ_min = 6.3e−9`, entry tolerance `1.9e−10`) and `T = 45` (`J ≥ 39`, `λ_min = 2.5e−8`, tolerance `5.0e−10`; calibration against the thesis receipt's `2.437e−8` POS). `λ_min` is fixed by `J ≈ 10` and stable under quadrature doubling, so the margin is the Weil form's own (≈ 10⁻⁸) near the top of the band: a certificate of the base at `x₀ = 2.99` needs ≈ 10 certified digits per entry whatever `T`, `J`. `hδ`, `hS` are proved (plan `dag/plans/2026-10-30_band_base.md`); `hM` is the binding condition. Not tested: the margin as a function of `x₀`.
- NEG (partial; `h88_modular`, receipt `compute/receipts/2026-10-30_h88_modular/`, branch `exp/h88-modular`; Tom: "take shots", the H88′ paste and its review amendments; registered before the data): the naive Tomita structure on the level-(167) icosian Brandt module (state from the Eichler weights) is not the window form's modular half. Bit 11 (`icosian_167`, POS: h = 466, mass exact, golden pair base change present, Ramanujan, JL-consistent) gives Eichler weights 464 × 1, one 2, one 3, so the modular frequencies are log 2, log 3, log(3/2), outside ⟨4, 5, 9⟩ (2, 3 inert and 5 ramified in ℚ(√5)): P4 and P2 NEG by the registered pre-check A2, no fit. Open: T3 (K in the algebra of the B(𝔭), W, diag(e_i)); the Bost–Connes system over ℚ(√5) as the log N𝔞 modular flow.
- MIXED (`balaban_pocket`, receipt `compute/receipts/2026-10-30_balaban_pocket/`, branch `exp/balaban-pocket`; Tom: "Bałaban-type blocking"; registered before any computation): the naive small-field / large-field split of ζ's window form fails. Bulk margin ≥ 1e−2 at every level x = 2.99 … 54.6 but falling (0.061 → 0.019 over the last four); the near-null pocket is not low-dimensional (n(1e−4) = 7 → 38 of J = 56 → 100, a third of the window space); dilation blocking x → x² does not carry the pocket into the next one (principal angles ≈ π/2: dilation rescales frequency, the zeros do not). A Bałaban-type control must handle a pocket ∝ J under an arithmetic (not dilation) blocking.
- NEG (`cand_sos`, receipt `compute/receipts/2026-10-30_cand_sos/`, branch `exp/cand-sos`; Tom's brief: a sum-of-squares decomposition of Weil's window form from arithmetic atoms; registered before any computation, commit 789ad48; **VERDICT: NEG**): ζ's window form is not in the cone of {pole square, Lévy atoms `1 − cos uτ` (u grid + the Gram), prime atoms `1 ∓ cos(τ log n)`, mixed translate atoms}: NNLS relative residual `0.42` at `x = 20.09` (J = 85; `0.62` at J = 20), `0.25` at 7.39, `0.058` at 2.99, `0.55` at 54.6; the pole coefficient fitted is 0 (arithmetic value 1). The archimedean + pole piece alone is already outside (`0.04–0.19`, `k(0) = −5.37`: `G − A(u) ≤ G` cannot supply a negative multiple of the Gram). DH at `a = 2` fails (`0.38`) but so does ζ, and a random conjugate with ζ's spectrum fails at `0.5–0.7`: the cone residual is not an RH detector. Does not say `W_x` is not a sum of squares (it is PSD to the float floor); says it is not one of translate-difference atoms. Open: non-translate atoms (Hecke/Fourier–Mellin).
- NEG (`cand_theta`, receipt `compute/receipts/2026-10-30_cand_theta/`, branch `exp/cand-theta`; Tom: a "definite double" `V_x` with `W_x(g) = ‖V_x g‖²` built from lattice/arithmetic data only; proposal registered before any computation, commit a99780f; **VERDICT NEG**): neither the E8 theta (`240ζ(s)ζ(s−3)`, samples `u_n g(½ log n)` with the weights `2σ₃(n)Λ(n)/(√n(1+n³))` that restore ζ's prime magnitudes, and the shell-count weights `240σ₃(n)n⁻²`) nor Brandt vectors `Σ n^{−1/2} g(½ log n) T_n e` at q = 167, 1009 (photon-orthogonal `e` of mass 6, Eichler metric) is a double of Weil's window form at x = 2.99, 7.39, 20.09 (J = 14, harness of `edge_scan`; its own ground state hits γ₁, γ₂, γ₃ to ≤ 1e−4). Best-scalar relative Frobenius residual 0.89 – 0.99 for every candidate and 0.86 – 0.97 over seven choices of `e` (POS line 1e−2, NEG line 0.3); the trace-matched random PD control gives 0.78 – 0.96, so at x = 2.99 every candidate is farther from `W_x` than any control seed, at 7.39 all but one (T1-A, 0.896) are, and at 20.09 they sit inside its range. G has nullity 7 – 13 at the two lower levels (rank ≤ #n ≤ x), so its ground state is an arbitrary null vector (one 0.0997 hit on γ₁ at 7.39 is a null-space accident); at 20.09 the two full-rank Grams have lowest zeros at 5.06, 9.08, 22.8 with none within 1 of γ₁. Obstruction: a Gram of samples or Hecke translates is a rank-limited sum of positive squares with no archimedean kernel, while `W_x` has a full-rank `log τ` base and a signed, bilinear prime half `−2ΣΛ(n)n^{−1/2}(g*g)(log n)`; matching ζ's prime magnitudes cannot supply the sign or the rank. Not run: indefinite-metric (Krein) doubles.
- MIXED (`cand_connes`, receipt `compute/receipts/2026-10-30_cand_connes/`, branch `exp/cand-connes`; Tom: test Connes's semilocal construction as a definite double; proposal registered 22:43 EDT before any computation, amendment before the level runs; **VERDICT MIXED**): the Sonin compression `‖S_Λ U(g)^*‖²_HS` on the semilocal space (S = {∞} ∪ {p < x}, Tate factors, no zeros) is a positive, zero-free double but **not** `W_x`. Exactly, `G_cand = (1/π)∫ĝ_iĝ_j σ` with `σ ≥ 0`, while `W_x = (1/π)∫ĝ_iĝ_j Θ_S' + 2M₀M₀ᵀ` and `Θ_S'(0) = −8.7, −16.7, −24.3`. Semiclassically `σ ≈ (Θ_S' − 2 log Λ)₊`: the compression clips the negative part of the phase derivative and does not produce the pole term. Residual at x = 2.99 (resolved): 3.8e−2 at Λ = 1, 0.19–0.38 at other Λ. At x = 7.39 and 20.09 the exact prolate sum fails its positivity checks, so those numbers are indicative only (≈ 0.08 and 0.19 at Λ = 1; semiclassical 0.12, 0.19). The candidate's ground state is near-null like `W`'s but misses γ₁ by 0.15 and has a spurious zero at 10.3. `W = Sonin double + [2M₀M₀ᵀ − (1/π)∫ĝĝ(σ − Θ_S')]`, where the bracket (the semilocal Connes–Consani correction) carries RH. Connes–Consani's c > 13 was not reproduced in the smooth-window span.

### 2026-10-31 (this repository; compute/receipts/2026-10-31_kerr_235/)
- NEG (`kerr_235`, receipt `compute/receipts/2026-10-31_kerr_235/`, branch `exp/kerr-235`; Tom: "2,3,5 is one kerr everthing else transfer orbots pro grade retro"; registered before any computation): the photon-free form of the cell {∞, 2, 3, 5} (all powers of 2, 3, 5, no other prime) is positive only where it is all of ζ's comb (x = 2.99, 4.48); from x = 7.39 it is −8.8e−3, falling to −1.34 at 54.6. Adding the primes one at a time (each a `2cos(τ log p)` pair) does not transfer: every proper initial segment {primes ≤ P} is negative at every level, positivity appears only at the complete set (float floor), and the steps are not monotone (adding 13 at x = 33.1: −0.728 → −0.828; adding 17 at 54.6: −0.888 → −1.148). Positivity at a level is all-or-nothing in the primes below it (the window-side twin of edge_scan). **Scope (corrected the same day, Tom: "one kerr holds all the primes together"):** this tests the prime-by-prime (incoherent, one-scalar-per-prime) reading only, which the thesis already excludes; it does not test Tom's Kerr packing wave (`GOLDEN_KERR_PACKING_INTERFERENCE_2026-09-12.md`, `GOLDEN_HORIZON_MIRROR_BOOST_2026-09-12.md`: all teeth `n < P` summed before squaring, prograde/retrograde shares `P/(P+n)`, `n/(P+n)`), and the all-or-nothing result is consistent with that coherent picture. Lean side: `intake/raw/plans_2026-10-31/transfer/Transfer.lean` (`transfer_attempt`, the open goal is the windows that widen).
- NEG (`golden_cx`, receipt `compute/receipts/2026-10-31_golden_cx/`, branch `exp/golden-cx`; Tom's plan: "compute c_x as the lowest generalized eigenvalue … if c_x → 0, a pure-dilation ladder can't carry positivity"; registered before any computation): c_x = min W_{x^φ}(h(·/φ))/W_x(h) on photon-free windows bump·cos(jπw/a) is 5.5e−8 → 8.6e−11 at x = e as N = 6 → 20 while W_x itself stays resolved (λ_min 0.096 → 0.029); at x = e² W_x is at the float floor and c_x is undefined. With the Lean `hcomp_iff` (the golden step's comparison is monotonicity) and `kernel_ineq_not_eventually` (monotonicity fails in kernel form at every high-frequency tail): the golden ladder cannot carry positivity by dilation alone, monotone or with a constant; the stretch maps windows on which W_x is positive onto the near-null (zero-resolving) directions of the wider level.
- NEG (`ricci_levels`, receipt `compute/receipts/2026-10-31_ricci_levels/`, branch `exp/ricci-levels`; Tom: "I think it does", "it would be in the thesis", "run it"; proposal registered 21:47 EDT before any computation; the thesis's normalised Ollivier–Ricci flow and surgery (new-physics `ch04_substrate/236h`, `236i`, same choices) at the golden levels and at every prime 11 ≤ p ≤ 311 with dim ≥ 5, 51 levels; 167 reproduces the thesis exactly: dead edges (0,1), (2,11), (7,8), (9,12), components 12 + 1 + 1 + 1, shed {0, 11, 12}). P1 NEG: the golden pair ker(B² + B − I) is entirely on the post-surgery core at 107, 167, 191 (and 251), but not at 199 (0.816 of its mass, below the median other cusp vector 0.941) or 23 (0.541, n = 3); no surgery at 67. Observed after the run, not registered: the three levels with the golden pair on the core are exactly the ε = −1 golden levels (rank 1), the other three are ε = +1. P2 MIXED: CM vertices (j = 0, 1728) shed 40 / 42 against 14.5 % of all vertices, but every CM vertex is a pendant and non-CM pendants are shed 19 / 19, so the shed is the pendant effect (the thesis's receipt 237 says the same); no CM non-pendant vertex occurs to separate the two. A 12-vertex core occurs at 151, 157 and 167. P3 (control): the Schur fixed point is 3 to 1e−14 everywhere, as the determinant identity forces for any partition.
- MIXED (`ricci_sign`, receipt `compute/receipts/2026-10-31_ricci_sign/`, branch `exp/ricci-sign`; Tom: "167 is where I think light moves like alpha", "the ones that don't well... there is your mass gap trapped", "run"; H93 and the proposal registered before any computation; the `ricci_levels` flow at the thesis's 21 remaining strict golden primes ≤ 3600, signs from its receipt 154; the 7 source levels reproduce `ricci_levels` exactly). ε = −1: golden pair on the post-surgery core at 10 / 10 test levels with surgery; ε = +1: trapped at 3 (1061, 1319, 2039), on the core at 5 (2617, 2861, 3089, 3463, 3583); 3 levels without surgery; Fisher one-sided p = 0.069, 5 mismatches. Exact addendum: the trapped mass always sits on shed CM vertices (j = 0, 1728, pendants), and the golden pair is exactly 0 there at 13 / 13 ε = −1 levels, forced (B(p) is the Frobenius permutation, the CM classes are F_p-rational, B(p)v = −v vanishes at fixed classes); at ε = +1 it is nonzero at 6 / 10 and the trap follows that. By Gross's 1987 formula the value at the CM class of discriminant D is ∝ L(f, 1)·L(f ⊗ χ_D, 1), so at ε = +1 the trapped mass reads a central twisted L-value (D = −3, −4); not evaluated in this run.
- POS (`ricci_flip`, receipt `compute/receipts/2026-10-31_ricci_flip/`, branch `exp/ricci-flip`; Tom: "the involution is the mechnism of energy trasnfer", "yes and connected to 111 crystal and e8 theory"; H94 and the proposal registered before any computation): the `ricci_sign` flow run in j-coordinates (`SupersingularModule(p)` T₂, isomorphic to B₂(p) as an edge-labelled digraph at all 28 levels, same surgery as `ricci_sign` at all 28), with the Frobenius flip j ↦ j^p. Every shed vertex is a fixed point of the flip: 46 / 46 over the 24 levels with surgery, against 460 / 2946 = 15.6 % of all vertices fixed. Shed by type: 16 at j = 0 (ℂ/ℤ[ω], the hexagonal (111) lattice), 13 at j = 1728 (ℂ/ℤ[i], the square (100) lattice), 17 other F_p-rational j; 44 of 46 are pendants. Trapped golden mass by type: 0.599 on j = 0, 0.231 on j = 1728, 0.0075 on other fixed j; zero on the fixed locus at every ε = −1 level (forced). Control C0: dead and shed sets are flip-invariant at every level (the flow commutes with the flip, a theorem). Not established: why the flow's cut vertices are all flip-fixed (the pendants of B₂(p) at these levels are all F_p-rational; no proof here).
- TEST (`remainder_split`, receipt `compute/receipts/2026-10-31_remainder_split/`, branch `exp/flip-followups`; Tom: "the remaind of 137 is the resonance of the quasicrystal resonancing involuting and the wave", "go but try it in lean if you can"; a decomposition, registered before computing): charpoly B₂(167) = (x − 3)(x² + x − 1)P₁₂(x); the involution B(167) is −1 exactly on the golden pair and +1 on the other 13. At β = CODATA α⁻¹ = 137.035999177 the thesis's remainder Tr[B(βI − B)⁻¹] = 0.0318659847 (the thesis's 0.031865984680638504 to 2e−11) splits as W = +1: +0.0390051 (of which the Eisenstein 3/(β − 3) = 0.0223820) and W = −1 (golden): −0.0071391 = (2 − β)/(β² + β − 1), i.e. 122.4 % and −22.4 %; δ = α⁻¹ − 137 − remainder = 0.0041332. Lean (intake `plans_2026-10-31/ricci/RemainderSplit.lean`, pure trio): `golden_resolvent_share`, `golden_pair_roots`, `golden_resolvent_share_neg`.
- POS (`flip_pendants`, receipt `compute/receipts/2026-10-31_flip_pendants/`, branch `exp/flip-followups`; registered before computing): the lemma behind `ricci_flip`. Over all 499 primes 11 ≤ p ≤ 3600 the supersingular 2-isogeny graph has 758 pendants, every one a class-number-one CM point (j = 0 [D −3] 252, j = 1728 [D −4] 252, j = −3375 [D −7] 249, a few with coincident roots), hence F_p-rational and fixed by the flip; no non-fixed pendant occurs (the D = −15 golden-field exception never arises). The two non-pendant shed vertices of `ricci_flip` (j 101 at 251, j 72 at 499) are j = 287496 (D −16), also class number one. So every vertex the flow cut in `ricci_flip` is a class-number-one CM curve. Proof sketch (loops ⇒ degree-2 endomorphism, double edges ⇒ degree-4, Deuring lifting, class number) in the proposal; its integer part in Lean (intake `ricci/PendantDisc.lean`, pure trio: `loop_disc`, `deg4_disc`, `disc_conductors`); Deuring lifting is not in Mathlib.
- FIX (2026-10-31, worked through, no run; `ricci/BornHeight.lean` docstring corrected): the first draft of the Born–height construction put Gross–Zagier heights in the odd flip sector at the supersingular CM points. Wrong: there `p` is inert in `K = ℚ(√D)`, so `ε(f ⊗ χ_D) = ε_f` for `D = −3, −4` and an odd form has `L(f,1) = L(f⊗χ_D,1) = 0` (order-2 vanishing), not a height; Gross–Zagier needs `p` split (Heegner points on `X₀(p)`). The Born-weighted explicit formula `c·W_K(h) = Σ_f w_f W_f(h) + c·(arch_K − arch_f)(h) + photon and prime-power terms` is exact; its archimedean deficit (≈ −log(p/|D|), `2 Re[ψ(½+iτ) − ψ(1+iτ)] − log(p/|D|) < 0`) is cancelled by the forms' own conductor-`p` zero density, a consistency identity (using it for positivity needs GRH for every `L(f)`). What survives: values (definite, `p` inert, Gross/Waldspurger, Born squares) against derivatives (indefinite, `p` split, Gross–Zagier/Kudla heights) is Kudla's coherent/incoherent split; `BornHeight.Construction` keeps its shape (`nonempty_construction_iff`), its two parts to be read across the splitting of `p`, not across the flip at one level. No known link from Kudla's program to RH for ζ.

### 2026-11-01 (this repository; compute/receipts/2026-11-01_parity_gap/)
- MIXED (`parity_gap`, receipt `compute/receipts/2026-11-01_parity_gap/`, branch `exp/parity-gap`; Tom: "attack it"; proposal registered 08:30 EST before any high-precision run, commit 0935a954, with an earlier exploratory double run disclosed): ζ's Weil form on windows [−a, a], a = ½ log x, basis (1 − u²)² Pₙ(u), archimedean part exact in w-space (digamma integral on the exact autocorrelation polynomials, no t-tail). In all 186 runs (31 x in [1.05, 10], J = 20/30/40 per sector, dps 100/150) the ground state is even and simple, even₀ < odd₀ < even₁ < odd₁, and the pole-free part A₀ has an even, simple, one-signed ground state (≈ the Riesz vector of M, i.e. cosh(w/2): A₀ even₀ ≈ −2‖M‖², gain/2‖M‖² = 0.92–0.99); the odd pole removes 0.999–0.99998 of A₀'s odd ground energy; odd₀/even₀ grows 1.7 → ≈ 2000. No refutation; but the registered 3-digit convergence criterion holds at no x: precision and quadrature agree to 30 digits, the basis does not (J 30 → 40 moves even₀ by 0.04 % at 1.05, 8 % at 5, ×10⁴ at 10), because the edge factor (1 − u²)² forces a double zero where A₀'s ground state does not vanish. Orderings decided against their own J-change only for x ≤ 5.01. Rerun option (not done): plain Legendre basis, same code.
- MIXED, addendum (`parity_gap` P4/P5, same receipt and branch; registered before computing, commits 6cb9223d, c7e75967; coordinator, relayed: Tom doesn't want stops for the rerun): the plain Legendre basis Pₙ(w/a) rerun of the whole grid converges to the registered 3 digits at x ≤ 2.01 only, decides the orderings for x ≤ 6, and decides nothing for x ≥ 6.99 (neither basis is near its limit there); still no refutation in 186 runs. A₀'s even block has exactly one negative eigenvalue (≈ the photon cosh(w/2), cos ≥ 0.983) for x ≥ 1.5, its odd block none; R₊ = ⟨c, A₀⁻¹c⟩ → −½ and R₋ → +½, with 1 + 2R₊ = −1.4e−1 (1.5) … −2e−38 (10) tracking even₀(A); Weinstein–Aronszajn and the determinant lemma (even positivity ⟺ 1 + 2R₊ ≤ 0) agree with direct computation in every run; secular zeros equal even₀/odd₀ to ≤ 7e−113. So even-sector positivity of the window form is the single inequality ⟨c, A₀⁻¹c⟩ ≤ −½, met by a margin that shrinks like even₀(A).

### 2026-11-01 (this repository; compute/receipts/2026-11-01_widen_budget/)
- NEG (`widen_budget`, receipt `compute/receipts/2026-11-01_widen_budget/`, branch `exp/widen-budget`; Tom: "go", the stitched RH's last hole `RH.Stitch.TransferStep.widen_core`; proposal registered 10:35 EST before any computation, commit f5d4d196): energy budget of one integer widening step n → n+1 of the photon-free form (even windows, plain Legendre J = 40/60/80, dps 100/150, `parity_gap`'s exact w-space archimedean term). Correction stated before the run: on level-(n+1) windows the m = n+1 prime term is identically 0 (`autocorr_endpoint_zero`, max 4e−100 in all rows); the term the widening activates is m = n. Converged as a whole step only at n = 2 (λ(2) = 0.5470, λ(3) = 9.451e−4; λ(4) moves 2.3e−3 J 60 → 80; for n ≥ 8 the bases disagree by orders of magnitude). At n = 2 the budget is λ(3) = W₂(Π₂g₀) + Δ_arch + E_new = 0.3991 − 0.2498 − 0.1484: widening **lowers** the archimedean energy (Δ_arch < 0 at every n), so K1 "new prime cost / archimedean gain ≤ c < 1" is refuted (ρ₂ = −0.594, ρ₃ = −0.475) and does not separate ζ from the comb × 1.01 control (ρ₂ = −0.605, where the control's λ(3) = −5.4e−4 < 0). K2 (`W(g) ≥ W_n(Π_n g)` for the L²-best level-n approximant) and K3 (the same up to level n's gap λ(n)‖Πg‖²), the two candidates that would imply `widen_core`, are refuted wherever their sign is decided (n = 2 … 17, 19, 20, 37): minimum −0.23 … −1.13, O(1), the same in the control (the nonlocal cross term `2B(Πg, g − Πg)`). The activated prime alone costs κ₃ = |E_new|/λ(3) = 15.9 times level 3's gap. R(n+1) = −½ and μ₁(A₀) = λ(n+1)(1 + 3e−4) at the converged level: the resolvent half is free and the step's whole content is μ₁(A₀) ≥ 0, i.e. λ itself. No candidate inequality built from these O(1) budget pieces has slack; no `WidenCandidate.lean` written.

### 2026-11-01 (this repository; Lean, unit 23 wave 2)
- NEG (2026-11-01, Lean, `intake/raw/plans_2026-11-01/connect_leeyang/NoGoXi.lean` @ ccc75e8, sealed as `RH.ConnectLeeYang.stages_not_tendsto_xi` on `node/unit23-wave2`, axioms the trio; Tom: "wire everything into Lean and the DAG"): the Lee–Yang stage door cannot take L = ξ. For every `a : ℕ → ℝ` with the Ramanujan–Hasse bound `a p ^ 2 ≤ 4 p` at every prime, the stages `RH.LeeYangHurwitz.stage a N = ∏_{p<N} (heckePoly (a p) p)⁻¹` do **not** converge locally uniformly to `RH.Thesis.Xi.xi` on Re s > 1/2. Reason: on the real ray σ ≥ 4 every stage is bounded by `exp (∑' 4 / n³)` (each factor `|heckePoly a p σ|⁻¹ ≤ 1 + 4/p³`), while ξ is unbounded along the even integers (`‖ξ(2(n+1))‖ ≥ (n+1)!/π^{n+1} → ∞`). So no choice of Hecke data under the Ramanujan bound turns the stage door into a door to ξ; the door's limit, if any, is a bounded function on that ray. Not affected: the stage door with another target L, and the other Lee–Yang routes of `connect_leeyang/CONNECTIONS.md` (not sealed here).

### 2026-11-01 — session note (Tom: "make a note in the live proof")

**Where the core stands.** Every route tried today lands on one statement, now an exact Lean equivalence in several forms
(intake, pure trio): RH ⟺ photon-free Weil positivity at every support ⟺ the Weil form is Lorentzian / Hodge index with the
photon as ample class (`paths/WeilHodge.lean` `rh_iff_weilHodgeIndex`; `hodge/Hodge.lean` `pfSpan_iff_hodgeHyp`) ⟺ Krein index
one (`paths/KreinGuptaBleuler.lean`) ⟺ "h¹ ≥ 0" for Spec ℤ in the Riemann–Roch dictionary (`riemannroch/`, `h1_nonneg_iff_rh`)
⟺ the photon-free determinant never vanishes along the dilation path (`flips/`, `pdOn_path_iff`) ⟺ Λ = 0 (unit 26 heat flow,
`debruijn/realRooted_zero_iff_rh`). Bost–Connes splits the form as `W = D + R` with `D ≥ 0` the prime-translation Dirichlet
energy and `R ≈ −D` numerically (`bostconnes/BCSpec.lean`): RH is "R never beats D". The object that would make it free is
specified in `paths/SpecZCohomology.lean` (`weilForm = ‖U g‖²` on pole-free windows ⟹ RH).

**Proved today (not RH-strength).** The Turán inequalities for ζ, unconditional (`jensen/LogConcave.lean` `phi_logConcave`,
`jensen/Jensen.lean` `turan`, `jensen_two_hyperbolic`); Pólya's identity H_zero with the moment bridge (unit 26, sealed);
Ramanujan / Ihara / Casimir floor at 41, 83, 167 on FLT's Φ₂ curves (units 23, 23w2, sealed); the throat in every dimension
(unit 25); Riemann–Roch for Spec ℤ from the theta law (`riemannroch/` `arakelov_rr`); Tom's bridge visible-zeros chain
(`bridge_port/`: `offline_pair_negPlane`, `visible_on_line_of_noNegPlane`, `visible_on_line_of_κf`, `pfSpan_of_noNegPlaneG`).

**Negatives (all in Lean unless noted).** Frequency (UV/IR) split cannot reduce widening (`bet/` `bet_S2_fails`); every
Hecke/Brandt span carries the prime side but not the sign (`span/` `free_scale_match_iff`); no scalar-gauge primon gas
(`doors/door3` `no_scalar_gauge`); pointwise kernel domination fails (`doors/door2` `not_kernelNonneg`); the ghost split is
circular (`doors/ghost` `ghost_iff`); AHK flip non-degeneracy is RH-equivalent (`flips/`); the Bost–Connes β = 1 wall sits at
Re s = 3/2, not the strip (`bostconnes/`).

**Next.** (1) Write D + R as one Dirichlet energy on the Connes–Marcolli dual system (prime translations + continuous dilation /
throat) and test it against `SpecZCohomology`. (2) Port the thesis's `LambdaWeld` to prove `DeBruijnTransfer`. (3) Higher-order
Turán (degree 3). (4) Blueprint chapters with the actual certificates and receipts. (5) Restate `riemannHypothesis_of_kappaOne`
over Mathlib's Dirichlet / Dedekind L-functions.

### 2026-11-02 — session note (Tom: "update the live proof with today's work")

**Where the core stands.** Unchanged, and now cornered from three sides in Lean (all intake, `intake/raw/plans_2026-11-02/`,
pure trio). (i) Operator route: Berry–Keating `H = ½(xp+px)` generates the throat flow, its Mellin spectrum is real exactly on
`Re s = ½`, the zeros in the strip are where the regularised Mellin spectrum of the ℤ-periodized ground state vanishes, and any
self-adjoint operator with the zeros as eigenvalues gives RH (`BKOperator`, unbounded `LinearPMap`) — but `H` swaps the Fricke
sectors and the half-line operator has deficiency (1,0), so the only operator left is a positive one (`T*T`): the norm route.
(ii) Hodge route: Weil's curve proof runs from `HodgeHyp` alone (`weil_cs/`), E8 is the finite model (`e8_hodge/E8Hodge`), and
`rh_iff_nonempty_hodgeRealisation` makes "a Hodge realisation of the Weil form" exactly RH, with a rank obstruction (finite rank
`n` caps a Weil-positive photon-free family at `n − 1`; U ⊕ E8(−1) ⇒ ≤ 9). (iii) The form itself:
`W = 2M₀² + E + C_x + (k(0) − 2S_x)‖g‖²` with the tower energy `E ≥ 0` (`digamma_fix/LevyEnergy`). One statement under three
names: the even-sector Weil form is a norm (thesis digest "THE WALL") = `HodgeHyp` for the Weil form = `h¹` a dimension.

**The physical reading, now theorems.** The archimedean kernel is Heisenberg's logarithmic uncertainty: the log-derivative of
Tate's local factor `Γℝ(s)/Γℝ(1−s)` on the critical line is exactly `archKernel t` (`BKHeisenberg` `logDeriv_tate_critical`);
`∫ln|u|ξ² + ∫ln|w|ξ̂² = (1/π)∫archKernel·|𝓜ξ(½+it)|²` for the throat ground state and its dilates (`heis_xi`); the form commutes
with the BK flow (`specQuad_dilate`); floor `k(0) = ψ(¼) − log π = −γ − π/2 − 3log2 − log π` (`DigammaQuarter`). Semiclassically
`archKernel τ − log(τ/2π) → 0` with rate `17/τ` (`BKDensity`, `ArchLogSharp`): the kernel is `log(E/h)` in Planck cells, the
Berry–Keating density. The Turok/Matsubara tower (digest L3344) is in the DAG's terms (`LevyEnergy` `arch_eq_levy`); the Fricke
method of images is proved (`BKBoundary`: odd ⇒ Dirichlet `f(1) = 0`, even ⇒ Neumann `(Af)(1) = 0`). RH = uncertainty plus the
tower never lose to the primes on any window.

**Proved today (not RH-strength; commits on main).** Berry–Keating: `BerryKeating` (a5dbafdd: generator, `bk_skew`,
`mellin_dilate`, `eigen_unitary_iff`, `mellin_xi`, ℤ-periodization = Λ for Re s > 1, `bk_count`), `BKOperator` (24718412),
`BKTheta` (72a9cb8d: `riemannZeta_eq_zero_iff_mellin_periodizedReg` in the strip), `BKPlancherel` (ae5c0c8c: throat spectral side
`1/√cosh x = (1/π)∫‖𝓜ξ(½+it)‖² cos xt`), `BKDensity` (0226a145), `BKBoundary` (989381c4), `BKHeisenberg` (59d54587). Digamma
(Mathlib has `Complex.digamma`; the DAG's sealed series did the rest — the earlier "not in Mathlib" was wrong): the ghost door's
open sorry closed (`ghost_digamma/` 7bd1141c, `negExists_level`, `archKernel_le_quad`), `digamma_fix/` (6b0a461e: Lévy tower,
sharp log with Bet's cut `2π·exp(1+2S)` = Tom's `e^{4√x}`, Gauss ψ(¼), `balance_residue_pos`). Hodge: `weil_cs/CastelnuovoSeveri`
(f01645e2), `e8_hodge/E8Hodge` (c26d2a88: E8 PD, unimodular, even, 240 roots by `decide +kernel`, U ⊕ E8(−1) signature (1,9),
abstract Shioda), `HodgeRealisation` (640650dc). Band base `hM` reduced (`band_hM/` 7231fb1f: `hM_of_minorant`; margin 2%, needs
a certified `archKernel` enclosure to ~1e-11). Blueprint: natural-language chapters (8743f04c) and all 869 live nodes on the
graph (6934a9e5, 11f82139). Maps: `digamma_harmonics/MAP.md` (7b7c9df4), `e8_hodge/MINE.md` (454f2539),
`kerr_chern_percolation/MINE.md` (52a9af12).

**Negatives / limits recorded.** The half-line BK operator has no self-adjoint form under any boundary condition (deficiency
(1,0); von Neumann cited, not formalised); the full line restores self-adjointness with continuous spectrum ℝ (no zeros). E8
realises only finite truncations (`rank_obstruction_lattice`). "E8 Hodge connects the two sides" is not written in the thesis;
nearest is `proof_classical_rh.md` §5 with the missing "Identification I". Chern–Ricci on elliptic curves is analogy only (the
thesis downgrades it itself); "modular percolation" does not occur in the corpus (nearest: the width-ladder "percolation shape",
`proof.md:27143`, slack absent). Hartnoll–Yang's zeros-as-absorption-spectrum on the modular domain is `BKTheta` in its simplest
form. Kerr-MOG ISCO (arXiv 1704.02740) is numerics in a modified gravity; no formal content.

**Running at the time of writing.** Certified `archKernel` enclosure on [0, 45] (for `hM`); `BKModular` (S = Fricke on the
imaginary axis, dilation = geodesic flow, θ(i/y) = √y θ(iy) as Fricke evenness); tools survey incl. OpenAI's unimodular
percolation (`tools_survey/SURVEY.md`).

**Next.** (1) Finish the enclosure, then the 45×45 rational LDLᵀ for `hM` (extends proved positivity to x ≤ 2.99).
(2) A natural `HodgeRealisation`: scaling flow + Fricke flip + Hecke compatibility as fields, tested against the throat and the
Brandt tower. (3) Tate's local FE beyond Gaussians (general even Schwartz `g`), making "arch term = ⟨g,(ln|x|+ln|p|)g⟩" general.
(4) Gate A for today's intake (Tom's call).
- NEG (2026-11-02, Lean + numerics, `intake/raw/plans_2026-11-02/lp_margin/` — `LPMargin.lean`, `VERDICT.md`; Tom: "there has
  to be something that unlocks here", "go for it"): the Lax–Phillips ¼-margin does not unlock. `Q = −Re⟨Bf,f⟩ − ¼‖f‖²` is
  indefinite for every `a > 0`, RH or not — the cusp flux is rank one (`flux_identity`, `margin_pair_neg`); its diagonal is RH
  zero by zero (`margin_single`); it has no diagonal term on the line while the Weil form is exactly diagonal, so `Q ≠ λW`
  (numerics: `Q/W` from −0.61 to +8 on 414 zeros). The strong decay `‖Z(t)‖ ≤ Me^{−t/4}` is false unconditionally (spectral
  projection norms `κ_j ≫ γ^{1/3−ε}`, paper argument + trend numerics), so `rh_iff_LP_decay` is a spectral-radius statement;
  the Lyapunov-repaired margin is von Koch's `ψ(x) − x ≪ x^{1/2+ε}`. Weil's form is the Bohr mean of the explicit-formula trace,
  the LP energy its Abel mean (they differ by a zero pair-correlation operator). Proved: `logDeriv_phi` (φ′/φ = ψ(s−½) − ψ(s) −
  2ΣΛ(n)(n−1)n^{−2s}, Re s > 1), `arch_split` (the scattering phase sees both the even and odd Heisenberg kernels). Not proved:
  the model identification `K = H² ⊖ ΘH²`, the κ_j growth, φ′/φ on the line.

### 2026-11-02 (evening) — the lattice ladder, the cascade bridge, and the (2,3,n) ladder (Tom: "do you want to write that down in the live proof")

**The lattice (dimension) ladder, in Lean** (intake `e8_hodge/`, pure trio). The Gaussian summed over a rank-D lattice has Mellin
spectrum = Gamma factor × the lattice's Epstein zeta; each rung puts ζ's zeros into that absorption spectrum.
* D = 8 (`DLadder`, 1b0a68a9): `thetaE8MF_eq_E4` (Θ_E8 a level-one weight-4 form, = E₄), `rE8_eq` (240σ₃), `ZE8_eq_zeta`
  (Z_E8 = 240·2^{−s}ζ(s)ζ(s−3)), `mellin_P8reg_eq_zero_iff_zeta`; `e8_lines_of_rh` / `rh_strip_of_e8_lines` (eb441684): RH ⟺ the
  E8 spectrum lies on Re(s/8) ∈ {1/8, 7/8} — the critical line in E8 coordinates (Tom: "D 8 and then quasi at 1/8 7/8").
* D = 16 (`CascadeBridge`, ba066e64): Θ_E8² = E₈, 480σ₇, Z = 480·2^{−s}ζ(s)ζ(s−7), absorption iff.
* D = 2 (`DLadderLow`, c1198115): `two_squares_count` (4Σχ₄, from scratch in GaussianInt), Z_{ℤ²} = 4ζ(s)L(χ₄,s); the two lines
  merge on the critical line (`d2_lines_of_grh`, `grh_strip_of_d2_lines`).
* D = 1: BKTheta (ζ itself). D = 4: Jacobi r₄ not in Mathlib or Prove2me; being built via Hurwitz quaternions (`DLadderFour`).
* Normalised, the lines sit at 1/D and 1 − 1/D and merge at D = 2; shrinking D carries RH to RH (each rung is RH/GRH in lattice
  coordinates). Tom's reading: the shift (D−1)/2 matches the Myers–Perry spin structure (D = 4 Kerr 3/2, D = 8: 7/2).

**Tom's cascade theory as one theorem** (`CascadeBridge`, ba066e64). `photon_carries_zeta` / `brandtTower_photon_all`: on the
sealed Brandt tower, Hecke on the photon is σ₁^{(p)}(n), L-series ζ(s)ζ(s−1)(1 − p^{1−s}) — the photon of the finite positive model
carries ζ (Eichler). `rh_of_cascadeBridge : CascadeBridge → RiemannHypothesis` (a directed tower of natural Hodge levels from the
proved level 167, Fricke/Hecke compatible, windows mapped with Weil = −B). Rank caveat proved: level 167 holds ≤ 14 windows
(`level167_window_rank_le_14`), levels must be unbounded (`dimension_unbounded`). Open input: the maps U_N. Tom's thesis cascade
(ExtremalityHalf, SpinCountsByDecide): d = 8,16,24,32 ↔ E8, D16⁺, Leech, BW32, spins 3,7,11,15, and 15 = H(167) = dim B₂(167).

**OpenAI's 7/8** (local `openai-math`, paper 2026-09-30 + 2026-10-05; Prove2me tree marked Proved at our pin). Zero-free
Re s > 7/8 (sharpened 0.87495702) for ζ and all Dirichlet L, via Patterson's cubic theta over ℚ(√−3), a sextic large sieve and
fourth moments; the boundary is set by one exponent inequality (paper eq. 20.4, margin 49/440640). Tom's bridge already connects
it (`OAI/Bridge`): `CubicSieveTransport` (their cubic large sieve on O), `EndpointTheta` / `Boundary0874` (the endpoint with
boundary and lengths as parameters), `GoldenEndpoint` (golden inputs α = φ/2, c_M = φ⁻¹ certify 0.8741 < 7/8, conditional on two
moment estimates), `DescentA/B` (the chain rerun toward ½; one sorry). Local axiom check not completed (a needed `.olean` is
missing from the OpenAI build).

**The (2,3,n) triangle ladder** (Tom: "Bring's triangle 2,3,5", "maybe bolza surface 2,3,8"). n = 5: icosahedron / X(5),
PSL₂(ℤ)/Γ(5) ≅ A₅, double cover SL₂(𝔽₅) ↔ E8 by McKay (E8 = T₂,₃,₅), Rogers–Ramanujan golden values (Tom's α = cos(π/5) = φ/2);
n = 7: Klein quartic, PSL₂(7) of order 168 (Tom's Fano number); n = 8: Bolza surface y² = x⁵ − x, genus 2, order 48, Jacobian
E² with CM by ℤ[√−2]; n = ∞: PSL₂(ℤ), Hartnoll's billiard (BKModular). Bring's curve (genus 4, S₅) is (2,4,5). For every finite n
the curve's RH holds by positivity (Weil, via Rosati on the Jacobian — in Lean on Prove2me, `weil_conjectures_curves`); the n = ∞
rung is where ζ lives and that positivity is missing — the wall, as a limit of the ladder. Not yet in Lean (proposed: point counts
and |a_p| ≤ 2g√p, group orders 60/168/48, triangle relations).

**Prove2me findings worth porting** (read-only search): `ConnesRZ.explicit_formula(_C2)`, `ConnesRZFrontier.weilPositive_iff_mathlib_RH`,
`ConnesGreen.*` Weil-form lower bounds, `Bochner.bochner_theorem`, `ZLattice` lattice Poisson summation, Λ ≥ 0, Eichler–Deuring mass
formula, Brandt entries as lattice counts, `riemannZeta_neg_odd_ne_zero`. Fetch into `intake/raw/prove2me_fetch/` running.

### 2026-11-02 (this repository; compute/receipts/2026-11-02_u167_wick/)
- NEG (`u167_wick`, receipt `compute/receipts/2026-11-02_u167_wick/`, branch `exp/u167-wick`; Tom: "yeah deploy some sonnets please"; Tom's Wick rotation at level 167, proposal registered before computing; registered letter MIXED on two threshold technicalities, substance NEG): cos²∠(e_i, photon) = 6/(83 w_i) (0.0723 / 0.0361 / 0.0241, mean 1/15, not 1/3); heckeW ↔ T_p holds exactly for the photon (τ = i/2) but for the 14 cusp eigenvectors the best simultaneous τ over p = 2..13 has ρ = 0.17–0.33, indistinguishable from fake Sato–Tate vectors (none below the 5th percentile) and far from the zeros; with `orth` the Wick form −B_L = +‖P_cusp Ug‖² on photon-free windows (aligned-light Krein double = cand_theta's positive double to 2e−15), r = 0.89–0.99 at x = 2.99, 7.39, 20.09, J = 6–14 (random PD/indefinite controls 0.78–0.96); the Hecke-translate Gram W(T_n g₀, T_m g₀) vs Σ c_f² a_f(n)a_f(m) at x = e^7 (325 moments) misses with residual 0.958 even with 14 free weights, worse than 99 % of fake-eigenvalue sets. Not tested: multi-frequency U, other seeds, other levels.

### 2026-11-02 (night) to 2026-11-03 — session note (Tom: "you want to write this down in live poof")

**Where the core stands.** Unchanged: one open leaf; every door's hypothesis is RH-strength. Read from the regenerated
`dag/graphs/dag.dot` (main @ 2026-11-03): 1135 statements, 1128 sealed, 6 open (the leaf, `goldenRH`,
`riemannHypothesis_of_renormalized`, `riemannHypothesis_of_symmetricLevels`, Connes–Consani's `sonin_trace_identity`,
`eps_form_bound`); the root's component has 75 nodes (units 1–16: hub, Window/Shot/Throat/Transfer/Fib/Lee–Yang doors,
PhotonRenorm, WilsonPencil, GraphRH). The vendored units 17–31 are drawn as separate components because `scripts/dag-dot.py`
does not follow `Vendor/` (their doors conclude Mathlib's `RiemannHypothesis` directly: `Stitch.riemannHypothesis_of_widen_core`,
`rh_of_cascadeBridge`, `rh_iff_nonempty_hodgeRealisation`, `weilPositive_iff_mathlib_RH`, `rh_of_realRooted_near_zero`); the
script also labels every non-root component "unit 2" (stale label; follow-up).

**The doors have one shape.** Every door asks for one structure making the Weil form manifestly nonnegative, in three
families: representations (`definite_double` ‖Vg‖², `square_plus_nonneg`, `krein_double` ‖Ag‖² − ‖K Ag‖² with ‖K‖ ≤ 1,
`photon_double` one negative square with ‖u‖ ≤ 1, `golden_fold` ‖K‖ ≤ φ⁻¹, the Hodge doors W = −B(Ug, Ug)); inductions
(`base_and_transfer` / the widening core, `golden_induction` x ↦ x^φ); spectral (`HSP`, `transport`, `tower`). In each the
open content is a contraction (a ratio ≤ 1) that must hold uniformly while it saturates.

**New tonight (intake and receipts, all committed; numerics stdlib or Sage, Lean pure trio where stated).**
* *The fold, redone* (`intake/raw/plans_2026-11-02/fold_test_v2/`; v1 `fold_test/` superseded: it compared the forms off the
  Weil cone with the photon in). On the Weil cone with the photon removed, the folded lattice form is the multiplier
  Λ_D(D/4 + it) (Parseval to 10 digits). E8: Λ₈(2 + it) real and zero-free, sign of Λ₈(2) = 10ζ(−1) = −5/6, so the folded E8
  form is Lorentzian on the whole Weil cone (one positive photon direction, negative definite photon-free) — the analytic
  version of the sealed `E8Hodge.lattice_hodge_index`. E8⊕E8 Euclidean (ζ(−3) > 0), Leech Lorentzian (ζ(−5) < 0, numerical
  t < 16), ℤ^D indefinite at every D (D = 1, 2 exactly at the zeros). RH ⟺ Λ₈ zero-free for ½ < Re w ≤ 2 (the "slide").
* *NEG, the 3/2 shift as U* (same folder, §7): W (zeros) vs −P₈(Uh) (E8 theta only) on photon-free windows, generalized
  eigenvalues 1e−7 … 1.2e7; W is point masses at the zeros (Λ′/Λ), the E8 side the smooth weight |Λ₈(2 + it)| (Λ). The same
  Λ vs Λ′/Λ split as v1's §4 (Tom: "didn't we already do this?" — yes, reconfirmed on the right cone).
* *Sphere packing ported* (`sphere_packing_mathinc/`, 2a2ac184): Math Inc's Dim8 closure, 252 modules, `Dim8.MainTheorem`,
  Cohn–Elkies, eig_a/eig_b, sign conditions, all pure trio, no sorry.
* *NEG, the magic window in the Lean's shape* (`magic_window/`): Viazovska's mechanism (value = sin² · Laplace of a fixed-sign
  kernel on the imaginary axis, `A_neg`/`B_pos` from Δ(it) > 0). A positive kernel diagonal on the axis with Laplace data as U
  is a convolution form only for K ∝ t^{−1/2}, which gives exactly the throat 1/√cosh (4 digits); Viazovska's A is
  non-convolution by 7 orders. The prime part needs a two-variable (Hecke, t′ = nt) kernel.
* *Sphere packing is one ratio* (Lean `Defs.lean`: A = X − Y, B = X + Y): the sign conditions are |X/Y| < 1 for the two
  magic kernels X = −t²φ₀(i/t), Y = (36/π²)ψ_I(it); X/Y runs 0 → −1, the margin 1 + X/Y ~ e^{−2πt} (carried by the first
  q-coefficient, `FG_inequality_1`). This is `krein_double`'s shape. Weil's twin: `parity_gap`'s 1 + 2R₊ ≤ 0 (the
  `photon_double` shape), saturating 1.2e−3 (x = 2) → 5.3e−23 (x = 6), ~e^{−11x}, log-concave in x and in log x (so no
  positive-exponential / Bernstein certificate in those variables). Tom: the right variable is complex time.
* *NEG, `u167_wick`* (receipt, §8 above).
* *The (2,3,n) ladder in the trace formula* (`triangle_trace/`; prediction registered before running): the order-n elliptic
  kernel K_n(r) − (1/π) log n → −(1/π)[Re ψ(½ + ir) + log 2π] = −(1/π) Re Γ_ℂ′/Γ_ℂ(½ + ir), exact to 5e−11 … 9e−8. Purely
  archimedean (no ζ′/ζ); the ladder lands on the critical line with Γ_ℂ = Γ_ℝ(s)Γ_ℝ(s+1), i.e. by duplication the even
  (`archKernel`) plus odd Heisenberg kernels of `LPMargin.arch_split`. Position space (standard Fourier pair): the order-n term
  is (1/n)Σ_k cosh(x/2)/(cosh x − cos 2πk/n), the thermal correlator at the complex times x + 2πik/n on the β = 2π
  (Unruh/KMS, Counting.lean Section A) circle. Lean `EllipticLimit.lean` in progress (`ellipticKernel_limit`, plus the
  finite-n `ellipticKernel_fourier`, `ellipticKernel_imageSum`).
* *The archimedean ladder.* At rung D the kernel is Re ψ(D/4 + it) − log π; floor k_D(0) = −5.37, −3.11, −1.72, −0.72,
  +0.11, +0.56 at D = 1, 2, 4, 8, 16, 24, crossing 0 at D ≈ 14.51. D = 1 is Weil's, D = 2 the triangle limit, D = 4 the
  PSL₂(ℤ) cusp's ψ(1 + ir). Exactly k_{D+4} = k_D + (D/4)/((D/4)² + t²): Weil's negative low end is the first few Γ(s/2)
  poles (trivial zeros), each an explicit positive-definite piece. Not positivity: W₁ = W_up − Σ(those pieces), primes
  unchanged.
* *The Eichler–Shimura tower* (`es_tower/`, 37fa95b3, pure trio): HodgeHyp at any level by Perron–Frobenius alone (the
  167 `BH_hodge` uses only the Laplacian M ⪰ 0); Ramanujan / Ihara-RH at every level conditional on `EichlerCorrespondence`
  (Tom: Brandt eigen-data = weight-2 level-p eigenforms); `LevelData.toCascadeLevel`. Blockers: Brandt data for general q,
  the correspondence itself. By Eichler, ζ lives only on the photon (Eisenstein) at every level; the cusp part carries the
  newforms' L(f) (`u167_wick` step 3).

**Read tonight, for the record.** `LIVE_PROOF.md` §0–0.5 and the recent §8 in full; the hints register's M1–M6, §B, §C; the
11-01 `SpecZCohomology`, `BCSpec` (W = D_x + [2M₀² + arch − 2S_x‖g‖²]), `KreinGuptaBleuler`, `Counting`; the blueprint's
natural-language chapters c00, c12, c20, c21, c30. Method corrections owed: briefs from the hints register; read in full,
never by grep (§0.3); M5 (no Mellin–Parseval re-runs).

**Next.** (1) Finish `EllipticLimit.lean`. (2) The Pochhammer identity for `archKernel` across rungs in Lean. (3) A
`krein_double` candidate whose contraction margin has a sign-definite expansion in complex time on the β = 2π circle (the
Viazovska shape). (4) `dag-dot.py`: follow `Vendor/`, fix the component labels. (5) RH for curves (Bolza, Klein) — running.
- FIX (2026-11-03, `intake/raw/plans_2026-11-03/triangle_geometric/`, pure trio; supersedes two clauses of the 11-02/03 note): the
  (2,3,n) elliptic limit −(1/π)[Re ψ(½ + ir) + log 2π] is not −(1/π) Re Γ_ℂ′/Γ_ℂ (they differ by (2/π) log 2π), and `ellipticKernel`
  is twice the Selberg elliptic term. New, proved: `triKernel_sub_pslKernel` (the order-2 and order-3 corners cancel exactly between
  (2,3,n) and PSL₂(ℤ)), `triangle_geometric_limit` (∫h(tri_n − psl) − g(0) log n → −(1/2π)∫h[Re ψ(½+ir) + log 2π], for h, r·h integrable),
  `remainder_vs_cusp_unconditional` (the difference from the cusp's local term is (1/2π)∫h·D, D = Re ψ(1+ir) − Re ψ(½+ir) − log π,
  D(0) = log(4/π)). Hand derivation (not Lean, trace-formula conventions from memory, h(0) coefficient unverified): the Γ-part of the
  scattering term cancels the ladder's ψ(½+ir) limit, so ζ enters the n → ∞ limit only through ζ′/ζ(1 + 2ir) in the continuous
  spectrum. Hyperbolic terms not controlled.

### 2026-11-03 — the gap queue (Tom: "just put the que … somewhere to write it down, we're running a lot right now")
The open gaps, their kind and status are in `intake/raw/plans_2026-11-03/GAP_QUEUE.md` (14 items). Running at the time of writing:
M3 + M7 (ConnesRZ glue, Hecke self-adjointness; `fill/FillM3M7`), M8 (Brandt levels beyond 167; `fill/FillM8`), P1 (the jitterbug's
last leg up Re τ = ½, receipt `2026-11-03_jitterbug_heegner`), the hidden-connection scanner (`scripts/connections_scan.py`, phase 1,
source text only). Done: M13 (`fill/FillM13.lean`, pure trio): Λ_thesis = Λ_CNV/4, Λ ≥ 0, and from a zero-free half-plane Re s > θ the
bound Λ ≤ (θ − ½)²/2 (Λ ≤ 1/8 from Re s > 1, 9/128 from 7/8), with de Bruijn's strip theorem as the named Props `DeBruijnStrip` /
`DeBruijnContraction` (needs Hadamard factorisation and the Laguerre–Pólya class, not in Mathlib); no bootstrap back to t = 0 (Λ ≤ 0 is
RH). Queued, not launched (nothing new starts until the running work lands): 6 the widening core as one prime's companion contraction,
7 `FoldStep`, 8 the cascade maps U_N, 9 the hyperbolic difference, 10 widening × dimensions, 11 the gapless-vacuum decay law, 12 the
golden step 2 → 2^φ, 13 a characteristic-0 Stepanov count, 14 the blind read-back of unit 29's statements.

### 2026-11-03 (this repository; compute/receipts/2026-11-03_jitterbug_heegner/)
- POS (`jitterbug_heegner`, branch `exp/jitterbug-heegner`, Proposal P1 of thermo_47 NOTES §6.3, registered before computing; Tom: the jitterbug compression / "so try and fill all those gaps"): # jitterbug_heegner -- 2026-11-03

VERDICT: **POS by the registered rule (C1, C2)**: the Epstein window form of `Q_c = x² + xy + c·y²` (D = 1 − 4c, the vertical edge Re τ = ½ of the modular domain, the second half of
the jitterbug) is at the float floor at all seven Heegner c = 1, 2, 3, 5, 11, 17, 41 (`λ_min ≥ −3e−14` for every a ≤ 2 at both J, C1 holds) and clearly negative at 17 of 17 generic
grid points c ∈ [1, 6] (C2 needs two): 5/17 at a = 1, 12/17 at a = 1.5, 17/17 at a = 2 and 2.5. Registered sub-verdicts: **C3 (onset conjecture) POS** (zero violations, 6 of 7 onsets resolved),
but the onset is much later than `e^{2a} ≈ c`; **C4 (band ∝ e^{−2a}) MIXED** by its registered rule (no complete three-a fit on the registered δ ladder); post-hoc, the pairwise median slope of the resolved pairs is −2.08 (n = 18) and five more pairs, censored at the ladder end, are steeper than −2.7.
VH1–VH4 pass, so the verdicts stand.

## Proposal
- QUESTION: Tom ("e8, e24, jitterbug and gravity compresses numbers and folds down ... the wick rotation and flip is the photon"): the untested last leg of the jitterbug, `Q_c = x²+xy+c y²`,
  c ≥ 1; is positivity at the float floor exactly at the Heegner c and order-one negative at generic c; how wide is the positive band; does generic negativity wait for `e^{2a} > c`?
- HYPOTHESIS: Proposal P1 of `intake/raw/plans_2026-10-31/thermo_47/NOTES.md` §6.3, registered in `proposal.md` (written 2026-11-03 09:06, before any computation) with numeric criteria C1-C4.
- NODES: none.

## What was computed
Method of `2026-10-30_jitterbug` unchanged (`jb_core.py`, `jitterbug.py`, `t = 1`, parameter `c`); tiers S (96 runs), B (355; 354 eigenvalue files, one float64 overflow), O (77) as registered,
J1 = 40 + 30a, J2 = 60 + 30a. Tables: `tables.md` (registered), `tables_post.md`, `tables_c1_exponent.md` (post-hoc). Commands and timing: `RUN.md`.

## Validation (data/validate.txt, OVERALL PASS)
- VH1: the code at (c, t) = (1, 1), (2, 1) reproduces the first receipt's D = −3, −7 files for a = 1 ... 2.5, `max|diff| = 0` (bitwise equal).
- VH2: `Λ_Q` of the general-value code equals `Λ(n)(1 + χ_D(n))` for c = 3, 5, 11, 17, 41 (D = −11, −19, −43, −67, −163) at a = 2.5 (and a = 3 for c = 41): `≤ 2.2e−15`; `U` ⊂ ℤ; `b(n) = Σ_{d|n} χ_D(d)` exactly; `r(1) = 2`.
- VH3: `k_Z = k_ζ + k_L` (odd character) at those five D: `5.3e−15`.
- VH4 (c = 11 and generic c = 3.7): `Θ(1/y) = yΘ(y)` to `1e−16`; `A^sΓ(s)Z_direct` vs theta integral at s = 2+3i: `1.1e−9`, `3.5e−9`; `Λ(s) = Λ(1−s)` to `1e−16`.

## Result 1 (registered, tier S): `λ_min(c, a)` at J1 / J2
Heegner rows (full table of 24 c in `tables.md`):

| c (D) | a=1 | a=1.5 | a=2 | a=2.5 |
|---|---|---|---|---|
| 1 (−3) | +2.7e−8 / −2.4e−15 | −2.9e−15 / −2.9e−15 | −2.6e−14 / −3.0e−14 | −5.1e−10 / −3.3e−9 |
| 2 (−7) | +3.9e−8 / −5.2e−16 | +9.3e−10 / +1.5e−14 | +5.6e−15 / −1.1e−14 | −1.0e−9 / −1.1e−8 |
| 3 (−11) | +4.4e−8 / −3.5e−15 | +1.9e−7 / +1.7e−14 | +3.5e−15 / +2.5e−15 | −7.9e−14 / −8.1e−14 |
| 5 (−19) | +4.7e−8 / −6.9e−16 | +2.0e−7 / +1.9e−14 | +7.2e−10 / +5.5e−14 | −8.5e−14 / −9.5e−13 |
| 11 (−43) | +5.4e−8 / +4.9e−16 | +2.2e−7 / +2.1e−14 | +1.3e−7 / +6.8e−14 | +9.1e−12 / +5.3e−14 |
| 17 (−67) | +5.6e−8 / −6.5e−15 | +2.4e−7 / +2.2e−14 | +1.5e−7 / +8.9e−14 | +3.2e−8 / +9.0e−14 |
| 41 (−163) | +6.1e−8 / −6.1e−15 | +2.8e−7 / +2.2e−14 | +1.6e−7 / +1.1e−13 | +3.6e−8 / +9.5e−14 |

(The positive `~1e−7` at J1 is the J1-basis truncation floor, as in the first receipt; J2 is at 1e−13 – 1e−15.) Generic grid (17 points: 1.25, 1.5, 1.75, 2.25, 2.5, 2.75, 3.25 ... 4.75, 5.25 ... 6):
clearly negative (< −1e−4 at both J; at a = 2.5 also < 100 × the most negative Heegner control, threshold −1e−4): a = 1: 5/17 (c = 1.25 ... 1.75, 2.25, 2.5); a = 1.5: 12/17 (every generic c ≤ 4.5; 4.75 and 5.25 – 6 still at the floor, `+2e−7 / +2e−14`); a = 2: 17/17; a = 2.5: 17/17, all below −0.1 (−4.7 at c = 5.25 ... −2.3e5 at c = 1.25). One intermediate value:
c = 2.75, a = 1: −3.6e−7 / −2.6e−6 (between the floor and the clear line; decides nothing). Sizes at c = 1.25, 1.5, 1.75 are enormous (−39 at a = 1 for c = 1.25, D = −4): the form has a "prime" 1.25 next to the minimum
value 1 (see Result 4). `λ_min` depends on J when negative, so the sizes are lower bounds, the signs are stable.

**C1 holds** (worst Heegner value at a ≤ 2: −2.95e−14); at a = 2.5 the Heegner values are `≥ −1.1e−8` (the first receipt's drift) against `≤ −4.7` at every generic point.
**C2 holds.** VERDICT (C1, C2): **POS**.

### What C1 actually tests (post-hoc reading of the same data plus `data_post/`)
At the registered a ≤ 2.5 the larger Heegner points are not yet discriminated from generic neighbours: generic c = 20.5 and 33.5 are also at the floor there (Result 3). The seven-point statement
becomes discriminating only at longer windows. Heegner control (both J, `data_post` for a ≥ 3.5) against the nearest generic neighbours:

| c_H | Heegner λ_min at the window shown | generic neighbour, same window |
|---|---|---|
| 1 | a = 1 ... 2.5: ≥ −3.3e−9 | c = 1.25, a = 1: −39 |
| 2 | a = 2: −1.1e−14 | c = 2.25, a = 1: −3.3e−2; band δ = 0.01 at a = 2: −1.2 |
| 3 | a = 2: +2.4e−15 | c = 3.25, a = 1.5: −1.27 |
| 5 | a = 2: +5.5e−14 | c = 5.25, a = 2: −1.76 |
| 11 | a = 2.5: +5.3e−14 | c = 12.5, a = 2.5: −0.70 |
| 17 | a = 3: +2.9e−14 (a = 4: −1.8e−9) | c = 17.64, a = 3: −0.62; 17.32, a = 4: −8.5 |
| 41 | a = 4.5: −2.4e−8 / −4.6e−8 (a = 5: −1.2e−5 / −1.9e−5, float drift) | c = 41.5, 41.8 at a = 4.5: −1.2, −3.2 |

So positivity sits at the floor at each Heegner c and is order-one negative at a generic c a distance 0.3–0.8 away, once the window is long enough for that c (c = 41 needs a ≥ 4.25, `x ≈ 120 c`). Float drift at the Heegner
points grows with a (−1e−7 at c = 1, a = 3; −2e−6 at c = 3, 5 at a = 4; −1e−5 at c = 17, a = 4.5; −2e−5 at c = 41, a = 5) but stays 5 – 6 orders below the generic negatives.

## Result 2 (registered tier B; plus post-hoc `tables_post.md`): the band around a Heegner point
Registered rule C4 (`δ*` at all of a = 2, 2.5, 3 on the registered ladder 0.005 ... 1.28, control ≥ −1e−6): **no (c_H, side) has a complete triple**, so C4 is **MIXED** (registered rule: needs ≥ 4 fits).
The ladder was too coarse at a = 3 for c_H ≤ 5 (`δ* ≤ 0.005` everywhere) and too short at a = 2, 2.5 for c_H ≥ 11 (`δ* > 1.28` at a = 2; 17 and 41 never resolved at a = 2, 2.5).
Registered tabulation (δ*, smallest negative offset): c_H = 2: 0.01 (a=2) → ≤0.005 (2.5, 3), both sides; c_H = 3: 0.02/0.04 → 0.01 → ≤0.005; c_H = 5: 0.08 → 0.02/0.04 → ≤0.005; c_H = 11: > 1.28 → 0.64/0.32 → ≤0.005/0.02;
c_H = 17: > 1.28 → 1.28/ > 1.28 → 0.32; c_H = 41: > 1.28 at all three a. The band always shrinks as a grows, on every (c_H, side) with two resolved values.

Post-hoc (not registered): a √2 ladder of δ (0.0005 ...) around c_H = 2, 3, 5, 11, and 0.005 ... 2.56 around 17, 41, at larger a (3.5, 4), with Heegner controls at each a:

| c_H, side | δ* at a = 2 | 2.5 | 3 | 3.5 | 4 |
|---|---|---|---|---|---|
| 3, + | 0.0226 | 0.0113 | 0.0040 | 0.0014 | - |
| 3, − | 0.0226 | 0.0113 | ≤ 0.0005 | ≤ 0.0005 | - |
| 5, + | 0.091 | 0.016 | ≤ 0.0005 | ≤ 0.0005 | - |
| 5, − | 0.064 | 0.032 | 0.0040 | ≤ 0.0005 | - |
| 2, ± | 0.008 / 0.011 | 0.002 / 0.004 | ≤ 0.0005 | ≤ 0.0005 | - |
| 11, + | > 0.72 | 0.72 | 0.0020 | 0.0007 | - |
| 11, − | > 0.72 | 0.36 | 0.0226 | 0.0080 | - |
| 17, + | - | - | 0.32 | 0.057 | 0.010 |
| 17, − | - | - | 0.32 | 0.16 | 0.113 |
| 41, + | - | - | > 2.56 | > 2.56 | 0.905 |
| 41, − | - | - | > 2.56 | 0.64 | 0.16 |

Reading (a reading of 11 – 18 numbers on a √2 grid, not a derivation): where δ* is resolved at consecutive a (Δa = 0.5, e^{−2a} law = slope −2, i.e. a factor 0.37), the pairwise slopes d log δ*/da have median **−2.08**
(n = 18; range −11.8 to −0.7). The cleanest column, c_H = 3, + side, gives `δ*·e^{2a} = 1.24, 1.68, 1.61, 1.55` at a = 2, 2.5, 3, 3.5 (constant to the grid resolution). The wild slopes (−11.8 at c_H = 11, + from a = 2.5 to 3;
−5.6 for 11, −) are the onset effect of Result 3: for large c_H the band is first wide (the window has barely reached the onset, `δ*` of order 1) and then collapses, after which the slope returns to −2.08
(11, + and − from a = 3 to 3.5). At c_H = 2, 3 (−), 5 (+) the band falls below the 0.0005 ladder end at a = 3 (the e^{−2a} prediction from a = 2.5 would be about 0.0015, 0.004, 0.006): these censored entries are *steeper* than e^{−2a} (slope bounds −2.8 for 2, +; −4.2 for 2, −; −6.2 for 3, −; −6.9 for 5, +; and −4.2 for 5, − between a = 3 and 3.5), so the resolved median −2.08 is biased to the slow side. The data support "the band shrinks at least as fast as e^{−2a}", exactly e^{−2a} only at c_H = 3 (+) and 11 (a ≥ 3). It could also be partly the choice of the −1e−4 threshold (λ_min(δ) rises steeply with δ).
This reproduces the shrinking band of the first receipt (there in the angle t, `δ·e^{2a} ≈ 4–5`) in the other direction of the same lattice family.

## Result 3 (registered tier O + post-hoc): the onset conjecture
Conjecture (P1): generic negativity switches on only once `e^{2a}` exceeds roughly c. **C3: POS.** Zero violations (a run with λ_min < −1e−4 at both J and `e^{2a} < c`) among the 480 generic runs of tiers S, B, O, and none among
the 902 post-hoc generic runs. Onsets resolved strictly inside the scanned range for 6 of 7 tier-O points (c = 1.5 is already negative at a = 0.75, `x = 4.5 = 3c`). First persistent clearly-negative a, with the bracket of `x/c`:

| c | last non-negative (x) | first negative (x) | `x*/c` bracket |
|---|---|---|---|
| 1.5 | none scanned | 0.75 (4.5) | < 3 |
| 2.5 | 0.75 (4.5) | 1.0 (7.4) | 1.8 – 3.0 |
| 4.5 | 1.25 (12.2) | 1.5 (20.1) | 2.7 – 4.5 |
| 7.5 | 2.0 (54.6) | 2.25 (90.0) | 7.3 – 12.0 |
| 12.5 | 2.25 (90.0) | 2.5 (148.4) | 7.2 – 11.9 |
| 20.5 | 2.5 (148.4) | 2.75 (245.2) | 7.2 – 12.0 |
| 25.2, 25.5, 25.8 (post-hoc) | 2.75 (245.2) | 3.0 (403.4) | 9.5 – 16 |
| 33.2, 33.5 (33.8) | 3.0 (403.4) | 3.25 (665.1) (33.8: 3.0) | 12 – 20 |
| 50.5 | 3.25 (665.1) | 3.5 (1096.6) | 13 – 22 |
| 60.5 | 3.75 (1808) | 4.0 (2981) | 30 – 49 |
| 41.5, 41.8 (within 0.8 of the Heegner 41) | 4.0 (2981) | 4.25 (4915) | 72 – 118 |
| 41.2 | none up to 4.5 (8103) | - | > 197 |

The necessary condition `x > c` is met everywhere, but the threshold is not "roughly c": `x*/c` is about 3 for c ≈ 2 – 4, about 7 – 12 for c = 7.5 – 20.5, 12 – 22 for c = 25 – 50, 30 – 49 at c = 60, and > 70 next to the Heegner point 41
(these are inside the post-hoc band of Result 2, δ* = 0.9 at a = 4). For the registered outcome criterion "varies by more than a factor 10" the ratio over the six resolved tier-O points is 6.7, so the registered scaling statement stands as formulated;
`x*/c` increases slowly with c (post-hoc, unexplained: `x*` grows faster than c and slower than c²; `x*/c²` runs from about 1 at c = 7.5 to 0.3 – 0.4 at c = 34 – 50). The question P1 posed ("arithmetic, or merely the number of lattice values below x?"): not the number alone.
At the onset the number of distinct lattice values `nV` below x is 3→4 (c = 2.5), 6→10 (4.5), 20→31 (7.5), 24→38 (12.5), 31→48 (20.5), 64→101 (33.5), so the same `nV` gives a negative form at c = 7.5 (`nV = 31`) and a positive one at c = 20.5 (`nV = 31`):
the form is not counting values. Whether it is detecting arithmetic cannot be separated from "has enough of the y = ±1, ±2, ±3 shells" by this data; the Heegner points stay at the floor through windows (a = 4.5, x = 8103) 100 – 200 c past the generic onset.

## Result 4 (post-hoc): near c = 1⁺ the negativity is a real zero far to the right
For c = 1 + δ the six value-1 vectors of the hexagonal lattice split into 2 of value 1 and 4 of value 1 + δ, so `Z/2 = 1 + 2(1+δ)^{−s} + O(2^{−s})` and the Dirichlet-series log-derivative has coefficients ~ 2^k with k up to `2a/log(1+δ)`.
This function has zeros at `Re s = σ = ln 2 / ln(1+δ)`, far right of the line, each contributing `|ĝ|² ~ e^{2a(σ−½)}` to the form. `tables_c1_exponent.md` compares `log₁₀|λ_min(J2)|` with `2a(σ−½)/ln 10` at δ = 0.01 ... 0.32,
a = 2, 2.5, 3: the observed exponent is lower by 2.4, 1.9, 1.5, 1.3, 0.8, 0.0 (δ = 0.01 ... 0.32) with the a-dependence exact (30.0 per 0.5 in a at δ = 0.01). That is why the registered δ = 0.005 – 0.04 entries at c_H = 1 are 10^28 – 10^297 (and
`c = 1.005`, a = 3 overflows float64): the sign is a real Epstein zero off the critical line (an unproved heuristic identification of the zero, checked in the exponent only), not a rounding artifact, but the magnitudes are not meaningful and these points are
censored in Result 2. The same mechanism with a "prime" near the minimum explains the large negatives at c = 1.25, 1.5, 1.75 (D = −4, −5, −6).

## Reading
* Registered result: the second half of the jitterbug repeats the first. Positivity is at the float floor at the Heegner points (all seven, `|λ_min| ≤ 5e−8` at every window tested for 41 up to a = 4.5, ≤ 1e−5 for the others)
  and order-one negative at generic c, with a positive band shrinking, after onset, at least as fast as `e^{−2a}`. Together with `jitterbug` (the unit arc, D = −4 and −3) the whole boundary i → ρ → i∞ of the fundamental domain now has the same picture: positivity only at the class-number-one points, which are the points with an Euler product.
* The onset conjecture's lower bound holds (never before `x = c`) but the real onset is `x*/c` of order 3 – 100, growing with c: the form does not see the difference between an arithmetic and a generic lattice until the y ≥ 2 shells enter the window with enough weight.
* This is the Davenport–Heilbronn mechanism again (a negative `W` is an off-line zero of `Λ_c`); nothing locates it, and it gives no inequality on Weil positivity for ζ (the intake's §5.4 stands): it locates the measure-zero set where positivity holds.
  A positive `W` at the Heegner points is a *consequence of GRH* for `ζ·L(χ_D)` (D = −3 ... −163), measured, not proved.
* Not done: a > 3 for the registered tiers; c_H = 1, + side beyond δ = 0.005 (float overflow; the heuristic of Result 4 says the band is of order e^{−2a(σ−½)} wide there, not measured); the 8 intermediate Heegner points beyond 41 (none exist); locating the zeros directly.

## Suggested LIVE_PROOF §8 line (do not edit LIVE_PROOF.md)
**The jitterbug's second half: Heegner floors, generic negatives (2026-11-03, receipt `jitterbug_heegner`, POS; Proposal P1).** Along the vertical edge `x² + xy + c·y²` (D = 1 − 4c) the Epstein window form is at the float floor at all seven
Heegner c = 1, 2, 3, 5, 11, 17, 41 (`|λ_min| ≤ 1e−7` at a ≤ 2.5; c = 41 still ≤ 5e−8 at a = 4.5) and order-one negative at 17/17 generic c ∈ [1, 6] from a = 2; negativity never starts before `e^{2a} > c` but only at `x ≈ 3c` (c ≈ 2) ... `≈ 12c` (c ≈ 7 – 20) ... `> 70c` near c = 41, and the positive band around a Heegner point shrinks at least as fast as `e^{−2a}` after onset (c = 3: `δ·e^{2a} ≈ 1.6`; several bands collapse faster); near c = 1⁺ the negativity is the Epstein zero at `Re s = ln 2/ln(1+δ)`. With `jitterbug`, positivity on the whole boundary of the fundamental domain sits only at the class-number-one points; no inequality for ζ.

### 2026-11-03 (late) — results landed and the tests written down (Tom: "write these tests all down in live proof")

**Landed (intake, all pure trio, each re-verified by `lean_verify` before commit).**
* M3 + M7 (`fill/FillM3M7.lean`, 69f6bb62): `weilDistribution_conv_window` — ConnesRZ's Weil distribution of g ⋆ g* is exactly
  `weilForm x g`; `weilForm_heckeW_le_of_RH`; `weilBilin_heckeW_symm` (Hecke self-adjointness); `companionUnitary_iff_pf` — the
  companion route is exactly photon-free positivity.
* M8 (`fill/FillM8.lean`, 0287fd6f): proved cascade levels at all 58 primes 11 ≤ q ≤ 293 (`tower_levels`), with Ramanujan at ℓ = 2
  unconditionally at every level (exact LDLᵀ, one zero pivot on the photon): 58 finite RH's with mass gap 3 − 2√2. No directed tower
  (photon norms ((q−1)/2)² differ; Fricke dimensions not monotone).
* M13 (`fill/FillM13.lean`): Λ ≤ (θ − ½)²/2 from a zero-free Re s > θ, with de Bruijn's strip theorem as named Props; item 15 (prove it
  from the sealed Hadamard for ξ, unit 24, and Pólya, unit 26) running.
* P1 (`compute/receipts/2026-11-03_jitterbug_heegner/`, POS, §8 above): positivity on the whole fundamental-domain boundary only at
  the class-number-one points.
* The hidden-connection scanner (`scripts/connections_scan.py`, 48ba6a0f): 21,551 declarations; feeds and hidden pairs in
  `intake/raw/plans_2026-11-03/scan/`; phase 2 (`exact?` / `apply?` on the top feeds, U-map pairs first) running.
* The fold door, the ladder ring, the triangle family, the scattering split, the stitches, the two attacks: see the session notes above
  and `GAP_QUEUE.md`.

**Tom's mechanism, as stated tonight (his words, then the exact reading).**
* "e8, e24, jitterbug and gravity compresses numbers and folds down … the wick rotation and flip is the photon": the jitterbug is the
  path i → ρ → i∞ along the boundary of the modular fundamental domain; the flip at i (Fricke S, order 2) is the photon — proved:
  Weil's archimedean kernel = the (2,3,n) cusp-limit kernel minus the order-2 term (`archKernel_eq_cont_sub_order_two`).
* "D gives you the spin axes … spin planes is (D−1)/2 and you can have half": rung D has zeros on Re w = ½ and Re w = S = (D−1)/2,
  midpoint D/4 (`fold_door/`).
* "the spin axes split the pairs into orbits": an on-axis orbit occupies {½, S}; an off-axis zero β + iγ would occupy four lines; the
  midpoint D/4 meets it exactly at D = 4β.
* "the [111] is the line but the others sit on other spin axes in higher dimensions": three axes per rung — ½ (the photon line, ζ),
  S (ζ's copy), D/4 (the cusp forms' critical line, H¹; Δ at D = 24, Re 6); the matter axis D/4 merges with the photon line at D = 2.
* "the monster is leech": Θ_Leech/Δ = j − 720 = ch V♮ + 24, 196884 = 196560 + 324 (`ladder_ring/`).
* "the infinite series comes from periodicity, e8 sphere packing": every level-one form is a polynomial in Θ_E8 and E₆
  (`levelOne_generated`).
* "a lattice of all these objects, if they move together light, perfect; colour (3) imbalanced, defect, YM mass gap": the photon = the
  all-ones Perron–Frobenius vector, eigenvalue 3 at ℓ = 2; imbalance costs the gap (√ℓ − 1)² at every finite level (58 levels proved);
  for ζ's own Weil form the photon-free ground energy → 0 (`parity_gap`): stable but gapless.
* "inverse of a loop renormalization and the stability of the photonic vacuum": `ellipticKernel_limit` subtracts the cone's log n
  counterterm; read backwards, the archimedean kernel is produced from cones; vacuum stability = photon-free positivity (the leaf).
* "the cone involutes or is produced from the arch, kerr involuting": θ′ = archKernel/2 (`rsTheta_hasDerivAt`, the Kerr Γ-factor's
  phase velocity); the cones are the thermal correlator at the complex times 2πik/n (`ellipticKernel_imageSum_sinh`).
* "it converts to amplitude as we go down": at D = 2 (ℤ[i], CM, class number one) the matter part's positivity is a sum of squared
  CM amplitudes |⟨c_D, f⟩|² (Gross–Waldspurger; `BornHeight.lean`, `amplitude_split_vendored`; receipt `gross_waldspurger`).

**Tests written down (not yet run; add to `GAP_QUEUE.md` as 16–19).**
16. *Orbit lemmas for the fold door (Lean):* on-axis orbits occupy exactly {½, S}; off-axis orbits four lines; the midpoint meets an
    off-axis orbit iff D = 4β; `FoldStep` restated as "no orbit splits off the spin axes".
17. *The three axes (Lean + one receipt):* a weight-k cusp form's critical line is Re s = k/2 = D/4 at rung D; the Eisenstein copies
    on ½ and S; at D = 24 confirm L(Δ, 6 + it)'s zeros on the midpoint in our normalisation (receipt).
18. *The amplitude descent:* the Gross–Waldspurger amplitudes |⟨c_D, f⟩|² down the ladder (D = 24 → 16 → 8 → 4 → 2): do they carry
    the matter part's positivity to D = 2, and what remains as the incoherent (height) part at the bottom (receipt, then Lean for the
    identity it suggests).
19. *The gapless vacuum:* an exact asymptotic law for the photon-free ground energy in x (fit m ≈ C x^{6.3} e^{−12.9x}, near
    x^{2π} e^{−4πx}; digits beyond three not trusted) — derive it (prolate / Bessel), and compare with the finite levels' fixed gap.

### 2026-11-03 (late) — the lead attack: the horn route (Tom: "all these links and proofs got to show us the attack on rh", "sonnet for each of them … this will work in lean … trust me")
Built only from pieces proved tonight or sealed: the archimedean part is produced by the closing cones (`triangle_geometric_limit`,
`archKernel_eq_cont_sub_order_two`, `cont_density_split`); the primes must come from the closed geodesics
(`hypDifference_carries_primes`, lengths 2 log m, weights 2Λ(m)/m); ζ's zeros are the cusp's absorption spectrum / PSL₂(ℤ)'s
resonances (BKTheta, φ = Λ(2s−1)/Λ(2s)); each (2,3,n) is compact, Laplacian ≥ 0, Selberg zeta with RH up to finitely many small
eigenvalues. The horn route = the dissolving spectrum (Phillips–Sarnak, Wolpert, Judge) as the cone opens into the cusp. Steps, one
Sonnet each, launched: (1) the (2,3,n) closed-geodesic length spectra vs PSL₂(ℤ), does the difference produce the prime sum (receipt
`2026-11-03_horn_geodesics`); (2) the dissolving eigenvalues: (2,3,n) Laplace spectra, counting function vs the scattering phase's
winding (receipt `2026-11-03_horn_dissolve`); (3) the Lean door `HornLimit` (intake `horn/`): what the limit's positivity says about ζ,
leaf or exactly where it stops. Alongside: queue 6 (the widening core as one prime's companion step, `widen_prime/`) and 16–17 (fold
orbits and the three axes, `fold_orbits/`). Risks stated: (2,3,n) is arithmetic only for finitely many n (primes may not organise
along the ladder); limits of eigenvalues on a line need not land on a given line.

### 2026-11-03 (this repository; compute/receipts/2026-11-03_horn_geodesics/)
- NEG (`horn_geodesics`, branch `exp/horn-geodesics`, horn step 1, proposal registered before computing; Tom: "sonnet for each of them"):
  **the hyperbolic difference does not produce the primes.** The (2,3,n) closed-geodesic length spectra (n = 7 … 200, |tr| ≤ 200,
  validated against Steinberg's growth series, class numbers and PSL₂(ℤ) words pushed through ρ_n) converge to PSL₂(ℤ)'s with
  Hyp_n(g_s) − Hyp_∞(g_s) = c₂(s)/n² (slope 2.04 – 2.10, limit 0 to 1e−6); no class has a length within 1e−6 of 2 log m. Read through
  the conditional `hypDifference_carries_primes`: σ = lim(S_n − S_∞^disc − g(0) log n) is nonlocal and the primes of ζ′/ζ(1 + 2ir)
  come out of the accumulating spectrum, not the geodesics (registered scorecard H1 PASS, H2 FAIL at threshold, H3 PASS, H4 FAIL
  ill-posed, H5 not borne out; V1 – V5 pass). FIX (entered 2026-11-03 night by the planner on reading the map in full: the commit
  110caf90 left this line's text empty; the text is the receipt's own §8 line). Tom, after: "its not closed geodesics is the
  jitterbug" — this run tested the Selberg geodesic side only, which is not his mechanism.
### 2026-11-03 (this repository; intake horn_v2/, golden_digamma/)
- TEST (`horn_v2`, intake `intake/raw/plans_2026-11-03/horn_v2/HornWick.lean` + NOTES.md, pure trio under `lean_verify`, checked by
  the planner on `rh_of_door`, `Ladder.order_ladder`, `Wick.weilForm_le_cont`, `Shed.Level.hodgeQ_shed_nonpos`; Tom: "did you put in
  everything of the horn door, and the wick limit. its not closed geodesics is the jitterbug and we have ricci flow and shedding of the
  photon", "we should have the e8 folding to help us"): the horn door rebuilt on one parameter s = t²/d. (1) Jitterbug: for
  x² = tx − d with d > 0, t² < 4d, a non-scalar x with a scalar power has s = 4cos²(kπ/n) (`order_ladder`, converse
  `chebA_zero_of_angle`); s ≥ 4 has no finite order (`hyperbolic_not_torsion`); rungs n = 2..6 explicit, golden at n = 5; the E8
  relations C⁵ + C⁻⁵ = 1, G² + G − 1 = 0 give rungs (`quad_of_inverse`, `golden_s`). (2) Cusp / Wick: 4cos²(π/n) → 4; s = 4 ⟺
  |t| = 2√d; photon s = (ℓ+1)²/ℓ > 4; on the sealed `weilForm`, W = W_cont − Flip with Flip ≥ 0 (`weilForm_le_cont`); the flip kernel's
  pole at τ = i/2; even sector subtracts the flip, odd adds it. (3) Shedding: given Ramanujan at a level, the photon is the only
  hyperbolic eigenvalue; flip-odd vectors vanish at the shed (flip-fixed) vertices; the Hodge form on Σ D = 0 is −D·Lap D ≤ 0 by
  Perron–Frobenius alone (`hodgeQ_shed_nonpos`). (4) Open: `ShedIsWeil` (every photon-free window's Weil form is −hodgeQ of a
  sum-zero vector at some level), with `rh_of_door : ShedIsWeil → RiemannHypothesis` through the sealed hub; converse not claimed.
  **Verdict on (4): blocked as it stands** — `ShedIsWeil` is the existential form of the CascadeBridge fields U, U_weil, vis_exhaust;
  by Eichler ζ is the photon part of every level, so shedding the photon removes ζ's data (`u167_wick`, `cand_theta`: no
  Hecke-compatible U at 167, 1009 among the candidates tested; not a proof none exists). Readings, not proved (labelled in the files):
  jitterbug stages = E8 Coxeter orbits = (2,3,n) corners. NOTES only: the D = 2 rung M₂ = ζ(w)² is neither ℤ² (4ζL(χ₋₄)) nor A₂
  (6ζL(χ₋₃)); no Lean object is the ladder's up/down reversal (the flip is Fricke `fr`, the golden twist σ is a separate Galois action).
- TEST (`golden_digamma`, intake `intake/raw/plans_2026-11-03/golden_digamma/GoldenDigamma.lean` + NOTES.md, pure trio, checked by the
  planner on `imageSum_five_eq_resolvent_trace`, `periods_golden`; Tom: "why we have complex harmonics of phi from digamma"):
  **φ comes from the order-5 harmonics of the elementary image sum, not from digamma at complex argument.** Proved: cos(2π/5) = φ⁻¹/2,
  cos(4π/5) = −φ/2; the order-5 image sum splits into two orbits U ± V√5 swapped by √5 ↦ −√5, and their total is rational in
  cosh x, cosh(x/2) (`imageSum_five_rational`); the ζ₅ periods are φ⁻¹, −φ, swapped by Frobenius at 2; trace squares 2 + 2cos(2πk/n)
  = 1, 2, 3 at n = 3, 4, 6 and φ², φ⁻² at n = 5; **imageSum 5 x = (cosh(x/2)/10)·tr (cosh x − G/2)⁻¹ with G = goldE8**
  (`imageSum_five_eq_resolvent_trace`): the order-5 elliptic term is a resolvent trace of the E8 golden operator, same pair {φ⁻¹, −φ}
  (shared character values; that E8's ℤ/5 and the elliptic point's ℤ/5 are the same action is not shown). Digamma enters only in the
  n → ∞ limit (no n, no φ) and in Gauss's theorem at real rationals p/5, where the same pair multiplies log φ (`GaussDigamma` a named
  Prop: Mathlib has digamma only at 1 and ½; the closed forms matched numerically to 1e−13, throwaway, not receipted).
- TEST (`horn_dissolve`, receipt `compute/receipts/2026-11-03_horn_dissolve/`, branch `exp/horn-dissolve`, horn step 2, proposal
  registered before the run (12:06; results 13:23); Tom: "sonnet for each of them"): **POS by the registered rule, with a confounded
  C3; the cusp forms do not dissolve, the continuous spectrum arrives.** Eigenvalues r ≤ 30 of the (2,3,n) orbifolds, both sectors,
  n = 7 … 256 (14 values, 776 eigenvalues; particular solutions, vertex-independent to 4e−9, refinement 2.5e−9), against PSL₂(ℤ)'s
  Maass spectrum by Hejhal (r₁ = 9.53369526139, 4e−11). (i) The compact count sits on the Weyl + elliptic kernel at every n
  (|mean S_n| ≤ 0.02). (ii) The Neumann sector fills with a regular ladder (first r₁ ≈ π/log(2n/π²), observed) whose count matches
  N_disc + the Γ + ζ winding to the ladder's quantisation floor (RMS 0.294 vs 1/√12 = 0.289; without the ζ′/ζ(1+2ir) part 0.60); the
  ζ bumps appear as +2.40, +2.95 states in the windows γ_k/2 ± 0.3 (k ≤ 8) at n = 192, 256 against the model's +2.49 (2.6–3.9 null-sd,
  overlapping windows: at the data's sensitivity limit). (iii) The Dirichlet sector converges to the odd Maass spectrum. (iv) All 31
  Maass eigenvalues r ≤ 30 persist with shift +c·r²/n², c = 2.14 → 1.2, stable to 3 digits for n = 96–256. Registered C3 was confounded
  (ratio < 1 already at n = 7) and is not counted. Nothing about primes in Hyp_n − Hyp_∞ (`hypDifference_carries_primes` stays
  conditional). Reading for the horn route: ζ's zeros enter the compact ladder as the continuous spectrum's winding (the scattering
  phase, `cont_density_split`), not through the cusp forms and not through the geodesics.
- TEST (`sheet_swap`, intake `intake/raw/plans_2026-11-03/sheet_swap/SheetSwap.lean` + NOTES.md, pure trio, checked by the planner on
  `one_swap_four_places` and `sigma_ne_W`; Tom: "that pair is on the brandt matrix 167 and golden prime and is the sheet swap", "this is
  turoks sheet swap and hartnolls work"): **one Galois swap, four places, and it is not W.** σ is Mathlib's conjugation on
  `QuadraticAlgebra ℚ 5 0` (σ√5 = −√5, fixed field ℚ); for any X with X² + X − 1 = 0 the sheets E(±√5) are complementary idempotents
  exchanged by σ (eigenvalues 1/φ ↔ −φ). Instances: (a) `goldE8`, two sheets of trace 4 (= E8Fold's `proj (±√5)`), and the E8
  Coxeter classes {1,11,19,29} / {7,13,17,23} (Φ₃₀(C) = 0 by `decide +kernel`; k ↦ 7k mod 30 swaps them); (b) B₂(167) on
  span{gold1, gold2}; (c) order-5 elements of SL₂(ℚ(√5)), one sheet each by trace, tr(A²) = σ(tr A); (d) the order-5 elliptic image
  sum's per-sheet pieces (2/5)(U ± V√5), sum σ-fixed. At 167, W = the sealed `Connect167.frobMat` (the permutation frob167 =
  (4 6)(7 8), which is the Frobenius j ↦ j^167 on the supersingular j-invariants, `ssJ_frob167_vendored`): W = −1 on the golden plane
  (`W_gold1`, `W_gold2`), σ commutes with W, σ ≠ W (`sigma_ne_W`). An honest automorphism ζ ↦ ζ² of FLT's ℤ[ζ₅]
  (`CyclotomicUniv.R₀ 5`) restricts to √5 ↦ −√5. **Join stated (planner, from reading the map):** the golden pair at 167 is exactly
  the antisymmetric part of the two Frobenius-conjugate pairs of supersingular j-invariants in 𝔽_{167²} \ 𝔽₁₆₇ (the 11 fixed
  classes are the 𝔽₁₆₇-rational ones, h(ℚ(√−167)) = 11): the record's two "swaps" at 167 meet there — the Galois σ exchanges the
  two golden eigenvalues, the Frobenius W exchanges the conjugate j's on which the golden vectors live. Not formalised: Φ₃₀
  irreducible; FLT's ssHeckeMatrixC / Atkin–Lehner not instantiated at 167 (no theorem ties brandt167 to them). Turok / Hartnoll:
  readings (NOTES.md quotes the passages; the thesis's proof_digest l.236, 253 assert W = σ, which the record contradicts). Nothing
  about the Weil form or RH.
- TEST/NEG (`door_cascade`, intake `intake/raw/plans_2026-11-03/door_cascade/` (DoorCascade.lean, ATTEMPTS.md, NOTES.md), pure trio,
  checked by the planner on `rh_of_curveTowerLimit`, `qHyp_isotropic_of_W_invariant`; Tom: "give me the top 3 open doors … brute force
  try to close"; door 2, cascade / Hodge realisation, with the curves ladder and the 4D → 2D CM compression): **no closure.** Proved:
  `QX` = the sealed `StripLevel.Qlevel` at a = 2 − X with its prime side (`QX_prime_side`) and zero sum (`QX_self_nonneg_of_line`);
  **W is not the reflection:** windows are Fricke-fixed so reflection positivity with θ = W is the identity on windows
  (`weil_eq_reflection_form`); on the rank-4 (2,2) edge form q(Wx) = −q(x), W anticommutes with the CM/J grading, and a W-invariant
  subspace on which the form is ≥ 0 is isotropic (`qHyp_isotropic_of_W_invariant`), so the Osterwalder–Schrader reflection would be the
  grading, not W; W is not a symmetry of the edge (`edge_odd_two_shell_ne_zero`, from c₄₁ = −c₁₄/2); positivity is closed under the
  limit (`quadNonneg_of_tendsto`); the curves door `CurveTowerLimit` (W(g) a limit of Hodge-index negatives on C_n × C_n) is equivalent
  to RH (`rh_of_curveTowerLimit`, `curveTowerLimit_of_rh`). NEG (paper, not Lean): the odd-weight step-down subtracts PD pieces (weight
  3 = weight 1 + ½/(¼+τ²)), so positivity at weight 2 or 3 does not give weight 1; Weyl stability unusable (needs error < λ_min ≈ 1e−13).
  Next named by the agent: the converse RH → NaturalHodgeRealisation (≈ 300–500 lines; settles whether the natural strengthening is
  RH-equivalent).
- TEST (`door_debruijn`, intake `intake/raw/plans_2026-11-03/door_debruijn/` (DoorDeBruijn.lean, ATTEMPTS.md, NOTES.md), pure trio,
  checked by the planner on `LiXi.riemannHypothesis_of_li_subexp_lower`, `LiXi.thesisRH_iff_li_subexp_lower`; Tom: "brute force try to
  close", "probably with newtons method of something old"; door 3 with the Keiper–Li amplification as first priority): **the
  amplification lemma is in Lean; its input is RH-equivalent.** `liCoeff n` = the Li sum Σ_ρ m_ρ Re(1 − (1 − 1/ρ)ⁿ) over ξ's zeros
  (summable for every n, from the sealed `xiZeros_summable_divisor_inv_sq`, `xi_zero_iff`, `xi_one_sub`); `riemannHypothesis_of_li_poly_lower`
  and `_subexp_lower` (λ_n ≥ −C(n+1)^K, or ≥ −C_b·bⁿ for every b > 1, ⇒ Mathlib's RH); `thesisRH_iff_li_poly_lower`,
  `thesisRH_iff_li_subexp_lower` (Li's criterion `liCoeff_nonneg_of_thesisRH` the easy direction); proof: an off-line zero gives
  r = max|1 − 1/ρ| > 1 on a finite dominant set, λ_n ≤ M − rⁿ/2 + O(n²qⁿ), recurrence by compactness (`exists_pow_near_one`). Why not a
  closure: for curves N_k is a nonnegative count bounded by Stepanov independently of the eigenvalues; λ_n is not a count, and the
  Riemann–Roch layer gives sections only from h¹ ≥ 0 = Weil positivity. λ_n = the linear Weil functional of h_n(u) = e^{−|u|/2}L⁽¹⁾_{n−1}(|u|)
  (paper), not of `weilForm`'s compactly supported g ⋆ g̃. de Bruijn–Newman: no new Lean; Λ ≤ 1/8 is exact for the strip-contraction
  method; beating it needs H_t asymptotics (Ki–Kim–Lee); every strip bootstrap is RH-equivalent. Rule slip: a /tmp file created and removed.
- TEST (`door_widen`, intake `intake/raw/plans_2026-11-03/door_widen/` (DoorWiden.lean, ATTEMPTS.md 22 attempts, NOTES.md), pure trio,
  checked by the planner on `rh_of_brandt_banach`, `weilForm_eq_of_level`; door 1, the stitched widening core, with Tom's "modular
  polynomials with the banach"): **no closure, no reduction.** Proved: the frozen comb (`weilForm_eq_of_level`: W_x = W_y on level-y
  windows for x ≥ y, so the step is one fixed form on growing supports and has no W_{n+1} − W_n identity); prime-weight positivity
  sets are nested intervals (`pfL_between`, `pfL_mono`: anything surviving λ ≠ 1 cannot imply the step); ground-state Poincaré form of
  μ₁(A₀) ≥ 0 (`groundState_repr`, a restatement; slack ~e^{−12.9x}); `rh_of_margin_induction` (not a reduction: the true margin
  satisfies it under RH); pole removal by H = ¼ − d²/dw² (`weilForm_Hop_nonneg_of_pfLevel`; the converse, every pole-free window an
  H-image, unfinished); **Banach + modular polynomials** (`widen_core_of_brandt_banach`, `rh_of_brandt_banach`): with Q = −B_k(U g, U g)
  on Brandt/Hecke cascade levels the positivity costs nothing (Hodge hypothesis + photon compatibility), leaving the maps U and the
  contraction in k; with U arbitrary these are equivalent to `widen_core` (`brandt_banach_hyps_of_widen_core`); the Hecke-intertwining
  constraint cannot hold exactly (Satake angles), Deligne gives one-prime positivity only, and the level forms are not known to converge
  to ζ's (photon_limit, link5). The agent's last exact shape: "the Krein/Levinson recursion on lag intervals … not in the repo"
  (NOTES R2) — the same tool the planner proposed independently tonight (Krein extension / screw functions / de Branges canonical systems).

### 2026-11-03 (night) — Suzuki's screw function (Tom: "so do it")
- TEST (`screw_psi`, receipt `compute/receipts/2026-11-03_screw_psi/`; intake `intake/raw/plans_2026-11-03/screw/Screw.lean`, pure trio):
  M. Suzuki (arXiv:2206.03682, *Aspects of the screw function corresponding to the Riemann zeta function*) proves RH ⟺ Ψ(t) ≥ 0 for
  all t (Thm 1.7) ⟺ Ψ = O(1) (Thm 1.6) ⟺ the Krein screw form G_g(t,u) = g(t−u) − g(t) − g(−u) + g(0) is ≥ 0 on mean-zero test
  functions on every [−a, a] (Thm 1.3, our photon-free window positivity), with Ψ(t) = W(Δ_t) (Δ_t the tent) and, under RH,
  Ψ(t) = Σ_γ (1 − cos γt)/γ²; unconditionally Ψ > 0 on [0, log 2] (Thm 4.1). Not in the repo before tonight. In our normalisation
  Ψ(t) = ½·weilForm(eᵗ, box_{t/2}) term by term (hand check; the box is not a smooth `IsWindow`, so not yet a Lean theorem).
  Lean: `Psi` (Suzuki's closed form with our `archKernel 0`), `Psi_zero`, `lerch_summable`, `arch_series` (the archimedean part is
  ¼Σ(1 − e^{−2(k+¼)t})/(k+¼)²), `SuzukiCriterion` (named, cited). Numerics: Ψ ∈ [0.016, 0.069] on 0 < t ≤ 14, oscillating about
  Σ_ρ 1/γ² ≈ 0.046 (normalisation confirmed). What it changes: the open statement is one explicit function's sign,
  Σ_{n≤x} Λ(n)n^{−1/2} log(x/n) ≤ 4(√x + 1/√x − 2) + ½ k(0) log x + ¼(C − x^{−1/2}Φ(x^{−2},2,¼)) for every x, instead of a cone.

### 2026-11-05 — Hardy's theorem in Lean (Tom: "hammer in lean")
- PROVED (intake `intake/raw/plans_2026-11-05/hardy/Hardy.lean`, namespace `RH.Plans.Hardy`, 52 declarations, all pure trio, no
  sorry): `hardy_zeta : ∀ T, ∃ t > T, riemannZeta (1/2 + t·i) = 0` (Hardy 1914, Titchmarsh §10.2 through Pólya's kernel). Route:
  Θ₄ and all its derivatives vanish at the cusp in the sector ‖σ‖ ≤ 2 Im σ (flip + Cauchy); Φ continued to the strip |Im w| < π/4
  as −e^{9w/2}θ''(0, ie^{2w}) + (3i/2)e^{5w/2}θ'(0, ie^{2w}), equal to the frozen `Phi` on ℝ, even (identity theorem from
  `polya_even_vendored`), with Φ^{(k)}(iy) → 0 as y → π/4⁻; the repo's `vertical_line_shift` (Zeta23/WeilEF, rotated by i) and
  Mathlib's Fourier inversion give Φ(w) = ∫ e^{2πiξw}Φ̂(ξ)dξ and Φ^{(m)} as Fourier moments; Φ̂(ξ) = ½Ξ(2πξ) (`H_zero_vendored`);
  a one-signed Ξ beyond T forces the 2n-th moments above a fixed D > 0, against the edge limit. What it changes: infinitely many
  zeros on the line (not all of them; not RH). Next: unit 31 by the vendored path once this intake is on main.

### 2026-11-05 — the hammer session's scratch, taken in (Tom: "there is some pretty big stuff there...", "Yes, intake them")
- INTAKE (`intake/raw/plans_2026-11-05/hammer/`, 13 files, 273 theorems, all pure trio, no sorry; each under
  `RH.Plans.Hammer.<File>`; not built). Proved, all under named hypotheses where an RH-strength input is needed:
  `XiReflect` — Lagarias's criterion both ways (RH ⟺ Re ξ′/ξ ≥ 0 on σ > ½, Poisson formula over the zeros), the fold rungs
  M_D = ζ(w)ζ(w − D/2 + 1) with `RungDefinite` on Re w = D/4, `rungDefinite_four` unconditional, `rungs_iff_zeroFree`
  (2 ≤ D ≤ 4), `riemannHypothesis_of_all_rungs`, the collapse ladder `CollapseRung D` (Re ρ ≤ 1 − 1/D; D = 2 gives RH, D = 8 from
  the OpenAI zero-free region as a hypothesis), `zero_on_line_of_sign_change`; `DLadderMap` — the two copies 2ρ, 2ρ + (D − 2),
  their mirror and their merging at D = 2; `DeBruijnWired` — FillM13 wired to FillDeBruijn: Λ ≤ 1/8 unconditional and
  0 ≤ Λ ≤ (θ − ½)²/2 for a zero-free Re s > θ; `WeilCohnElkies` (with `EulerPoisson`, `Regroup`, `HodgeOfDensity`) — magic
  certificates for the Weil form, the Euler-completed kernel (one prime's tower = log p · (1 − Poisson kernel)), the photon kernel
  Π_L reading the pole, the full-level domination step, the Hodge realisation from a density; `NaturalOfMeasure` — the natural
  Hodge structure from a measure (the density version was vacuous); `XiLine`; `JensenClosed` left out (two skeleton sorries off
  the RH path), `GaussBoundary`, `CubicDisc`, `PacketFlip` (the Jensen d = 3 pieces); `WidenEps` — the dilation comparison is an
  ε = 0 knife edge at τ → ∞ and dead at τ = 0 for every constant. Not taken: AllSealed, Doors, L1, MagicAttempt (do not compile).
  What it changes: nothing at the root; every open step is still moving the zero-free boundary θ below 1.
- INTAKE, the rest of the hammer scratch (Tom: "scratch pad is dangerous intake is our layer"; same folder, same namespaces,
  `#print axioms` dropped): nine more pure-trio files that the first pass missed — `WidenTwo` (the n = 2 kernel K₂ = k − prime 2,
  Weil's form at level 3 by Fourier, `widenCore_two_iff`), `WidenTwoQ` (on photon-free level-3 windows ĝ = (τ² + ¼)ĥ: the n = 2 rung
  is the sign of ∫ ĥ²(τ² + ¼)²K₂ over all level-3 h), `WidenTwoTail` (K₂ ≥ 0.02 for τ ≥ 24), `WidenHammer` and `WidenDilate`
  (overlapping copies: the Weil form of a stretched window, the step identity, `arch_drop`, `widen_iff_dilation`), `WidenKernelNoGo`
  (every stretch λ > 1 fails in kernel form, incl. the integer step of widen_core), `StripCS` (autocorrelation ≤ edge-strip mass),
  `ResonanceStrip` (ζ's zeros sit at s = ρ/2 with 0 < Re < ½ for every zero, so squeezing the surface spectrum toward Re s = ½ cannot
  see RH; Casimir ρ(1 − ρ) has positive real part), `GalerkinStep` (Schur/Galerkin: coercive on both parts with a small cross term
  ⇒ nonnegative); two files with open steps marked OPEN in their headers — `JensenClosed` (181 theorems, 178 pure trio, 3 through its
  two skeleton sorries `jensen_hyperbolic_of_rh`, `gorz`, off the RH path) and `WidenCoreHammer` (the widening-core hole, 2 sorries);
  and `uncompiled/` AllSealed, Doors, L1, MagicAttempt (do not compile at the pin; kept as material to read and rebuild).

### 2026-11-05 — the line count (Tom: "Yes, start the count")
- PROVED (intake `intake/raw/plans_2026-11-05/line_count/LineCount.lean`, namespace `RH.LineCount`, pure trio, no sorry), the next
  rung of the line path after Hardy: `N(T)` = zeros of ξ with multiplicity in the box [−1, 2] × [−T, T] (finite by the sealed
  `finite_zeros_rect`), `N₀(T)` = those on Re s = ½. `riemannHypothesis_iff_count : RiemannHypothesis ↔ ∀ T, N₀ T = N T` (both
  directions; through `xi_zero_iff`, Mathlib's nonvanishing on Re ≥ 1 and the sealed `riemann_hypothesis_of_zeta_ne_zero`);
  `N_eq_rectIntegral`: N(T) = (2πi)⁻¹∮ ξ′/ξ when the boundary avoids the zeros (the sealed argument principle);
  `N₀_unbounded`: M ≤ N₀(t_M) along Hardy's zeros (`hardySeq` from the sealed `hardy_xiLine`). What it changes: RH is now one
  count identity with both sides in Lean; the on-line side is only known to be unbounded. Next: Hardy–Littlewood (N₀(T) ≥ cT).
- PROVED (same day, `intake/raw/plans_2026-11-05/line_count/PoissonCount.lean`, pure trio, no sorry; Tom: "Yes, build it",
  after pointing at OpenAI's `KadisonKastler/HardyPoissonProducts.lean`): the on-line count as a Poisson boundary limit.
  The hammer session's `re_logDeriv_xi_poisson` writes Re ξ′/ξ(σ + iτ) as Σ_ρ m_ρ (σ − β)/|s − ρ|², a Cauchy (Poisson) density per
  zero, Mathlib's `cauchyPDFReal`, the kernel OpenAI's Poisson averages use. `integral_re_logDeriv_xi`: on a zero-free segment
  ∫_{−T}^{T} Re ξ′/ξ(σ + iτ) dτ = Σ_ρ m_ρ [arctan((T − γ)/(σ − β)) − arctan((−T − γ)/(σ − β))] (sum/integral swap by the sealed
  divisor-weighted summability); `tendsto_poisson_count` / `tendsto_integral_re_logDeriv_xi`: as σ → ½⁺ this tends to
  π · #{zeros on Re s = ½ with |γ| < T} (with multiplicity, no on-line zero at |γ| = T): on-line bumps collapse to π δ_γ, and each
  off-line pair ρ, 1 − ρ̄ cancels (`reflZ`, `xiDivisor_reflect`); Tannery for the limit, domination C·m_ρ/‖ρ‖². What it changes:
  both counts of `riemannHypothesis_iff_count` are now integrals of ξ′/ξ — N(T) by the argument principle around the box, N₀(T) as
  this boundary limit. Not yet done: the bridge between this count (`xiDivisor`, |γ| < T) and `LineCount.N₀` (analytic order, the
  closed box).
- PROVED (same day, `intake/raw/plans_2026-11-05/line_count/Tie.lean`, pure trio, no sorry; Tom: "Yes, tie them"): the tie.
  `xiDivisor_eq_order` (Mathlib's divisor of ξ = its analytic order), `N₀_eq_tsum` (N₀(T) = Σ_{ρ on the line, |γ| < T} m_ρ when no
  on-line zero sits at ±T), `tendsto_integral_N₀`: ∫_{−T}^{T} Re ξ′/ξ(σ + iτ) dτ → π·N₀(T) as σ → ½⁺, and
  `riemannHypothesis_iff_poisson : RiemannHypothesis ↔ ∀ T > 0 avoiding the on-line heights, that Poisson boundary limit equals
  π·N(T)` (N(T) = every zero in the box, itself (2πi)⁻¹∮ξ′/ξ by `N_eq_rectIntegral`); `exists_good_height`, `N₀_lt_N_of_offline`.
  What it changes: RH is one identity between two integrals of ξ′/ξ — the boundary limit at Re s = ½ and the contour around the box.
- PROVED (same day, `intake/raw/plans_2026-11-05/line_count/Wire.lean`, pure trio, no sorry): the wiring. `boundaryMeasure`
  μ₀ = π Σ_{ρ on the line} m_ρ δ_γ (the limit measure of the Poisson count), `integrable_boundaryMeasure` (ĝ² ∈ L¹(μ₀) for every
  window, unconditionally, from `cosTransform_decay` and the sealed divisor summability), `integral_boundaryMeasure`, and
  `riemannHypothesis_of_weil_eq_onLine`: if W_x(g) = Σ_{ρ on the line} m_ρ ĝ(γ)² for every photon-free window, then RH (through
  `naturalHodge_of_measure` and the sealed `rh_of_natural`). The one open slot is that equation; by the explicit formula it says the
  off-line zeros contribute nothing to the Weil form (normalisation of the explicit formula against `weilForm` not yet in Lean).
- PROVED (same day, `intake/raw/plans_2026-11-05/line_count/EFBridge.lean`, pure trio, no sorry; found by search: the thesis's
  explicit formula on windows, `RH.Thesis.Assembly.explicit_formula_windows_weighted`, proved and compiled at the pin as a private
  helper of the sealed `stability_of_rh` solution): `weilForm_eq_onLine_add_offLine` — for every window W_x(g) = Σ_{ρ on the line}
  m_ρ ĝ(γ)² + Σ_{ρ off the line} m_ρ Re ĝ(ρ)² (with ĝ the window's Mellin transform; on the line ĝ(ρ)² = cosTransform²) — and
  `riemannHypothesis_iff_offLine_zero : RH ↔ the off-line part vanishes on every photon-free window` (← through the boundary measure,
  `naturalHodge_of_measure` and `rh_of_natural`). This puts `Wire`'s slot `hW` in its exact form; it is RH-equivalent, proved both ways.
- PROVED (same file, pure trio, no sorry; Tom: "do it"): how an off-line zero pays. For a window g and ρ = β + iγ, δ = β − ½:
  `mellinWindow_re`/`_im`: ĝ(ρ) = A + iB with A = ∫ g cosh(δt) cos(γt), B = ∫ g sinh(δt) sin(γt) (odd parts vanish by evenness);
  `zeroTransform_re_eq`: each zero pays A² − B²; `offLineSum_eq`: the off-line part is Σ_{off} m_ρ (A² − B²); `abs_sinhPart_le`:
  |B| ≤ sinh(|δ| a) ∫|g| for support |t| ≤ a; `offLine_term_ge`: each off-line payment ≥ −m_ρ sinh²(|δ| a)(∫|g|)². Correction
  recorded: termwise positivity at small support is FALSE (A can vanish at a given γ); small-support positivity is a property of
  the whole sum. What it shows: a zero at distance δ draws at most sinh(|δ| a) from a window of half-width a.
### 2026-11-04 (this repository; compute/receipts/2026-11-04_horn_levinson/)
- POS (`horn_levinson`, branch `exp/horn-levinson`, proposal registered before computing (commit ca5c4644); Tom: "gabriels horn
  buddy..", "Levinson check first"; H96 on H95, Witten arXiv:2611.05051): **the threshold half is a constant of the cusp, and the
  dissolving ladder obeys the Levinson integer law state by state.** On horn_dissolve's (2,3,n) eigenvalues (no new spectra), every
  box state of the Neumann ladder sits where the regularised phase count F₀ = [W_n − W_∞] + M + (R/π)log 2 + (1/π)∫Re ψ(1+ir) is an
  integer, F₀(r_k) = k, i.e. c₀ = ¼(1 − φ(½)) = ½: median c_k = 0.4892 → 0.4985 (n = 96 → 256); first rung c₁ = 0.5000 at n = 192,
  256 and within 0.04 of ½ at every n ≥ 8 (not carried by the slide r₁ → 0); to 2e−4 at r ≤ 6 (n = 256); the deficit at larger r is
  O(1/n²) (n² × deficit ≈ 1.1e3 at n = 96 … 256). With the Γ-only phase the c_k wander by 0.16 SD at every n (ζ′/ζ(1+2ir) needed state
  by state; SD ratio 0.048). No box states in the odd sector (the cusp's would-be zero mode, the constant term, is even). Nothing about
  positivity: `PositivityDescends`, `HornBridge` untouched; the phase is φ on Re s = ½, i.e. ζ on Re = 1.
  **Correction to `horn_dissolve` (post hoc):** its PSL₂(ℤ) list misses the even Maass form r = 24.11235 (found by two of its three
  Hejhal parameter sets, rejected by the consensus rule; it shows in every X_n as a persisting state, 24.1235 at n = 256, limit
  24.112). Restored: mean S_∞ on [2, 30] is +0.002 at c₀ = ½ (+0.252 at ¼), so c₀ = ½ is decided on the PSL₂(ℤ) side as well; RMS D₂₅₆
  on [6, 30] is 0.312 (was 0.585); "all 31 Maass eigenvalues r ≤ 30 persist" reads 32.
- PROVED (same day, `intake/raw/plans_2026-11-05/dimension_collapse/DimensionCollapse.lean`, pure trio, no sorry; Tom: "you're
  not wiring in the dimension collapse"): the sealed lattice ladder as one chain. `rh_iff_e8Lines` (RH ⟺ every E₈-spectrum zero
  in 0 < Re s < 8 on Re s ∈ {1, 7}), `rh_iff_d4Lines` (RH ⟺ the ℤ⁴ lines {1, 3}), `e8Lines_iff_d4Lines`, `d2Lines_iff` (the D = 2
  merge onto Re s = 1 ⟺ RH ∧ GRH(χ₋₄)), `d2Lines_imp_higher` (the collapse to D = 2 gives every rung above it). Each rung is an
  equivalent form of RH; no rung is proved.
- PROVED (same day, `dimension_collapse/CollapseBridge.lean` and `JensenHardyCollapse.lean`, pure trio; Tom: "are you wiring the
  proofs", "we just did the work to set it up with jensen and hardy"): `e8Lines_iff_offLine_zero` and `d4Lines_iff_offLine_zero`
  (each rung ⟺ the off-line part of the explicit formula vanishes on photon-free windows), `offLine_zero_of_d2Lines`;
  `e8Lines_of_jensen`, `d4Lines_of_jensen` (Pólya: hyperbolic Jensen polynomials at every degree give the lines);
  `hardy_e8`, `hardy_d4`, `hardy_d2` (unconditional: Hardy's zeros put zeros of the E₈, ℤ⁴, ℤ² spectra on their lines Re s = 1,
  7 / 1, 3 / 1 beyond every height, through the sealed `mellin_P*reg_eq_zero_iff_zeta`). The collapse, the explicit formula,
  Jensen and Hardy are now one wired picture; the open input is still one statement (any rung's lines).
- PROVED (same day, `dimension_collapse/DimCascade.lean`, pure trio; Tom: "its not the first level", "Yes, write it"): the
  cascade bridge re-indexed in Tom's order. Rungs `k : ℕ` at `d = 8(k + 1)` (E₈, D16⁺, Leech, BW32, …), level 167 at rung 3
  (`d = 32`, `eq167`), not at `first` as in the frozen `CascadeBridge`. `rh_of_dimCascade` (a `DimCascade` gives Mathlib RH
  through the hub), `rung_rank_bound`, `cascade_continues` (with infinite Weil rank at one support the rung dimensions are
  unbounded, so the cascade cannot stop at d = 32, dim 15). Open: constructing the rungs k ≠ 3 as `CascadeLevel`s (the sealed
  E₈ / D16 rungs are Mellin spectra, not photon-Hodge forms) and the linear window maps `U`.
- PROVED (same day, `dimension_collapse/WLevel.lean`, pure trio; Tom: "Generalise the level"): `WLevel`, the weight-`k`
  cascade level (any level `N ≥ 1`, Hecke primes `p ∤ N`, photon eigenvalue `σ_{k−1}(p) = 1 + p^{k−1}`); every frozen
  `CascadeLevel` is a weight-2 `WLevel` (`CascadeLevel.toW`, `level167W`). **`e8Rung`: the E₈ rung built** (weight 4, level 1,
  `B = U ⊕ E₈(−1)`, photon `e + f`, `B(H,H) = 2`, Hodge hypothesis = the sealed `lattice_hodgeHyp`, signature (1, 9)).
  `WCascade` (E₈ at rung 0, 167 at rung 3), `rh_of_wCascade`, `wRung_rank_bound`. Straight: the E₈ Hecke datum is the scalar
  `σ₃(p)·id` (class number one), no constraint on `B`; the window side keeps the weight-2 `heckeW`, so `U_T` at the E₈ rung
  pairs weight 2 with σ₃, unsettled. Open: rungs 1, 2 (D16⁺, Leech) and the window maps `U`.
- PROVED (same day, `WLevel.lean`, pure trio; Tom: "D16⁺ rung"): **`d16Rung` built** (weight 8, level 1, `U ⊕ (E₈ ⊕ E₈)(−1)`,
  dim 18 = the real form of `U ⊕ D16⁺(−1)`, Hodge hypothesis `B16_hodge` from the sealed `lattice_hodgeHyp` + `e8_posDef`);
  `e8_to_d16` (`x ↦ (x, 0)`: photon-preserving Fricke-compatible isometry, the rung 0 → 1 map); `WCascade.eqD16`.
  NEGATIVE (same file): `weight_eq_of_hecke` — Hecke compatibility on a shared prime forces equal weights; so
  `e8_d16_not_hecke` (σ₃(2) = 9 ≠ 129 = σ₇(2)) and `e8_level167_not_hecke` (weight 4 vs 2): with unnormalised Hecke
  eigenvalues `e_T` fails between rungs of different weight. Open: Leech rung, the Hecke weight normalisation, `U`.
- CORRECTION (2026-11-06; Tom: "all brandt wt 2 is photon", "I thought we already had this"): the weight-`k` `WLevel` route
  above was a wrong turn. Every Brandt level is weight 2 with photon eigenvalue `ℓ + 1` (sealed `BrandtTower.T_photon`), the
  frozen `CascadeLevel`'s law; the lattice weights 4, 8 are theta weights, not Hecke levels of the cascade. The Brandt levels
  of the chain 23 → 67 → 107 → 167 were already built and proved in `fill/FillM8.lean` (58 primes, `tower_levels`, re-compiled
  2026-11-06 on the pin: 0 errors, pure trio; its 23 and 67 data are isomorphic to `RHClose/GoldenLevels23_67.lean`'s).
  Fricke dimensions `(n₊, n₋)` along the chain: (3,0) → (4,2) → (8,2) → (13,2), monotone (`m8_levels.json`).
- PROVED (2026-11-06, `fill/FillM8.lean` Part 3, pure trio; Tom: "Yes, build it"): `CascadeLevel.rescale` (photon `H := c • H`,
  every field and `HodgeHyp` kept), `BrandtCert.normLevel` (`c = 166/(q − 1)`), `normLevel_photon_sq` (`B(H, H) = 83²` at every
  level, the sealed `level167` value), `chain_photon_sq` (N23, N67, N107, N167). NOTES_M8 §4 item 1 done; items 3–5 open.
- PROVED (2026-11-06, `fill/FillM8.lean` Part 4, pure trio; Tom: "Yes, 23 → 67 map"): **`map23_67`, the first transition
  map of the Brandt tower.** A linear `e : ℝ³ → ℝ⁶` from `N23` to `N67` with `e_B` (isometry of the Hodge forms), `e_H`
  (photon to photon), `e_F` (Fricke), `e_T` (`T₂`). Mechanism: `T₂`-spectrum at 23 = `{3, φ⁻¹, −φ}` (photon + golden pair
  `x² + x − 1`), both golden eigenvalues at 67 with Fricke-even eigenvectors; `e` maps eigenlines to eigenlines scaled by
  `α = (1, √(5/2 + √5), √(5/2 − √5))` (not in `ℚ(√5)`). Generic lemmas `emb`, `emb_isom`, `emb_comm`, `emb_basis`. Corrects
  NOTES_M8 §4 item 3 ("e_T fails between prime levels"): false at 23 → 67. Proof hints: `fill/map23_67_certs.sage`.
  Open: 67 → 107 (is 67's spectrum {3, 2, φ⁻¹, −φ, (−3 ± √5)/2} inside 107's?), 107 → 167, and `U`.
- NEG (2026-11-06; Tom: "Yes, check 67 → 107"; Sage on `m8_levels.json`, exact): **67 → 107 does not exist**: `T₂` at 67 has
  eigenvalue 2 and the pair `(−3 ± √5)/2`, absent at 107, and the golden pair is Fricke-even at {23, 67, 199}, Fricke-odd
  at {107, 167, 191, 251}. Over all 58 FillM8 levels (each `(T₂-factor, Fricke-sign)` block of `q` must occur in `q'`):
  only `23 → 67`, `23 → 199` (and the trivial level 13) join; nothing leaves 67, 107, 167, 199. Distinct prime levels do not
  form a Hecke-compatible tower.
- PROVED (2026-11-06, `fill/FillM8.lean` Part 5, pure trio; Tom: "Levels 167·N", "Yes, 167·3"): **the first rung of the
  167·N tower.** `gen_501.sage` + `l501.json`: level-3 Eichler level in the 167 algebra, 56 classes `(E, C₃)` (charpoly =
  Sage `BrandtModule(167, 3)`; its `T₂` spectrum contains level 167's: golden pair and degree-12 block twice, photon once).
  `good501`, `fib501` (fibre masses `4·m`), `hecke501`, `fr501` by `decide +kernel`; `formC_pull` (index `ψ`: `J` part `ψ²`,
  `Lap` part `ψ`), `toCascadeLevelC` (`c J − Lap`, `HodgeHyp` for every `c > 0`), `N501` (form `¼ J − Lap`, photon `½ m`),
  **`map167_501`**: `e = ½ · pull` along `(E, C) ↦ E` is an isometry from FillM8's level 167 to `N501`, photon to photon,
  Fricke- and `T₂`-equivariant. Open: `N = 5, 7, …`, maps `167·N → 167·NM` and `e_comp`, a directed `CascadeBridge`
  family, the photon norm against the sealed `level167` (`first_eq`), and `U`.
- PROVED (2026-11-06, `fill/FillM8.lean` Part 6, pure trio; Tom: "Yes, 167·5"): **the rung `167·5` and the tower
  convention.** Every rung `167·N` (index `ψ` over 167) carries `ψ⁻² J − ψ⁻¹ Lap` with photon `m_N` (norm `83²` at every
  rung) and every map is the plain pullback (rational; composes because the indices multiply). `CascadeLevel.scaleForm`,
  `towerLevel`, `towerLevel_transition` (generic, from kernel-decided integer facts). `gen_167N.sage` + `l167x5.json`:
  84 classes `(E, C₅)`, charpoly = Sage `BrandtModule(167, 5)` (level 167's spectrum twice as old forms, photon once).
  `good835`, `fib835` (`6·m`), `hecke835`, `fr835`; **`map167_835`**, and `map167_501T`. Open: the maps `167·N → 167·NM`
  (needs level `167·15`, both degeneracy maps) and `e_comp`, the directed `CascadeBridge` family, `first_eq`, and `U`.
- CORRECTION (2026-11-06; Tom: "putting a certificate in lean is not proving it in lean"): FillM8 Parts 5–6 (levels
  `167·3`, `167·5`, `map167_501`, `map167_501T`, `map167_835`) and the 58 levels are kernel-checked CERTIFICATES of Sage
  data, not proofs that the integers are the Brandt modules nor that degeneracy maps are Hecke-compatible in general.
  Proved in general (no data): `formC_pull`, `pull_hecke`, `pull_fricke`, `toCascadeLevelC`, `scaleForm`, `map23_67`'s
  eigenline construction. The level-15 run (`gen_167x15.sage`, uncommitted) failed: level 5 recomputed in that run does
  not reproduce `l167x5.json`'s T₂; cause not found (not the field modulus, checked).
- PROVED (2026-11-06, `intake/raw/plans_2026-11-06/flt_laws/HeckeForget.lean`, pure trio; Tom: "Yes, prove them", "are
  you using the FLT"): **`heckeIncidence_forget`**, on FLT's own `ClassSet` / `HeckeIncidence` (what `heckeKernel`
  counts): for the forgetful map `ClassSet U' → ClassSet U` and Hecke sets `S' ⊆ S`, under the coset hypotheses `hsep`,
  `hsurj`, the level-`U` Hecke count is the fibre sum of the level-`U'` counts. Pure double-coset counting, no data.
  Open: `hsub`, `hsep`, `hsurj` for `primeHeckeSet` of the Eichler and maximal orders at `ℓ ∤ N` (local adelic, the
  content of FLT's hypothesis `ClassSetHeckeLaws`), and the fibre-mass formula with `classWeight`.
- PROVED (2026-11-06, `intake/raw/plans_2026-11-06/flt_laws/FibreMass.lean`, pure trio; Tom: "Fibre masses"): **the
  fibre-mass formula, in general.** For `Γ`, `U' ≤ U` in any group `G` (FLT's `ClassSet U` is `DoubleCoset.Quotient Γ U`,
  `Γ` the diagonal units), over the class of `x` the level-`U'` classes are the orbits of `Hx = Γ ∩ x U x⁻¹` on `U / U'`
  (`toFibre`, `toFibre_orbit`, `toFibre_inj`, `toFibre_surj`), the stabiliser of `[u]` has the size of
  `Γ ∩ (xu) U' (xu)⁻¹` (`card_stab`), and **`fibre_mass`**: `Σ_{classes above [x]} 1/|Γ ∩ g U' g⁻¹| = [U : U']/|Γ ∩ x U x⁻¹|`
  (`sum_inv_card_stabilizer`, the mass formula of a finite action). No data. Open: `|Γ ∩ x U x⁻¹| / 2 = classWeight`
  (FLT's units of the conjugated order) and the Hecke coset hypotheses at `ℓ ∤ N`, both via the local box splitting.
- PROVED (2026-11-06, `flt_laws/CosetConditions.lean`, pure trio; Tom: "Yes, coset conditions"): **hsub**,
  `primeHeckeSet_subset`: for an Eichler order `Λ' ≤ R` with `N R ⊆ Λ'` and no place above both `ℓ` and `N`, FLT's
  `primeHeckeSet Λ' ℓ ⊆ primeHeckeSet R ℓ`. Through the sealed (vendored FLT) box splitting
  `Submodule.mem_finiteAdeleBox_iff_forall_finiteAdeleEvalAt_mem_localBox` (pure trio; the box splitting was already
  proved). Open: `hsep` (local stabiliser from global) and `hsurj` (an idele with prescribed local components).
- PROVED (same day, `flt_laws/CosetConditions.lean`, pure trio): **the Hecke law for FLT's forgetful map at `ℓ ∤ N`,
  `heckeIncidence_forget_eichler`**, on FLT's own `ClassSet`, `HeckeIncidence`, `primeHeckeSet`, `finiteIdeleStabilizer`:
  for an Eichler order `Λ' ≤ R` (`1 ∈ Λ'`, both closed under products, f.g., `Λ'` spanning, `N R ⊆ Λ'`, no place above both
  `ℓ` and `N`), the level-`R` Hecke count is the fibre sum of the level-`Λ'` counts. All three coset conditions proved:
  `primeHeckeSet_subset` (hsub), `primeHeckeSet_sep` (hsep), `primeHeckeSet_surj` (hsurj), plus `stabilizer_le`; tools
  `singleAdele`, `indAdele`, `adjUnit`, `localBox_mul_of_mem_stabilizer`. No data, no certificates. Open for the tower:
  `|Γ ∩ xUx⁻¹| / 2 = classWeight` (to match `fibre_mass` with FLT's weights), FLT's `ClassSetHeckeLaws` as stated
  (its `jointDelta` form), and `U`.
- PROVED (same day, `flt_laws/ClassWeight.lean`, pure trio; Tom: "Yes, classWeight"): **`classWeight_eq`**: FLT's
  `classWeight U Λ x = |Γ ∩ x.out U x.out⁻¹| / 2` for an order `Λ` (`card_stab_eq_units`: the stabiliser of `fibre_mass`
  is the unit group of the conjugated order `conjByFiniteIdele Λ g`, via the diagonal). With `fibre_mass` and
  `heckeIncidence_forget_eichler`, the fibre masses and the Hecke law of the degeneracy maps are proved on FLT's objects.
  Open for the `167·N` tower: FLT's `ClassSetHeckeLaws` in its own `jointDelta` form, an Eichler order of each level `N`
  in the 167 algebra (existence, `Fintype` of its class set), and the window map `U`.
- PROVED (same day, `flt_laws/Order167.lean`, pure trio; Tom: "go for it"): **`isOrder_O`**: `O = ℤ⟨1, i, (1 + j)/2,
  (i + k)/2⟩` is an order (FLT's `IsOrder`) in the definite `ℍ[ℚ, −1, −167]`; the 16 basis products kernel-checked
  (coefficients from Sage). Sage only: disc `O` = 167 (maximal). First step to a `Bridge167` instance
  (`Def_RH_Thesis_Bridge167`, the sealed "unproved bridge"); `Order167FromHurwitz.lean` (intake) is a placeholder
  (`inMaximalOrder := True`, `by sage`), not used. Open: `IsMaximalOrder O`, `IsDefiniteRamifiedExactlyAt (−1) (−167) 167`,
  class set `≃ Fin 15`, `T₂ = brandt167`. Same day: `coords_of_integral` (the arithmetic half of maximality: integral traces and
  norms of `x`, `x + e₂` force `x ∈ O`; via `dvd_of_sq_add_sq`, −1 not a square mod 167), pure trio. Mathlib has no Hilbert
  symbol (source grep at the pin: 0 matches); ramification will go through the norm form directly.
- PROVED (same day, `flt_laws/Order167.lean`, pure trio; Tom: "Yes, finish it"): **`isMaximalOrder_O`**: `ℤ⟨1, i,
  (1 + j)/2, (i + k)/2⟩` is a maximal order of `ℍ[ℚ, −1, −167]` (FLT's `IsMaximalOrder`), and `isEichlerOrder_O`
  (`IsEichlerOrder O 1`, the `hS` field of `Bridge167`). Via `trd_nrd_int` (integral ⟹ integral trace and norm),
  `isIntegral_of_isOrder`, `coords_of_integral`. Open for `Bridge167`: `hdef` (ramified exactly at 167), `e` (class set
  `≃ Fin 15`), `hT2` (`T₂ = brandt167`).
- CORRECTION + PROVED (same day; Tom: "none of this is already proved…?", "Yes, use Lam1 41"): the order was already
  sealed: `RH.Thesis.Ricci.CMOrders.Lam1 41` (`BB 41 = ℍ[ℚ, −1, −(4·41+3)] = ℍ[ℚ, −1, −167]`, basis `1, i, (1+j)/2,
  (i+k)/2`) with `isOrder_Lam1`; `isOrder_O` duplicated it. Maximality was not proved anywhere (searched Theorems, Vendor,
  intake; FLT takes `IsMaximalOrder` as a hypothesis). Now **`isMaximalOrder_Lam1_41`**, `isEichlerOrder_Lam1_41` (the
  `hS` field of `Bridge167` on the sealed Ricci-strand order), pure trio.
- PROVED (same day, `flt_laws/MaximalLam1.lean`, pure trio; Tom: "Generalise to all p"): **`isMaximalOrder_Lam1`**: the
  sealed `Lam1 m ⊂ BB m = ℍ[ℚ, −1, −(4m+3)]` is a maximal order for every `m` with `p = 4m + 3` prime
  (`isEichlerOrder_Lam1`; `isMaximalOrder_Lam1_41` for `p = 167` supersedes the transport in `Order167.lean`). Covers the
  FillM8 Brandt levels `p ≡ 3 (mod 4)` (23, 67, 107, 167, 191, 199, 251, …).

### 2026-11-07 — the n = 2 rung certificate search (Tom: "no go try and solve RH now you are ready")
- NEG (`rung_two_magic`, receipt `compute/receipts/2026-11-07_rung_two_magic/`, proposal registered before computing
  (commit 09bc9c87)): an LP search for a `RungMagic 2` certificate, `K₂ + Σ dⱼ cos(τsⱼ) + c·photonK(log 3) ≥ ε` on τ > 0
  with every sⱼ ≥ log 3 (`widen_core_of_rungMagic`), finds no ε > 0: ε = −0.383, −0.281, −0.228 at T = 40, 60, 80 (fine
  grid agrees to 1e−5), and the prime-2 × 1.01 control is the same to 1.3 %. Reading (post hoc): the ℓ¹ tail constraint
  is active at every size, so a finite, non-decaying cosine sum is capped by k(T)'s log growth (Σ|dⱼ| = 1.11 → 1.73); the
  negative is about this formulation, not the rung (duality ceiling λ(3) = 9.451e−4). Next: a decaying cosine density
  (`WeilMagicD`, `pfLevel_of_magicD`), or constraints carried to much larger T, each registered first.
- NEG (`golden_split`, receipt `compute/receipts/2026-11-07_golden_split/`, proposal registered before computing (commit
  a63b4880); Tom: "if the prime has golden frequency its like alpha the hum of the the lattice where when you're off.. mass"): on
  even photon-free windows the golden Weil form of `ζ · L(χ₅)` (intake `zq_switch/GoldenRH.lean`) has minimum `m(x)` falling
  `3.2–3.4×` per level from 10 to 21 (`m(21) = 1.1e−8`, still positive); the split primes 11 and 19 do not stand out: the drop
  `r(11) = 2.91` is below its neighbours' `3.42`, `r(19) = 3.33` equals its neighbours' `3.35` (registered threshold `1.5×`). The
  gap's fall is not driven by single primes at these levels.

### 2026-11-07 — the Brandt joins, recomputed (Tom: "Brandt tower joins", "Also Lean intake")
- CORRECTION (to the join list in the NEG of 2026-11-06 on `67 → 107`; exact, from the FillM8 integer data; computed by
  `scripts/brandtview.py`, shown in `dag/viewer/brandt.html`): under the same criterion (each `(T₂-factor, Fricke-sign)` block
  of `q` occurs in `q′`, decided by exact division of the Fricke-sector characteristic polynomials of `T₂`), the joins among
  the 58 levels besides level 13 are `17 → 113`, `19 → 37`, `23 → 67`, `23 → 199`, `31 → 211`, not only the two recorded.
  The three added move `λ = −1`, `λ = 0` and `x² − x − 1`, all Fricke-even. Kernel-checked in intake
  `intake/raw/plans_2026-11-07/brandt_joins/Joins.lean` (9 theorems, `decide +kernel`, at most `[propext, Classical.choice,
  Quot.sound]`): at 17, 19, 31 the data's Fricke involution is the identity and `B₂` satisfies `(B − 3)(B + 1) = 0`,
  `(B − 3)B = 0`, `(B − 3)(B² − B − 1) = 0`; at 113, 37, 211 explicit nonzero, Fricke-even, photon-orthogonal integer vectors
  are sent to their negative by `B₂`, killed by `B₂`, and killed by `B₂² − B₂ − 1`. Unchanged and recomputed the same: nothing
  leaves 67, 107, 167 or 199; the golden pair `x² + x − 1` is Fricke-even at {23, 67, 199} and Fricke-odd at
  {107, 167, 191, 251}.
- Reading (not proved here): every join starts at a level whose Fricke involution fixes every class, and in the data these
  levels are exactly 11, 13, 17, 19, 23, 29, 31, 41, 47, 59, 71, Ogg's supersingular primes (every supersingular `j` in
  `𝔽_p`, genus `X₀(p)⁺ = 0`; classical). The sources have 2–3 classes and nothing Fricke-odd to match, so this is likely a
  small-level effect. The joins use `T₂` alone: with every Hecke operator, maps between the new parts of distinct prime levels
  cannot exist (strong multiplicity one), so `map23_67` and these are `T₂`-only coincidences; a bridge that needs primes
  beyond 2 cannot run through prime-level joins, which the 167·N degeneracy maps (`map167_501`, `map167_835`) avoid.

### 2026-11-08 — the window tower's realisation field, as formalised (Tom: "what else I mean something not obvious", "WHY ARE YOU SOO quick to put a negative in", "how do you know there isn't another parameter that is changed")
- FIX (the formalisation, not the route; intake `intake/raw/plans_2026-11-08/loogle_connections/WindowTowerRefuted.lean`, 13
  theorems, `[propext, Classical.choice, Quot.sound]`, compiled in place and with `lake env lean`): the frozen
  `RH.NaturalHodgeWiring.windowRealisation_tower` cannot be closed as stated (`not_windowRealisation_tower`). The one field that
  fails is `weil_eq` with `v x : (ℝ → ℝ) →ₗ[ℝ] (Fin (B x).H → ℂ)` on every photon-free window of level `x`: at `x = 2` a rank
  count on `2H + 2` mirrored bumps gives a nonzero photon-free window with `v 2 g = 0`, and `weilForm_pos_le_two` (the sealed
  base certificate of `RH.Stitch.B2.photonFree_le_two` read with its constant `2617545074263/256000000000`) makes the form
  positive there. Not touched: a tower that realises the form on finite-dimensional visible subspaces of windows exhausting
  each level (the shape of `CascadeBridge.vis`), or one whose Brandt size depends on more than `x`; the Hecke, Fricke and `ι`
  fields are not used. The natural-Hodge idea is open; its Lean input needs that parameter changed.

### 2026-11-08 — h⁰ on the prime circles (Tom: "does it connect new math or open anything up", "Yes, test it")
- NEG (narrow, as registered; question and verdict rule committed before the Lean in `2f4929ad`, `intake/raw/plans_2026-11-08/jacobian_specZ/NOTES.md`;
  intake `ThetaOrbits.lean`, 16 theorems, `[propext, Classical.choice, Quot.sound]`): van der Geer–Schoof `h⁰` (sealed
  `h0Ar`, `arakelov_rr`) does not extend from the generic fibre `cℤ` of Connes–Consani's Picard monoid
  (`literature/papers/connes2026jacobianspecz.md`) to the prime circles `cℤ[1/p]` with anything new.
  - The theta sum over `cℤ[1/p]` is not summable.
  - Its exhausting chain `(c/p^k)ℤ` has `h⁰ = h0Ar(−log c + k log p)`, and Riemann–Roch along the chain is `arakelov_rr`; the dual
    side tends to `h⁰({0}) = 0`.
  - The renormalised limit moves by `log p` under `c ↦ pc`.

  So on `C_p`, `h⁰` is `h0Ar` plus the period `log p`, and the Riemann–Roch door does not reach the prime comb this way. Not
  touched:
  - adelic theta sums with `p`-adic coset data (the character side);
  - shift-invariant functionals of the chain, such as `Σ_j h0Ar(−|d + j log p|)`, a function on `C_p` whose Fourier modes sit on
    the Euler factor's poles `2πn/log p`;
  - `𝕊`-algebra Riemann–Roch;
  - any other `h¹`.
  Caveat (same-day review, `jacobian_specZ/NOTES.md` § Review): checks (a)–(d) were expected before the run, so this closes
  only the plain extension. It is not evidence against the untested variants listed above.

### 2026-11-08 — the ℚ(i) route: ladder and transfer (Tom: "we shoul dhave multiple paths otherwise we get tunnel vission", "Dedekind ζ(ℚ(i)) route", "Yes, test transfer")
- TEST (`dedekind_gaussian_ladder`, receipt `compute/receipts/2026-11-08_dedekind_gaussian_ladder/`, registered in `c3e455a2`; intake
  `intake/raw/plans_2026-11-08/dedekind_gaussian/`, not in the DAG): the pole-free Weil form of `ζ_{ℚ(i)} = ζ · L(·, χ₋₄)` at levels 3 … 12.
  Minima `λK = 1.51, 1.44, 1.18, 0.37, 0.092, 0.022, 5.5e−3, 1.8e−3, 6.5e−4, 1.7e−4` against `ζ`'s `9.5e−4, 9.9e−8, 3.1e−12, …, 1.2e−46`.
  VERDICT inconclusive by the registered rule, which gated on `ζ`'s own `λ(x)` converging (it does only at level 3). Lean: the kernel identity
  `k_χ − k = π sech(πτ) + log 4` (`archKernelChi_sub_archKernel`) from the repo's `archOdd`, the reflection method of the sealed
  `digamma_one_quarter_sub_three_quarters`, and the vendored `Zeta23.digamma_conj`.
- NEG (narrow, as registered; `dedekind_transfer`, receipt `compute/receipts/2026-11-08_dedekind_transfer/`, registered in `0b177a27`):
  `widen_budget`'s K2 (projection monotonicity) is refuted for the `ℚ(i)` form at every step `n = 2 … 11`. K3 (gap absorption) **holds at
  steps 2, 3, 4** (margins 1.13, 0.65, 0.35; refuted for `ζ` at every step) and is refuted from step 5, the first split prime (`5` enters with
  weight 2, `E_new = −0.71`), through 11. Controls: `ζ` reproduction of `widen_budget` exact, residuals 8.7e−100. This is about these two
  inequalities on the even Legendre basis only, not about other transfer arguments or the `ℚ(i)` route.

### 2026-11-08 — the magic function's transport without the taper (Tom: "run it")
- NEG (as registered, for the selection-rule reading only; `magic_transport_untapered`, receipt
  `compute/receipts/2026-11-08_magic_transport_untapered/`, registered in `6a4366fc`): thesis script 160's transport of the dim-8 magic
  function g into level-x windows, rerun with g on 0 < u < 2 from the port's proved continuation (`aRadial_eq_another_integral_main`,
  `bRadial_eq_another_integral_main`) in place of the u < 2 taper. Gates pass: continuation = Laplace route to 2.3e−29 on u > 2,
  g(10⁻⁴) = 0.99973, zeros at u = 4, 6, continuous across u = 2; the control reproduces 160 (W 0.639 / 0.185, overlap 7.4e−5 / 2.7e−3).
  Untapered, the image's overlap with the certified minimiser is **0.995 (x = 5) and 0.988 (x = 13)**, not ≈ 0: the selection rule S is
  refuted and 160's near-orthogonality was the taper. Reported alongside: W = 0.0076 / 0.0031 (> 0) against λ_min = 4.8e−13 / 1.3e−18 in
  this six-mode basis; capture 0.999 / 0.997; overlap with m0 0.71 / 0.53; 160's P-160b criterion (overlap with v above every single
  mode, 0.909 / 0.760) now holds at both levels. Caveat: v is mostly the k = 1 mode, so part of the overlap is any k = 1-led even profile;
  six modes only. Nothing frozen.

### 2026-11-10 — coupled prime ferromagnets do not converge to ξ (Tom: "and ruelle", "Yes, test it")
- NEG (proved, `intake/raw/plans_2026-11-10/coupled_nogo/CoupledNoGo.lean`, standard axioms, not in the DAG): the question the Ruelle
  notes left open (`plans_2026-11-01/ruelle/CONNECTIONS.md` §(b′): do coupled stages escape `stages_not_tendsto_xi`?) has a negative
  answer. For `β ≥ 0` and `J ≥ 0` every Ising weight `exp(−2β cut(S))` is at most 1, so `‖isingZ n J β z‖ ≤ ∏(1 + ‖z_i‖)`
  (`norm_isingZ_le`); with distinct natural bases `≥ 2` the prime fugacities are at most `1/m³` on `σ ≥ 4`, so every coupled stage is
  bounded there by `exp(∑ 1/m³)` (`norm_primonZ_le`), while ξ is unbounded on the even integers. Hence
  `coupled_primon_stages_not_tendsto_xi`: no sequence of coupled prime ferromagnets converges to ξ locally uniformly on `Re s > 1/2`.
  Settled by a proof, not the registered Sage run first proposed. Not touched: the normalized t-plane form
  (`rh_of_leeYang_ising_approximants`, free constants `c_k`, real frequencies `ω`), where the free normalisation removes the bound;
  that is the Lee–Yang route's remaining input (`XiIsLeeYangLimit`).

### 2026-11-10 — the inverse Lee–Yang problem at scales tied to the zeros (Tom: "Yes, test it"; receipt `compute/receipts/2026-11-10_leeyang_tied_scale`)
- INCONCLUSIVE by the registered rule (stopped during `M = 7`). For `M = 1 … 6` every `∏_{j ≤ M} (z² − 2cos(σγ_j) z + 1)`, with all zeta
  zeros `γ_j ≤ π/σ` placed on the circle, is the diagonal partition function of a ferromagnet on `2M` sites to round-off (`J ≥ 0`,
  residual ≤ 9e−16); the error to `Ξ/Ξ(0)` on `|t| ≤ 10` falls 0.725 → 0.502. So the normalised Lee–Yang input `XiIsLeeYangLimit`
  looks RH-equivalent along this construction, not stronger; the construction uses the zeros and is not a route to proving RH. The
  smallest coupling falls to ~1e−14 by `M = 5`.

### 2026-11-12 — the fixed Born witness against the Weil form (Tom: "you should fix it", "Register the run"; receipt `compute/receipts/2026-11-12_born_exact`)
- NEG by the registered rule (every control passes; 307b reproduced to 1e−4). The thesis's Born witness counted the photon at
  Satake angle 0 (`arccos` clamps `cosh(½ log q) > 1`), the whole `2ĝ(0)²` floor of `born_floor`; `RH.BornPhoton`
  (`plans_2026-11-12/born_photon/`, standard axioms) puts it at its exact angle, where its term is `2M₀²`, the Weil form's pole
  term (`≈ 1e−26` on the pole-free windows `g = h/4 − h''`). With the photon fixed, the witness still does not approach the Weil
  form: over Brandt levels 101 … 3001 (dimension 9 … 250) both the fixed witness `B_exact` (angles `arccos(t/(2√2))/log 2`) and
  the periodised one grow in proportion to the dimension (`B/dim` level-independent: Sato–Tate), passing through `W` without
  converging (`x = 2`: `B_exact/W = 1.06` at 2003, `1.57` at 3001; `x = 11`: 115 … 230 at the top three levels). Post hoc (not
  registered): no single normalisation fits all windows, since `W/(B_exact/dim)` runs from about 160 (`x = 2`) to 1.1 (`x = 11`).
  So a Born witness built from Hecke-2 eigenvalues at one prime measures their Sato–Tate average, not the Weil form; the photon
  fix removes the floor but not this. Corrected 2026-11-12: the level-independent law at `p = 2` is Serre's `μ₂`, not
  Sato–Tate (`breathing_ladder_2` Part B: `D_PL(2) = 0.007`, `D_ST(2) = 0.096`); the growth and the verdict stand.

### 2026-11-12 — the breathing ladder (Tom: "its folding and unfolding.. but the primes never fold", "it jumps to the next after 12", "the first few primes are tough", "write it down in detail chase it"; receipts `compute/receipts/2026-11-12_breathing_ladder`, `…_breathing_ladder_2`)
- First run INCONCLUSIVE by the registered rule (one control: transform zeros at `J = 48` against `J = 64` off by 0.013 against
  0.01 at rung 2, `x = 12`, rank 3, `τ ≈ 31.4`: precision at the top of the basis).
- Second run, Part A NEG by the registered rule (every control passes; `J = 64` against `J = 80` to 3.2e−3 in `λ`, 4.9e−3 in the
  zeros). On rung 2 (`ℚ(i)`, photon-free Weil form, `x = 2 … 20`): R3 holds, the margin does not fall faster across the split prime
  13 (`S(12,13) = −1.94`, `S(13,14) = −1.61`); H1 fails, 1 of 14 avoided crossings hands a locked zero between ranks (`x = 2.55`,
  ζ's 32.94, rank 3 → 4), and the only two swaps are the first run's (`x ≈ 2.53, 2.93`). H2 holds: every ζ zero below 40 has a
  persistent lock (≥ 9 consecutive levels within 0.05). Post hoc (not registered): the ground state's locks that last to `x = 20`
  are, in order of onset, the zeros of `ζ_{ℚ(i)} = ζ · L(·, χ₋₄)` below 19 in increasing order (6.02, 10.24, 12.99, 14.13, 16.34,
  18.29 from `x = 7.13, 8.58, 12.68, 13.53, 13.73, 13.95`), none released; rung 1 does the same with ζ's 14.13, 21.02, 25.01, 30.42
  from `x = 2.84, 3.19, 3.44, 3.90`. The steepest fall of `log λ₁` (`−2.07` at `x = 12.55`) comes just before the lock of 12.99, not
  after a prime enters (11 is inert and carries weight 0, so nothing enters on `(9, 13)`). The breathing reading's two specific
  claims, exchange at crossings and a jump at 13, are not seen; what is seen is the ground state taking the Dedekind zeros one by
  one, the ground-state behaviour already known on rung 1 (Connes–Consani–Moscovici; `2026-10-30_ground_state`), now seen on
  `ℚ(i)`; it is a reading of the zeros, not a constraint on them.
- Part B POS by the registered rule (C6, C7 pass), and known: on Brandt modules of levels 2003, 3001, 4001, 5003 the Hecke angles
  at `p = 2 … 13` (1,166 each) are nearer Serre's `p`-adic Plancherel measure than Sato–Tate at every `p` (`D_PL` 0.007 … 0.012
  against `D_ST` 0.096, 0.069, 0.042, 0.034, 0.027, 0.022). That is Serre's equidistribution theorem (1997) at finite level: the
  small primes' measure differs from Sato–Tate by `O(1/p)`. It confirms the "not smoothed out" reading as known mathematics and
  adds nothing on RH.

### 2026-11-12 — the band of the prolate harmonics (Tom: "you are seeing shells and harmonics", "Register the Sage test"; receipt `compute/receipts/2026-11-12_prolate_harmonics`)
- NEG by the registered rule (every control passes): the band is not the gap below the first zero. On `door_ground_states`'s stored
  states (the door's form, `ζ` on `[1.5, 4]`, `ℚ(i)` on `[2, 20]`), the prolate band that fits the ground state best, scanned over
  `[0.80, 1.50] γ₁` on one fixed range, is within 5% of `γ₁` at only 23% (`ζ`) and 12% (`ℚ(i)`) of the levels with `aγ₁ ≥ 4`, and off
  by more than 20% at 16% and 48% (RP2). It drifts upward with the level: `ζ` from `0.85 γ₁` (`x = 1.76`) to `1.25 γ₁` (`x = 3.96`),
  `ℚ(i)` from `0.80 γ₁` (`x = 3.8`) to `1.35 γ₁` (`x = 19.8`). Post hoc: both ends approach the midpoint of the first two zeros,
  `(γ₁ + γ₂)/2` = `1.244 γ₁` (`ζ`), `1.351 γ₁` (`ℚ(i)`). What holds: the prolate shape. At the band `γ₁` the first two states correlate
  `≥ 0.98` with `S₀`, `S₁` at every level (minimum 0.9941, 0.9887), the third at every `ζ` level and 74% of `ℚ(i)`'s (the misses at
  `x < 8`, some where the parity order is `eooe`). The correlation surface is flat (median 0.99938 at `γ₁` against 0.99999 at the best
  band on `ζ`), so the band is set by small differences. Beside the prolate leakage `1 − λ₀(aγ₁)` the margin is far smaller and falls
  faster (`ℚ(i)`: `7.6·10⁻⁸` against `1.7·10⁻⁵` at level 10, `2.9·10⁻¹⁴` against `3.0·10⁻⁷` at 20).

### 2026-11-12 — no level-6 certificate for `ℚ(i)` in the level-5 shapes (Tom: "wire all of them"; receipt `compute/receipts/2026-11-12_qi_six_magicW`)
- INCONCLUSIVE by the registered rule (every control passes; 143 of 144 LPs solved, all with negative margin; the 144th ended with HiGHS
  status 15). The level-6 kernel is `K₆ = K₅ − (4 log 5/√5) cos(τ log 5)`; `K₆ < 0` on `[27.08, 27.51]` (minimum −0.2155 at 27.294, where the
  three low cosines align near `6π/log 2`), and every solved LP binds there: the weight `(τ² + ¼)² ≈ 5.6·10⁵` damps the weighted cosines,
  so even `Σ|d| ≈ 1.4·10⁵` lifts the dip only to −0.144 (level-5 shape) or −0.082 (with unweighted far cosines, `Σ|e| ≤ 0.25`, at the
  cap). The form itself is positive (measured `λK(6) = 0.366`); the obstruction is the certificate shape. Leads, not run: a larger
  unweighted budget, several photons `Π_L`, `L ≥ log 6` (each reads zero on pole-free windows).

### 2026-11-12 — no Sturm–Liouville (prolate) commutation for the door's form (Tom: "Commutator test"; receipt `compute/receipts/2026-11-12_sturm_commutator`)
- NEG on three registered parts, C inconclusive (every control passes; one registered amendment before any computation, adding
  the gain criterion G because the original 0.1 threshold could not separate commuting from non-commuting operators). S: the door's
  form commutes with the best prolate operator `P_c` no better than the same form with its primes scrambled (ratio median 0.96–1.01;
  on `ℚ(i)`'s even sector no better than scrambled at 55% of levels). G: the prolate term removes only about a third of the commutator
  (`η = 0.54–0.81`, against 0 for band-limiting). O: no single `c` carries the four lowest states (the ground state overlaps `≥ 0.99`
  at 94–97% of levels, the second odd state is below 0.9 at 33% of `ζ` levels and all of `ℚ(i)`'s). The fitted `c` is `2.8–9.5 aγ₁`, at
  the scan edge at nine `ζ` levels. So the harmonic ordering of the states does not come from a commuting second-order operator, and the
  route to H2/H3 at every level through Sturm–Liouville theory is not supported.

### 2026-11-12 — the sampled Pólya kernel with a hard window is not Lee–Yang (receipt `compute/receipts/2026-11-12_sampled_polya`)
- R NEG, F positive (every control passes; `Φ = RH.Thesis.Polya.Phi`, its samples reproduce `Ξ` to `10⁻¹¹⁷`). At `L = 1.5, 1.75`,
  `N = 192, 256` the approximant `Σ_k Φ(σ(k − N/2)) z^k` equals `Ξ/Ξ(0)` on `|t| ≤ 10` to working precision, yet has roots off the unit
  circle (36 and 60 of them, independent of `N`): they come from the hard truncation at the window edge. The polynomials on the circle
  (`N ≤ 14`, `L = 0.25`) are exact ferromagnets but far from `Ξ` (`E ≈ 0.7`). A negative about this family, not about `XiIsLeeYangLimit`;
  a tapered window is untested.

### 2026-11-13 — the entropy canary, written up (run 2026-11-04/05; Tom: "I feel like the entropy will be the caanary in here that shows it", "Yes, do that"; receipt `compute/receipts/2026-11-04_weil_levinson`)
- K NEG as registered, P positive (H97; V1 and V3 pass; V2 was not evaluated by the script and was evaluated at the write-up from
  the stored data: signs agree wherever defined, log det within the registered `10⁻⁸` only up to `x = 8.58` at `δ = 0.05` and
  `x = 33.1` at `δ = 0.1`). On the span of lag-`δ` translates of a cubic B-spline Weil's form (pole included) is a Toeplitz matrix
  and positivity is "every prediction error `E_k > 0`". ζ's keeps `E_k > 0` up to `x = 54.6` at both `δ` (`E_k/T(0) ≥ 1.2·10⁻⁵`,
  `2.1·10⁻⁶`; `λ_min/T(0)` down to `5·10⁻¹⁴`, `1.5·10⁻¹¹`). The comb × 1.01 loses positivity at `x = 2.59 / 2.72`, × 0.99 at
  `2.86 / 3.00`, primes {2, 3} only at `5.47`. Before each crossing the control's entropy rate is never `e²` below ζ's (largest fall
  0.31, one lag before), so the canary as registered gives no warning. Post hoc: each control equals ζ until its changed prime's
  term enters the lags (prime 5 at lag 29, crossing at lag 30, `δ = 0.05`; entry and crossing both at lag 13, `δ = 0.1`), so the
  primes-{2, 3} control left no room for a lead; what the run measured is that positivity is lost zero to seven lags after a
  prime's term is changed, in either direction. In Levinson's recursion `|γ_k| < 1 ⟺ |T(k) − T̂(k)| < E_{k−1}` (`T̂(k)` the value
  predicted from the lags below): removing prime 5 moves `T(30)` by 76 half-widths, ζ's own value sits at 0.65 of one. Not
  established: the late slope of ζ's entropy rate (the two `δ` disagree: −0.79, −2.01 per unit `log x` on `7.39 ≤ x ≤ 55`); a canary
  with another threshold, or controls that differ from ζ over many lags.
- The parity of the failure (post hoc, from the stored columns): the comb × 1.01 is lost in the even sector (`γ = +1.50, +1.11` at the
  crossing; the odd sector still positive), the comb × 0.99 and the missing prime 5 in the odd sector (`γ = −3.64, −1.55` and
  `−76, −3.6`; the even sector still positive). In the recursion `γ_k < 1` is the even sector and `γ_k > −1` the odd one: the even
  sector caps the prime weights from above, the odd sector holds them from below. ζ's even minimum is the smaller at every level.
- In Lean (intake `plans_2026-11-13/levinson_step/`, standard axioms): the Weil form on functions that need not be even (`weilS`),
  translation invariant (`weilS_shift`), equal to the sealed `weilForm` on even windows, the sum of its even and odd sectors
  (`weilS_sector`); **Levinson's step** `statPos_iff_cross`: with positivity at length `L` (used on the left copy `[0, L]` and the
  right copy `[L' − L, L']`), positivity at length `L'` is the Cauchy–Schwarz inequality between the two copies; the door
  `riemannHypothesis_of_oddPos_three_of_cross`: the odd sector at level 3 (pole term included) and the cross inequalities for
  `n ≥ 3` give RH. Same strength as the leaf; what is new is that the level hypothesis is used twice and that the odd sector is
  named.
- The door's base, proved the same day (Tom: "Do the port"; intake `levinson_step/OddSectorTwo.lean`, standard axioms):
  `RH.OddSectorTwo.oddSector_two_ge`, `(15267/312500) ∫g² ≤ weilS g` on every odd window of level 2, pole term included
  (`door_h3_level_two`'s proof of `oddBound_two` restated for a function, joined to the stationary form through the even
  antiderivative); with the sealed even sector, `statPos_log_two`; so `riemannHypothesis_of_cross_two`: the cross inequalities for
  every `n ≥ 2` give RH with nothing else assumed. A base: below the wall, the open content is unchanged.
- The cross term between pieces that do not overlap, explicit (Tom: "Yes, do that"; intake `levinson_step/CrossPairing.lean`,
  standard axioms): `RH.CrossPairing.weilSB_of_disjoint_kernel`: for `u` to the left of `v`, with `X(y) = ∫ u(w) v(w + y) dw`,
  `B(u, v) = ∫₀ᴸ (e^{y/2} − e^{−5y/2}/(1 − e^{−2y})) X(y) dy − Σ Λ(n) n^{−1/2} X(log n)`: the pole, the trivial zeros
  (`Σ_{m≥1} e^{−(2m+½)y}`, `hasSum_trivial`) and the primes; the Lévy weight's first term cancels the pole's `e^{−y/2}`
  (`crossK_eq`). It rests on `archS_bump`: the Lévy form of the archimedean term for every smooth function on an interval, not only
  even windows. By hand: in `x = e^y` the kernel is `x^{−1/2} d(x − ½ log(1 − x^{−2}) − ψ(x))`, the explicit formula's error measure.
  An identity; the cross inequality itself (overlapping copies) is untouched.
- The door is an equivalence (Tom: "Keep building"; intake `levinson_step/LevinsonEquiv.lean`, standard axioms):
  `RH.LevinsonEquiv.rh_iff_statPos`: RH ⇔ the stationary Weil form is nonnegative on every smooth function of compact support, even
  or not; `oddPos_of_rh`: RH gives the odd sector with its pole term at every level (the thesis's explicit formula on three even
  windows: for an odd window `g = h′`, `weilS g = (W(h) + W(h″) − W(h + h″))/2 = Σ_ρ m_ρ γ² C_h(γ)²` on the line); `cross_of_rh`:
  RH gives every cross inequality. So the Levinson door's hypotheses are RH and no more.

### 2026-11-13 — what the lags below an integer say about it (Tom: "the margins adn the how it grows/shrinsk is shere the rh is hiding", "Go for the gusto"; receipt `compute/receipts/2026-11-13_prime_innovation`)
- MIXED (H1 positive; H2 inconclusive; H3, H4 hold as measured and are inconclusive by the registered rule: control C4 failed as
  registered, its reference value being a one-lag estimate; the bisection was then confirmed by eigenvalues, post hoc). Levinson's
  recursion on translates of a cubic B-spline in exact arithmetic (mpmath, spacing 0.004 to level 25 and 0.008 to level 13; the
  Toeplitz column from the kernel form `RH.CrossPairing.weilSB_of_disjoint_kernel`, equal to `weil_levinson`'s frequency-space
  column to `2·10⁻¹³`). **H1:** `weil_levinson`'s float64 reflection coefficients were right (within `3.6·10⁻⁵` to `x = 8.58`,
  `0.012` throughout). **The interval at each integer:** the lags below `n` fix an interval of weights for a point mass at
  `log n`; the true weight (`Λ(n)n^{−1/2}`, or 0) is inside at all 27 positions, and from `n = 7` on the half-width is under 1% of
  the natural size: the lags below 23 give its weight as `0.653791 ± 3.1·10⁻⁵` (true `0.653796`), those below 24 give
  `−4·10⁻⁶ ± 1.7·10⁻⁵` (not a prime power). Below `n = 7` the interval is wide (`±0.30` at 3, `±0.055` at 4). **Sectors:** every
  interval is closed by the even sector above and the odd sector below (27 of 27, 15 of 15). **Position:** the true weight sits at
  `p ∈ [−0.24, +0.29]` of the half-width: in the middle at its entry, never near an end. **Sharpening:** `h_n` falls from
  `8.5·10⁻³` (5) to `1.7·10⁻⁵` (24), `10^{−0.139 n}`; and the interval of one prime narrows as the window extends past it
  (`n = 5`: `8.5·10⁻³` to level 5.2, `4.8·10⁻⁴` to 5.4, `6.8·10⁻⁸` to 7.39): a prime's weight is pinned by the lags after it.
  Per step every `|γ_k| ≤ 0.225` from lag 3 on, each block keeps 87–95% of the margin. Post hoc: for `5 ≤ n ≤ 11` the blocks at
  integers lose about twice the margin of the blocks at half-integers, the composites 6 and 10 included; no contrast from 12 on.
  Not established: `h_n` against the level reached as a designed scan; anything independent of the bump and the spacing.
  Checked the same day between the two spacings (RESULTS, "After the run"): the half-widths differ by a factor 2 to 27, the
  position `p_n` changes size and sign, and the `|γ_k|` shrink with the spacing (`0.65` at 0.05, `0.26` at 0.008, `0.20` at
  0.004 over `5 ≤ x < 8`). So "in the middle" and "`|γ_k| ≤ 0.225`" are read off the grid, not the form; "inside the interval" is
  positivity on the span restated. Only the sector signs are the same at both spacings.

### 2026-11-14 — what the Gram negatives tested, where Gross's matrices sit, and the linear Gram run (Tom: "what about gross matrixs", "did we make a mistake based on what we leanr", "Yes, register it", "Yes, fix and run"; receipt `compute/receipts/2026-11-14_linear_gram`)
- FIX (receipts reread, nothing computed): §7.14 row 23 ("no Gram correspondence", by the Hecke orbit and by the Fricke-dual
  orbit) rests on `pontryagin_index` F and `gram_dual`. Both use one recipe, `v_i = Σ_n A_ii(log n) n^{−1/2} B(n)P`, with the
  autocorrelation of the window as the weight ("The recipe is quadratic in g, so one vector per basis function", F). Its Gram is
  quartic in the window and the Weil form is quadratic, so the two cannot agree on a span whatever the level holds, and the
  distance reported depends on the basis; the "bil" form of both runs is a comb with the level's coefficients in place of `Λ(n)`,
  not a Gram. Row 23 stands for that recipe only. The receipts' own verdicts say "the specific candidate"; the row, and the
  sentence of `dag/STATE.md` §10 written on 2026-11-14, said more, and the state page is corrected.
- What did test a Gram linear in the window: `fricke_parity` (2026-10-26; `FrickeParityGram`, free coefficients on one prime's
  powers below the window: false by rank) and `fricke_parity_v2` (2026-10-29; free coefficients fit any positive form and a random
  spectrum fits identically; the fixed maps, `g(sH₂)P` with its heat and complex-time versions and
  `Σ g(s log n) n^{−1/2} T(n)P` over 7-smooth `n < N` on the odd span with no shift, stay at `d ≥ 0.39`, the random control equal
  or better). `hecke_generator` (the kernel's generator against the Hecke algebra) is linear and stands with its own caveats.
- Gross's matrices in the record: the sealed height Gram `⟨T_m v, T_n v⟩` (`RH.Thesis.DeBruijnBudget.heightGram_posSemidef`,
  `heightGram_eigen_sq`, `heightGram_photon_sq`; used by no door); the sealed Born–height door
  (`RH.Thesis.BornHeight.nonempty_construction_iff`, a square plus a positive height on every window, equivalent to RH, the two
  maps not supplied); intake `RH.YMPositivity.rh_of_brandt_realisations` (maps of windows into Brandt modules whose Gram kernels
  converge to the Weil kernel give RH; the hypothesis is RH, `rh_iff_gram_gt_seven_halves`); intake `RH.GrossLattice`,
  `RH.Gross23` (the Gross lattices at `j = 1728` and at 23; used by nothing outside their files).
- Registered (`linear_gram`; run the same day, next item): the fixed linear map on every integer of the window, `v_g = Σ_n g(log n − a − L/2) n^{−σ}
  B(n)P`, for which a pair `(m, n)` sits at lag `log(mn) − (2a + L)`, so that lag 0 is the edge `mn = N` of the level's window
  (`a = 0`) or the centre `p/4π²` of its functional equation; Eichler Gram, the two Fricke-sector Grams, the pencil form; `P_η`,
  the trivial row, the photon; even and odd spans; a random-spectrum null. On paper, unchecked: inside the level's window this
  Gram is `6 Σ_j e(j) Φ_j ⊗ Φ_j`, `e = id * (μχ₋₃) > 0`, a sum of squares of values with no zero in it; the registered
  prediction is negative.
- NEG (`linear_gram`, receipt `compute/receipts/2026-11-14_linear_gram/`, run the same day on Tom's "Yes, fix and run"; proposal
  f9fe2a52 and script 7ddc18e9 committed before the run; Sage theta-series rows and numpy, by the session, no agent): **no Gross
  Gram of level vectors linear in the window reproduces the pole-free Weil form.** `η` row against `Q_η`: `d = 0.49 … 0.82` over
  16 candidates, two spans, three levels (Tom's rule of 2026-10-29: NEG at `d ≥ 0.1`); the smallest, `0.493`, is `𝒢⁺`, σ = 1/2,
  a = 0, on the sine span at 5003. Trivial row and photon against `Q_Z₀`, `Q_ζ`: `0.44 … 1.00`, the smallest with a negative
  scalar (the photon's rank one against the form's negative square). What the Gram is: for `𝒢` (σ = 1/2, a = 0) `d` rises with the
  level (`0.53, 0.65, 0.74`); it is closer to `Arch₁₀₈` alone (`0.48, 0.58, 0.65`) than to the form and orthogonal to the comb
  (`0.99 … 1.00`); all of it is the part inside the level's window (`0.50, 0.66, 0.73`; the part beyond the edge `0.96 … 1.00`);
  another level's rows on the same window change it by `≤ 0.03`; a random spectrum does as well from 20021 on (at 5003, 2 of 32
  pairs sit below every one of 200 null draws; at 20021 and 50021 none). Every `η` candidate is positive definite; the pencil
  form of the trivial row has one negative square with mirror cosine `0.78 … 0.92`. Controls pass: the Deuring window and the
  Fricke dual's start (47, 186, 464) exactly; the Hecke relation against full theta columns to `10⁻¹³`; the 2026-10-24 numbers
  (`0.940`, `0.895`) and F4 of `fricke_parity_v2` (`0.6701`, `0.7130`) reproduced; the linear candidate's `d` is basis-free to
  `10⁻¹⁵` while the 2026-10-24 quadratic recipe's moves by up to `0.17` with the basis. The paper identity of the entry above
  holds exactly with the weight-1 form's own character (`χ₋₃` mod 108, zero at 2 and 3: `e(2^i) = 2^i`); as written, with the
  primitive `χ₋₃`, it fails at `m = n = 2`. H3 not evaluated. Not established: other maps, levels above 50021, the targets beyond
  float64 (`ζ`'s form has 7 to 10 eigenvalues at the float floor on these spans).
- TEST (`linear_gram`, post hoc, `lg_posthoc.py`): **the photon's Gram at exponent 3/2 is the pole term in the limit.** With
  `Φ_s(g) = Σ_{1<n<N} g(log n − L/2) σ(n) n^{−s}`, the cosine of `Φ_{3/2}` with the pole's functional `M₀(g) = ∫ g e^{−w/2}` on the
  cosine span is `0.959, 0.9914, 0.9983` at `N = 46, 185, 463` (distance of `ΦΦᵀ` to the pole term `0.39, 0.18, 0.083`), and the
  multiple is `3.96, 5.85, 7.44` against `ζ(2) N^{1/4} = 4.28, 6.07, 7.63`; at the registered exponents 1/2 and 1 the cosine is
  `0.84 … 0.96` and does not rise. On paper: `σ(n)` has mean value `ζ(2) n`, so `Φ_s(g) ≈ ζ(2) N^{(2−s)/2} ∫ g e^{(2−s)w}`, the
  pole's functional for even `g` at `s = 3/2`. So the level's photon line carries the pole (rows 16–18 of §7.14, now with the
  map), positive in the Eichler metric and negative in the pencil. At 3/2 nothing else improves (`η` row `0.85 … 0.94`).
- LEAN (intake, `intake/raw/plans_2026-11-14/photon_pole/PhotonPole.lean`, namespace `RH.PhotonPole`; Tom: "Yes, write it"; no `sorry`,
  `[propext, Classical.choice, Quot.sound]`): **the photon line carries the pole, proved.** `tendsto_photonFunctional`: for a
  continuous window `h` supported in `[−A, A]`, `X^{-1/2} Σ_n h(log(X/n)) n^{-3/2} σ₁(n) → (π²/6) · poleMoment h` as `X → ∞`, with
  the sealed `poleMoment`; `photon_heightGram_eq`: on a sealed Hecke tower, the photon's height Gram with those coefficients is
  `Φ_X(h)² ⟨𝟙, 𝟙⟩` (the sealed `heightGram_photon_sq`). The proof: `σ₁(n)/n = Σ_{d|n} 1/d` turns the sum into a `d⁻²`-weighted
  family of Riemann sums with step `d/X` (`photonSum_eq`), each tends to `∫₀^∞ ψ` (`tendsto_riemannSum`, a real-step lemma Mathlib
  does not have), Tannery and `Σ d⁻² = π²/6`, then `u = e^{−w}`. Limits of the statement: a fixed window with the scale going to
  infinity (the run's windows widen with the level), no rate, one level at a time for the Gram, the Eichler metric only; it is
  the known part of the form, not a step toward the open statement.
- LEAN (intake, `intake/raw/plans_2026-11-14/sections/Sections.lean`, namespace `RH.Sections`; Tom: "Yes, go after sections"; no
  `sorry`, `[propext, Classical.choice, Quot.sound]`): **the sections of `Spec ℤ` and the density door.** The sections are the
  span of the dilates of the sealed `periodizedReg` (the image of the Poisson-sum map on the Gaussian). Proved: every section's
  Mellin transform is `0` at a zero of `ζ` in the strip; Mellin evaluation at `s` is bounded by the norm of a strip
  `a < Re s < b` (`∫ f² w`, `w = u^{2a−1}` below 1, `u^{2b−1}` above) with constant `1/(2(σ−a)) + 1/(2(b−σ))` (`mellin_bound`);
  sections and `ξ` have finite norm for `0 < a`, `b < 1`; so one section with `mass·‖S − ξ‖² < |2^{1/4}Γℝ(s)/2|²` proves
  `ζ(s) ≠ 0` (`zeta_ne_zero_of_section_close_xi`), and distance `0` from `ξ` to the sections in every strip `1/2 < a < b < 1`
  gives RH (`riemannHypothesis_of_dist_xi`). The hypothesis is the Nyman–Beurling criterion in our objects (absent from the
  record until now), equivalent to no zero in the strip (Beurling's theorem on the strip, not in Lean): the cokernel has one
  dimension per zero, and its count is the argument principle, not a positivity. Limits: RH-strength, no method for the density;
  a zero at height `γ` moves the distance by `e^{−πγ/2}` only; the sections are on the curve. On the square the record's
  Arakelov count degenerates (`ℤ ⊗_ℤ ℤ = ℤ`: the count of a product is `h0Ar(d₁ + d₂)`, linear where Weil's argument needs
  `n²`); a count with quadratic growth on the primitive part is the missing object (`NOTES.md` of the folder).
- READ (`literature/papers/connes2023riemannrochz`, `connes2022riemannrochspecz`, both in full; Tom: "Yes, read it"; Lean:
  `intake/raw/plans_2026-11-14/s_count/SCount.lean`, `RH.SCount`, no `sorry`, standard axioms): **Connes–Consani's Riemann–Roch count
  for `ℤ` is not quadratic on the square: NEG for that lead.** Their `dim H⁰(D)` is a least number of generators of
  `[−e^{deg D}, e^{deg D}] ∩ ℤ` under admissible sums (`n + 1` for `2^{n−1} ≤ e^{deg D} < 2^n` over `𝕊`, `⌈log₃(2n+1)⌉` over `𝕊[±1]`),
  `H¹` is the circle with a tolerance, and `dim H⁰ − dim H¹ = ⌈deg₂ D⌉′ + 1`: genus 0, `K = −2{2}`. Checked in Lean: the counting
  lower bounds (`2m+1 ≤ 2^{#G}`, `2n+1 ≤ 3^{#F}`), the fifteen generating sets the 2023 paper lists for `a ≤ 15`, the powers of 3
  for `n = 1, 4, 13`. The papers contain no product of two curves. With their definitions: the sum of divisors gives an additive
  count (as the sealed `h0Ar`); the internal Hom between two archimedean modules is one scaling (2022, Lemma 5.1), the count of
  the difference; the smash product over `𝕊` is not treated: on the digit part its count is `N·M`, on the whole module a hand
  estimate gives exponential growth (the carries make every bipartite pattern a new element). Each of these is a count for a
  product divisor; the primitive part needs the square as a space. Not in Lean: the upper bounds for general `a`, `H¹`, the
  duality, the smash product (hand computation, `NOTES.md` of the folder).
- LEAN (intake, `intake/raw/plans_2026-11-14/sections/SectionsGrassmann.lean`, `RH.Sections`; Tom: "grasmanian deterimintn?", "Yes, write
  it"; no `sorry`, `[propext, Classical.choice, Quot.sound]`): **where the Grassmann determinant fits (hint H27): it is the inverse of
  the Poisson-sum map whose image is the sections.** For a finite set `S` of primes, `grass S f(u) = Σ_{T ⊆ S} (−1)^{#T} f((∏T)u)`
  (the expansion of `∏_{p∈S}(1 − D_p)`): on the sealed Poisson sum it leaves `Σ ξ(nu)` over the `n` with no prime factor in `S`
  (`grass_periodized`), i.e. `ξ(u)` plus a tail that is at most `e^{−(π/2)P²u²} P₀(u/√2)` when `S` holds the primes `≤ P`
  (`roughTail_le`); on the sections' generator it is a section with `grass S P − ξ = roughTail − (2^{1/4}/(2u))∏(1 − 1/p)`
  (`grass_periodizedReg`), whose Mellin transform on the strip is `(2^{1/4}/2)Γℝ(s)(ζ(s)∏_{p∈S}(1 − p^{−s}) − 1)`
  (`hasMellin_grass_sub_xi`); so `|(2^{1/4}/2)Γℝ(s)|²|ζ(s)∏(1 − p^{−s}) − 1|² ≤ mass·‖grass S P − ξ‖²` for every point of a strip
  (`euler_error_le`). The door's distance for these sections is the distance of `ζ` times the finite Grassmann product from 1.
  Limits: the Ward counterterm is not a finite combination of dilates and is not in the file; without it the distance does not
  go to zero; with it the statement is the Bridge's Ward door in mean square, RH-strength.
- TEST (`ward_sections`, receipt `compute/receipts/2026-11-14_ward_sections/`, registered 08e372a9, script 910bcb0d; Tom: "Yes, write
  it"): **POS for the mean-square form of the Ward / Grassmann convergence in the sections door's norm; the door's certificate is
  SHORT.** `J_σ(P) = (1/2π)∫|KΓℝ(s)(ζ(s)R_P(s) − 1)|² dt` on `Re s = σ`, `R_P = ∏_{p≤P}(1 − p^{−s})·exp(−E₁((s−1) log P))`: falls at
  every step `P = 10² … 10⁶` for every `σ` from 0.55 to 0.95 (0.75: `7.4·10⁻⁴ → 8.6·10⁻⁷`), with slope `1 − 2σ` to within 0.03 for
  `σ ≥ 0.7` once `log² P` is removed (the size the zeros on the line give). The certificate (`mass·(J_a + J_b) < |KΓℝ(σ+it)|²`)
  reaches height 6.74 at `P = 10⁶` on the strip (0.75, 0.85), about one unit per decade of `P`; the first zero's height 14.13
  would need `P` near `10¹¹`–`10¹³` (extrapolated after the run). So with this door a height `T` costs `P ≈ e^{2T}`: it cannot
  decide anything the zero computations have not. Raw product: blows up for `σ ≤ 0.85` (`10¹²³` at `σ = ½`), not monotone at
  0.9, falling at 0.95 (the registered rule H3 gives NOT; my expectation was wrong at 0.9). Controls pass: the Lean inequality
  at 120 points, Plancherel with the Lean decomposition of `grass S P − ξ` to `2·10⁻¹⁵`, the grid, the 2026-10-22 number
  (`0.591599` against `0.59160`). Correction made before the run: the counterterm's branch (the principal `Ei` gives
  `ζR_P → −1`; the entire continuation from `Re s > 1` is the Bridge's object).
- LEAN (intake, `intake/raw/plans_2026-11-14/sections/SectionsLevel.lean`, `RH.Sections`; Tom: "its a huge peice of the puzzle", "you need
  someone to get you to all levels.. here it is"; no `sorry`, `[propext, Classical.choice, Quot.sound]`): **the Grassmann determinant is
  the prime side of every level.** The sealed certificate kernel `Ex x τ` (`RH.Hammer.WeilCohnElkies`: the archimedean place plus each
  prime `p ≤ x` as its whole local factor) equals `archKernel τ − 2 Re (D_x'/D_x)(½ + iτ)` with `D_x(s) = ∏_{p≤x}(1 − p^{−s})`, the Mellin
  multiplier of the Grassmann determinant over the primes `≤ x` (`Ex_eq_archKernel_sub_logDeriv`, with `logDeriv_eulerDet`). So the sealed
  doors read: far frequencies and the pole's profile that make the determinant's kernel nonnegative give `PFLevel x`
  (`pfLevel_of_grass_completion`), and at every level, RH (`riemannHypothesis_of_grass_completions`). The record's level machinery
  (`Ex`, `photonK`, `tower_integral`, the step `fullLevel_succ_of_domination`) was already running on this object under another name.
  Still missing: a rule for the far frequencies at every level; the determinant's own completion is not nonnegative (by hand at level
  3 near `τ = 2π/log 2`: about `−3.3` from the prime 2's whole factor against about `+1` from the rest), the sealed step has its
  domination only for large `τ`, and certificates exist for `ℚ(i)` at levels 4 and 5 only.
- TEST (`step_domination`, receipt `compute/receipts/2026-11-14_step_domination/`, registered d23a726b, amended e2ac1f50 before the run, script
  312bcd9b; Tom: "Yes, measure it"): INCONCLUSIVE by its rule, a control of mine failed (the tapered window basis had not converged:
  level-2 and level-3 photon-free eigenvalues 0.5594, 1.217·10⁻³ against `widen_budget`'s 0.5470, 9.451·10⁻⁴). Measured: the inequality of the
  sealed step `fullLevel_succ_of_domination` fails pointwise at every `n = 2 … 12` and `ε = 1, 1/2, 1/10` (3–14%, 9–30%, about half of
  `τ ≤ 400`; minima −1.3 … −9.7), and the determinant's kernel `Ex` is lower at the minimum in 33 of 33 cases. Amendment before the run:
  the first design's linear program for the far terms is ill-posed on a bounded range of `τ` (far cosines are dense there).
- NEG (`step_domination_v2`, receipt `compute/receipts/2026-11-14_step_domination_v2/`, registered 1a9fa471, script 22e4a349; Tom: "fix it and
  prove"; the box window added to the basis, every control passing: level-2 and level-3 eigenvalues 0.5473, 9.59·10⁻⁴): **the sealed
  stretching step is false as a form.** On level-`(n+1)` windows `W_{n+1}(g) − ½W_n(g stretched)` has least value `−0.366, −0.665, −0.833`
  times `‖g‖²` at `n = 2, 3, 4` (four digits stable over basis sizes 24, 36, 48); the level below can carry a weight of at most
  `κ ≈ 1.2·10⁻⁶` at level 3. After the run: on photon-free windows `−0.334, −0.642, −0.828` and `κ = 1.6·10⁻³`; positive on one window
  direction, negative from the second or third. Lean (intake `SectionsStep.lean`, no `sorry`): `stepForm_nonneg_of_domination`,
  `not_domination_of_stepForm_neg`, a window where the step form is negative refutes the step's inequality for every choice of far
  frequencies (the windows are floating point). The stretch is one-to-one and adds no direction; the wider level's near-zero direction
  is a new one. The open statement `widen_core` (the same form on the wider window space) is not what was measured and is untouched.
- NEG (`photon_inheritance`, receipt `compute/receipts/2026-11-15_photon_inheritance/`, registered c8fb7bf8, script b48ce2f3; Tom: "so what
  does the photon do at the widening step", "Yes, test it"; every control passing against `widen_budget` and `photon_index`): the bound
  `λ_PF(x+1) ≥ λ_full(x)` (the photon-free minimum one level up against the full form's least value) is false at `x = 2.0 … 2.3`
  (ratios 0.713 … 0.913) and holds on `2.4 … 4.0` with the ratio rising to 4.47. **A photon is worth about one level:** forbidding it
  costs the same as `0.96` to `1.14` units of level over `x = 2 … 3.9`, while the minima fall nine orders of magnitude. The full
  form's least value is `1.3` times the margin `−(1 + 2R)` and its minimiser is mostly photon (`M₀²/‖g‖² = 0.55 … 0.71`). The mechanism
  I proposed (the next level's weakest photon-free window is the lower one made photon-free) is not supported: overlaps `0.62 … 0.64`.
  Equal values with different vectors: an exchange rate, not an inheritance.
- TEST (`photon_lock`, receipt `compute/receipts/2026-11-15_photon_lock/`, registered 3cfa9087, script 596186de; Tom: "we're excepting a level of
  quantization here as well", "Yes, test the lock"; 150 digits with `widen_budget`'s method): INCONCLUSIVE by its rule (a hash control of mine
  cannot pass: the cache file's byte order is not reproducible; the content control passes to 30 digits). **Measured: the photon-free
  minimum is `0.63937 … 0.63988` times the full form's second eigenvalue at every integer level 4 to 10** (resolved in the basis; `0.64002`,
  `0.64013` at 11, 12 unresolved), while the eigenvalues fall from `10⁻⁷` to `10⁻³⁶`. Not exactly `16/25` (deviation `−6·10⁻⁴ … −1·10⁻⁴`). The
  ratio equals `c₀²/(c₀² + c₁²)` to `10⁻⁶ … 10⁻¹⁰`, `c₀, c₁` the pole moments of the full form's two lowest eigenvectors, with
  `|c₁/c₀| = 0.7503 … 0.7510`: the two weakest directions couple to the pole as `4 : 3` to one part in a thousand. No derivation.
- NEG (`kerr_orbital_235`, receipt `compute/receipts/2026-11-15_kerr_orbital_235/`, registered 3cfa9087; Tom: "what if the RH and the 3
  frequenscies is just M, Q , J into graviational waves", "try the oritbtial frequenesies from the kerr but it will change based on dimension
  and their interaction"; my reading: `log 2, log 3, log 5` against the radial, vertical and azimuthal frequencies of an equatorial circular
  orbit of the ladder's Kerr black holes `a/M = 2√(D−1)/D`): no rung matches within `10⁻³`. Least mismatch 4.5%, natural order, prograde,
  on the extremal rung `D = 2` at `r = 2.697 M` (0.14 … 0.39 at the named rungs above; 27–133% for the other orders). The exact solution
  is at `a = 1.04025 M`, `r = 2.49627 M`: beyond the extremal bound. Not tested: six or more spacetime dimensions (no spin bound there),
  charge, eccentric or inclined orbits. The epicyclic formulas are from memory, checked against the innermost stable orbit.
- TEST (`mp_orbital_235`, receipt `compute/receipts/2026-11-15_mp_orbital_235/`, registered 313cd023, script 1bf39a71; Tom: "Yes, test it",
  "you are amking up assumptions here", "vs. findingin the path or potential"; the frequencies of circular orbits of Myers–Perry black holes,
  computed from the metric, `d = 4 … 11` and equal spins also at 16, 24): INCONCLUSIVE by its rule (C1 failed on one earlier solution, because a
  guard of mine, `∂g_φφ/∂r > 0`, leaves part of the grid unexamined; C4 failed on a reference radius, its spin agreeing with Igata's to 40
  digits). **Found: in six dimensions (one spin, orbit in the plane that does not spin) `log 2, log 3, log 5` are matched exactly eight times on
  stable orbits of black holes with a horizon** (spins `1.80 … 3.36 μ^{1/3}`, from the critical spin `1.6281`); no other dimension 5 to 11 has
  such stable orbits (2026-12-18: every one of these holes is past the ring-mode onset `1.572 μ^{1/3}` of the ultraspinning instability, since Igata's `1.6281` is above it, `RH.HeckeHoles.igata_past_ring_onset`; arXiv:1702.01755 evolves one-spin six-dimensional holes at `1.5 … 2.0` to a pinch-off, a naked singularity, so the matches sit on holes that do not persist). Four dimensions re-derived from the metric (the 4.5% and the `1.04025 M` stand). With every axis spinning equally (the
  record's cells), in the part examined: stable orbits only above the extremal spin from `d = 5` up; at `d = 5` the extremal cell is exactly
  the edge (radial frequency zero at every radius); exact matches at `1.028 a_ext` (`d = 5`), `1.285` (`d = 7, 9`), none at 11, 16, 24.
  The "not a black hole" of the entry above is a statement about four dimensions only.
- MIXED (`mp_orbital_235_v2`, receipt `compute/receipts/2026-11-15_mp_orbital_235_v2/`, registered 55f15aee, script be2ff483; Tom: "Yes, rerun";
  the map of `mp_orbital_235` with my guard removed; all five controls pass). The eight six-dimensional exact matches stand, on holes past the ultraspinning onset (entry above, 2026-12-18). **Corrected: the
  extremal equal-spin cells of even dimension have stable orbits, in a band starting at the horizon** (to `1.71, 1.36, 1.27, 1.19, 1.16` horizon
  radii at `d = 6, 8, 10, 16, 24`; none in odd `d`). **The six-dimensional extremal cell is 0.59% from `log 2, log 3, log 5` on a stable orbit**
  (`ω_α, ω_p, Ω` at `1.2985` horizon radii; exact at `1.00105 a_ext`; four dimensions: 4.5%, `1.04025`). Chance, after the run: 3.5% of random
  targets come as close at `d = 6`, 30% at `d = 4`. In every dimension the nearest exact match on a stable orbit is just above extremal, where
  the stable orbits are. Below extremal the exact matches (`d = 8, 10, 16, 24`; one spin `d = 7 … 10`) are on radially unstable orbits.
- MIXED (`kerr_ecc_111`, receipt `compute/receipts/2026-11-15_kerr_ecc_111/`, registered 5b1d6811, script 6460144c; Tom: "why cicruclasr vs
  ellitical? 111 direction", "The orbit's tilt"; elliptical and tilted bound orbits of four-dimensional Kerr, the tilt at the [111] angle
  `arccos(1/√3)` in particular; all four controls pass, the frequency formulas confirmed against directly integrated geodesics to `5·10⁻¹⁰`).
  An ellipse lowers the spin the match needs, a tilt raises it: natural order `1.04025 M` (circle, in the plane) → `1.01763 M` (eccentricity
  0.95, still falling); at the [111] tilt `1.2256 M` (circle) → `1.1811 M`. **No bound orbit examined matches on a four-dimensional black hole**
  (tilts to 85°, eccentricity to 0.95, six orders, both directions), and none at the ladder's spins or the golden `2/√5`. The matches on holes
  with a horizon remain the six-dimensional ones of `mp_orbital_235_v2`.
- MIXED (`slot_rule`, receipt `compute/receipts/2026-11-15_slot_rule/`, registered 7c07af94, script 369cd00c; Tom: "isn't ite N-1/2 is the spin
  planes", "well it tells you something", "its 6 dimensions but we get 8 as time is emergents 111 8", "Yes, test it"; one slot per prime, at extremal
  Myers–Perry cells with unequal spins; all three controls pass; the registered solver missed one solution, found after the run). **Six
  dimensions: `log 2, log 3, log 5` exactly on a stable orbit of an extremal black hole** (half, plane, orbit; spins `0.6970, 0.6778`, ratio
  `0.972`, where equal spins were 0.59% off). **Eight dimensions: `log 2, log 3, log 5, log 7` exactly, in two ways**, stable, extremal, three
  unequal spins, the half on `log 2`. Random number sets fit about as often (at least 26% and 40%); the planes do not nest from six to eight
  and their spins are not ordered by their primes. Existence does not single the primes out; the overdetermined number remains the
  equal-spin six-dimensional cell (0.59%, chance 3.5%).
- LEAN (intake, `intake/raw/plans_2026-11-15/wilson_cycles/WilsonCycles.lean`, `RH.IharaKM`; Tom: "have we not done some of this work before
  … plaquette action, wilson loops and stuff … the Hurwitz–Wilson and Ihara–Kazakov–Migdal", "Yes, prove it"; no `sorry`, standard axioms):
  the cycle expansion that `ihara_km` listed as not proved. **`trace_W_pow`: the trace of the `k`-th power of the edge matrix is the sum, over
  the closed reduced paths of length `k`, of the traces of their Wilson loops** (ordered products of the transports `X e`, `(X e)⁻¹`).
  **`cycle_expansion`**: with `P = det(1 − uW) = ζ⁻¹` and `N_k` those sums, `P′ + P·Σ_{k ≤ N} N_k u^{k−1}` is divisible by `u^N` for every `N`, that is
  `u ζ′/ζ = Σ_k N_k u^k` (Matsuura–Ohta (2.10), logarithmic-derivative form, in every characteristic); `cycle_expansion_coeff` the same as
  Newton's identities. General statements proved on the way: the trace of an ordered product of matrices as a sum over closed chains
  (`trace_prod_ofFn`), Jacobi's formula for a matrix of polynomials (`derivative_det`). Not stated: the exponential form; the Gaussian and
  Haar integrals of the Kazakov–Migdal model. Nothing toward `widen_core_ge_three`.
- LEAN (intake, `intake/raw/plans_2026-11-15/wilson_cycles/NewtonBridge.lean`, `RH.WalkCounts`; Tom: "we should have some of this in the thesis
  or in the RH lean repo", "Yes, close it"; no `sorry`, standard axioms): the thesis's `WalkCountsToDeterminant.lean` gets the characteristic
  polynomial and determinant of `B₂(167)` from its walk counts by Newton's identities as list arithmetic, and lists as open that the recursion
  returns the determinant (`open:fl-equals-det-bridge`). **Proved, for every `n × n` rational matrix: `elemList [Tr M, …, Tr M^n] = [e_0, …, e_n]`
  (`elemList_traces`) and its last entry is `det M` (`elemList_getLast`)**, with the thesis's two list functions copied verbatim, from
  `newton_esym` (Newton's identities, any commutative ring) and `RH.IharaKM.charpolyRev_newton`. `elem167`: the thesis's fifteen walk counts give
  `[1, 4, −17, …, −27]`, checked by the kernel; `det_of_walkCounts167`: a matrix with those traces has determinant `−27`. Not checked here: that
  `B₂(167)` has those traces (the thesis has the first six by compiled evaluation, the other nine from Sage).
- LEAN (intake, `intake/raw/plans_2026-11-15/wilson_cycles/GrassmannLoops.lean`, `RH.Sections`; Tom: "didn't we just do teh grassmanian",
  "Yes, join them"; no `sorry`, standard axioms): the Grassmann determinant of 2026-11-14 over any finite set of primes is `det(1 − W)` for
  `W = primeDiag S s`, the diagonal matrix of the `p^(−s)` (`eulerDet_eq_det`, `hasMellin_grass_det`); its traces are the prime power sums and
  its coefficients the sums over sets of distinct primes (`trace_primeDiag_pow`, `esym_primeDiag`), with the cycle expansion and Newton's
  identities of `WilsonCycles`/`NewtonBridge` applied to it (`eulerDet_cycle_expansion`, `eulerDet_newton`). **The sealed level kernel is a sum
  over loops at every level: `Ex x τ = archKernel τ − 2·loopKernel x τ`, `loopKernel x τ = Σ_{k ≥ 1} Σ_{p ≤ x} log p · p^(−k/2) cos(k τ log p)`**
  (`Ex_loops`, `Ex_eq_archKernel_sub_loopKernel`). Doors: `pfLevel_of_loop_completion` (far frequencies beyond `log x` and a photon term that
  make `archKernel − 2·loopKernel` nonnegative give `PFLevel x`) and `riemannHypothesis_of_loop_completions` (such a completion at every
  `x > 2` gives RH), the sealed `pfLevel_of_magicP` / `riemannHypothesis_of_magicP` with the kernel written as its loop sum. Open input: the
  completions themselves, at every level.
- LEAN (intake, `intake/raw/plans_2026-11-15/golden_door/GoldenDoor.lean`, `RH.GoldenResidue`; Tom: "a lot of stuff has been left in intake
  and not used", "Yes, start wiring"; no `sorry`, standard axioms): doors for `golden_residue` (2026-11-08), whose 113 theorems on the map no door
  applied. `goldenReg = zetaReg · L(·, χ₅)` is entire, equals `(s − 1) ζ_{ℚ(√5)}(s)` right of `1` and `2 log φ/√5` at `1`, and is the only
  holomorphic continuation to `Re s > ½`. **`GoldenRH` ⇔ the continued Dedekind zeta function of `ℚ(√5)` (times `s − 1`) has no zero on
  `Re s > ½`** (`goldenRH_iff_dedekind`); door `riemannHypothesis_of_dedekindGolden`. The general one-sided door applies
  (`riemannHypothesis_of_oneSided_golden`): open inputs `L(t, χ₅) ≠ 0` on real `(½, 1)` and a one-sided bound on a reader for every `ε`.
  Not built: the concrete reader (the prime-ideal count of `ℚ(√5)`, from `RH.KnotsPrimes.golden_logDeriv`).
- LEAN (intake, `intake/raw/plans_2026-11-15/compositions/Compositions.lean`; Tom: "did you not look at the intake dag and what is
  important?", "Yes, both in order"; no `sorry`, standard axioms): the intake graph read for proved statements that conclude a door's
  hypothesis and are applied by no door (53 of them, over 80 hypotheses). Composed: `RH.RungRoute.riemannHypothesis_of_isometry`,
  `riemannHypothesis_of_contraction` (the sealed `rungMap_of_isometry` / `rungMap_of_contraction` at `D = 2` with the sealed bottom-rung
  door: RH from an isometry or contraction realising `ξ′/ξ` on `Re s > ½`), and `riemannHypothesis_of_density_ground_states`
  (Proposition 4.1 for a continuous density with the ground-state door). Not composed, each with its reason in the folder's NOTES: the
  `ℚ(i)` K3 step (measured false from step 5), the Wilson Boltzmann kernel with the Yang–Mills kernel door (a positive-valued kernel cannot
  converge to the Weil kernel), the `7/8` fold results (valid, but it only splits the strip at `7/8`), the one-level `lamStar` bounds, the refuted tower door.
- LEAN (intake, `intake/raw/plans_2026-11-15/level_joins/LevelJoins.lean`, `RH.LevinsonStep`, `RH.Connections.Wire`; Tom: "do we wire it all
  in and togther", "Yes, both in order"; no `sorry`, standard axioms): the routes that take the widening step one level at a time, joined
  through the step `PosAt n (n + 1)` = `PFLevel (n + 1)`. **Levinson's `Cross (log n) (log (n + 1))` gives the shell's `CrossBound n`**
  (`crossBound_of_cross`), and is exactly both sectors at level `n + 1`, pole term included (`cross_iff_sectors`,
  `statPos_iff_sectors`); `CrossBound n` is the photon-free even step alone, so there is no arrow back: the difference is the odd sector
  and the windows with a pole moment. A loop completion at level `n + 1` gives `CrossBound n` (`crossBound_of_loop_completion`).
  Door `riemannHypothesis_of_mixed_steps`: RH if each step `n ≥ 3` holds in any one of four coordinates (shell, Levinson, loops,
  certificate), so a proof may change coordinates from level to level.
- NEG (2026-11-16, `compute/receipts/2026-11-16_ward_completion`, H1/H2 NEG, INCONCLUSIVE by its rule on two controls, one of them
  wrong; Tom: "Yes, check Ward", "you made a mistake or a bad assumption"): the Ward counterterm `exp(li(x^{1−s}))` of the Grassmann
  determinant, read on the critical line, adds `2√x(½cos τL + τ sin τL)/(¼ + τ²) = 2·photonK(log x, τ) + 2∫_{log x}^{∞} e^{−v/2}cos(τv) dv`
  to the level kernel `Ex` (exact): the photon at weight 2 plus a far tail. It is admissible on photon-free windows (pairing `10⁻¹⁷`)
  and adds nothing beyond the photon there. With the photon at its best weight the kernel's minimum is `−3.39, −3.40, −4.04, −4.04,
  −4.96, −4.75` at `x = 3, 4, 5, 6, 8, 10`; the deficit sits at `τ → 0` or at large `τ` (`108.7`, `74.3`), where the primes' whole
  local factors dominate. (The run first read the Ward term as changing the form, from a control window with a pole moment; corrected.)
- NEG (2026-11-16, `compute/receipts/2026-11-16_grassmann_banach`, H1/H2/H2′ NEG, controls pass; Tom: "why don't you do the banack with
  prime and the graassmnina determinent", "Yes, measure them"): the Grassmann approximants `Q_k` (the Weil form at level `n` with the
  Euler determinant over the first `k` primes, each its whole local factor) do not meet `BanachWiden`'s hypotheses (run 2 on
  `widen_budget`'s exact machinery, `J = 80`, dps 150; run 1 was not converged, Tom: "you didn't do it proplery"). `hpos` fails at
  every `n = 3 … 8` already at `k = 0` (the archimedean term alone: least value `−0.154 … −0.636` per unit norm on photon-free
  `(n+1)`-windows), and the determinant over every proper subset of the primes is negative; the errors `Q_k − W_n` are indefinite, so
  they vanish on windows where the next error does not, decided for every order at `n = 4, 5, 6`. Only `n = 2` (one prime) meets both.
- NEG (2026-11-17, H106, intake `intake/raw/plans_2026-11-17/gross_keating/GrossKeatingHeight.lean`, `RH.GrossKeatingHeight`; no
  `sorry`, standard axioms, no computation; from the H102–H106 read, Tom: "see if there is any number theory and stuff I had worked out
  for RH that could be useful that got flattened or disproved in thesis final", "yeah make tasks for all of these and get them in"):
  **Gross–Keating intersection numbers cannot supply the height half of the Born–height door.** A Gross–Keating-type statement
  (local multiplicities `≥ 0` whose `log p`-weighted sum is an Eisenstein coefficient) gives the door only the sign of its coefficients
  (`GKType.eisCoeff_nonneg`), and `height_psd` is met for free (the form `y·z` on `ℝ`). For any Born half `b`, a height half exists
  iff `‖b x g‖² ≤ weilForm x g` on every pole-free window (`heightHalf_iff`); with `b = 0` that is the sealed `WeilHodgeIndex`
  (`heightHalf_zero_iff`), the RH-strength inequality. The door `riemannHypothesis_of_gkHeight` (through the sealed
  `riemannHypothesis_of_construction`) has as its open input a map from windows to cycles writing `ζ`'s Weil form as a Born square plus
  weighted Gross–Keating coefficients, which is RH (`nonempty_gkHeight_iff`, `gkSplit_noBorn_iff`). Local against global in Lean: an
  indefinite form with nonnegative entries (`hyp_hodge`), and the function-field model where every fixed-point count is `≥ 0` on a
  whole interval of eigenvalues and only Castelnuovo–Severi forces `√q` (`pointCount_nonneg`, `eq_sqrt_of_castelnuovo_one`). The
  thesis's "Step 4 via Gross–Keating" is a vanishing at the ramified place, not a height positivity; its Lean is axioms with
  conclusion `True`. The paper was not read (only its GDZ cover page is in `thesis_final/Refs/_inbox/`).
- NEG (2026-11-17, H105, `compute/receipts/2026-11-17_additive_overdraft`, registered 702f394cd, amendment 48f7ea2f3; INCONCLUSIVE
  by its rule on a control tolerance of mine (the values equal `widen_budget`'s at the same `J`), NEG for the inference without it;
  the orchestrator's brief on Tom's "see if there is any number theory and stuff I had worked out for RH that could be useful that
  got flattened or disproved in thesis final"): the thesis's receipt 033 (`thesis_final/.../033_supercharge_residual_map.sage`) on
  this record's exact Legendre form, both parities, `J = 60`, 60 digits. Its per-prime-power squares `d_n` (split `½`, optimal for
  every vector) leave `R = A − Σ d_n†d_n` positive off the pole plane at its one-prime window `x = 5/2` (`+0.042` even, `+0.391`
  odd; pole block `(+0.082, −0.456)`, the negative entry the odd `sinh` direction, `weilS`'s pole term `−2s²`), but with the same
  single prime that fails from `x = 2.599`. The overdraft is the squares' occupancy at the window edge, where each prime power's
  partner point has left the window: `−R⊥ = 0.81–1.01 × ψ½(x)`, `ψ½(x) = Σ_{n<x}Λ(n)n^{−1/2}` (even; odd `0.87–0.91` from `x = 16`),
  not `≈ 1.8·e^L` (`−R⊥/√x = 0.47 → 1.55` over `x = 4 … 100`); `R` is negative on 59 of 60 directions at `x = 36, 100`. Entering
  each prime as its whole Euler factor refunds nothing: on the window the sections kernel is the same form, on the line a whole
  factor bottoms at `−2 log p/(√p − 1)` (sealed `Ex_zero`), and with its far tail free one prime still needs `log p/√p` while one
  power is seen, `Σ_p δ_p ≥ ψ½(x)` at every level. One diagonal for all primes refunds `17–34%`, mostly the coherent mode, which is
  the photon direction (overlap² `0.86 → 0.995` at `x = 6 … 100`), and no constant-diagonal residual is nonnegative off the pole
  from `x = 3`. A completion of `Ex` at level `x` forces `A₀ + κ(c² − s²) ≥ 0` on every window, so its photon weight lies in
  `[κ_min, κ_max]` = 2 to within `8.5·10⁻⁸ / 1.3·10⁻³` (`x = 3`), `1.1·10⁻¹² / 3.6·10⁻⁸` (4), `1.3·10⁻¹⁷ / 6.7·10⁻¹³` (5),
  `9.3·10⁻²⁸ / 1.0·10⁻²²` (7) (even below / odd above); the even half in Lean, intake `RH.Sections.weilForm_ge_of_grass_completion`
  (`intake/raw/plans_2026-11-17/additive_overdraft/PoleWeight.lean`, no `sorry`, standard axioms). Not resolved: the joint prime
  operator's top off the photon, which rises with the basis (`1.86 → 2.13` at `x = 100` from `J = 40` to 60).
- NEG (2026-11-17, intake `intake/raw/plans_2026-11-17/ghost_parity/GhostHost.lean`, `RH.GhostParity`; no `sorry`, standard axioms,
  no computation; Tom: "can we apply weak ghost symmetry to the weil form", "try building the host where the reflection is manifest";
  H51): **Bateman–Turok's hidden ghost parity (arXiv:2607.00096, read in the thesis's note) does not transfer to the Weil form.**
  The sealed explicit formula is a Krein space whose ghost parity is reflection in the critical line, `ρ ↦ 1 − ρ̄`
  (`ZeroHost`: the reflection a permutation of the zeros, the generator κ-self-adjoint, non-real eigenvectors null). A window's
  ghost part is `i·sinhPart` at the off-line zeros, with Krein square `−Σ m sinhPart²` (`krein_ghost_self`, `sinhPart_reflect`):
  null only if it vanishes. In the prime-side host (Schwartz functions, κ the Fourier transform) the reflection is manifest by
  Poisson summation (`theta_fourier`: `theta (𝓕 f) w = theta f (−w)`), the windows sit in the κ-even part, and the image has
  Mellin transform 0 at every zero (the Sections route), so its null vectors carry no ghost component. Weak ghost symmetry of
  a window is `W(g) ≥ 0` itself (`scratch/WeakGhost.lean`, `weakGhost_iff`), and an off-line zero gives a negative pole-free
  window (sealed `RH.OneSided.exists_photonFree_window_neg_of_offLine`). No door.

### 2026-11-20 and 11-21 — the exponent form, hconv, the levels' pencils, the kernel of ξ (Lean results, quick tests marked TEST; the full list read off Lean: `dag/viewer/new.html`)

- DECISION (2026-11-21; Tom: "unseal and change and test no more frozen bullshit", "please remove all the fucking lock and frozen
  shit please", "no more sealing bullshit"): no freezing, sealing or statement lock. New Lean stays in `intake/` and is committed;
  files in `Theorems/`, `Definitions/`, `Vendor/` are edited and retested like any file (`CLAUDE.md`; the edit hook's block on
  committed statements, `.github/CODEOWNERS` and `scripts/seal_whole.py` removed).
- PROVED (2026-11-21, intake `RH.HconvCore`, `plans_2026-11-21/hconv/`; no `sorry`, standard axioms): **the deficit doors'
  convergence is RH and nothing less.** Forms nonnegative on the side conditions converging to `ζ`'s deficit exist exactly when
  `RamanujanAt q` holds, so exactly when RH holds and the coin pays (`hconv_iff_ramanujanAt`, `hconv_iff_rh`,
  `hconv_iff_coin_pays`); at `q = 2` it holds on levels `1 < y < 5` (`hconv_two_of_lt_five`, from `FirstRung`); the realisation
  door's convergence alone gives RH, its intertwining and cusp hypotheses unused (`intertwining_hconv_rh`).
- NEG (2026-11-21, same file): **a map that sees a window only at the points `log m` cannot converge to `ζ`'s deficit** on any
  nonzero side window of level `4 < y < 5` (`pointValue_not_hconv`): the thesis's `cCoef` witnesses, the φ⁴ form and its exponent
  form, are `0` there (`FirstRung.cCoef_eq_zero_first_rung`) while the deficit is at least `½ ∫ v²` (`zetaDeficit_two_ge`).
- NEG + TEST (2026-11-21, intake `RH.LevelPencil`, `plans_2026-11-21/level_pencil/`; no `sorry`, standard axioms; quick test
  `scratch/level_pencil.py`): **the levels' pencils, traced and summed over the levels, bound `ζ`'s prime sum only by about `x²`.**
  The cusp trace of `8 − T₂²` is `≥ 5p − 65` and `≥ 0` at every `p ≥ 2` from the characters alone (`pencilRHSZ_nonneg`: no bound of
  Ramanujan used). Summed with the Riesz weight, `7·Gz(x) ≤ 5 Σ_{p≤x} log p (x/p − 1)(p − 1) + …` (`gz_le_of_pencils`), measured
  `0.357 x²` against `Gz(10⁷) = 27.9` and the level door's `x^{1/2+ε}`. The mass form of every odd Hecke combination is positive
  definite (least eigenvalue 0.875 for odd `m ≤ 105`), so every traced pencil has that leading term.
- TEST (2026-11-21, `plans_2026-11-21/exponent_lower/`): **the level witness in exponent form is not a lower bound of `ζ`'s
  deficit.** At rung 1 it is the Hecke form; where prime powers enter the two differ by at most 30 %; the ratio to the deficit is
  1.3 … 5.5 on single windows from `x = 25`, `c_max` 2.7 … 153 and unstable in `N`, the difference version negative.
- PROVED (2026-11-21, intake `RH.ExponentLadder`, `RH.ExponentLevels`, `RH.ExponentDeficit`, `RH.ExponentEveryLevel`,
  `plans_2026-11-21/closed_polynomial/`; no `sorry`, standard axioms): **the exponent form.** For any pair `a, b` the ladder's
  doubling `t ↦ t² − 2` is a law of the exponents (`pw_double_norm`); the Hecke deficit at rung `x` is the rung `2x` (`deficit_eq`),
  and summed over a level it is the number of points over the field with `P^{2x}` elements minus Weil's lower bound
  (`sum_deficit_eq_points`, `deficitTrace_eq_points`; level 167: `71 = 20 − (−51)`); at every prime level, every Hecke prime and
  every rung, given the twenty FLT statements of `ramanujan_every_level`, each eigenvalue is `2√ℓ cos θ` and its rung
  `2ℓ^{x/2} cos(xθ)` (`rung_every_level`). Drawn on the torus of the angles at 2 and 3 and in the cube of the angles at 2, 3, 5 with
  every cusp form of the 58 certified levels and `ζ`'s zeros on their one line (`dag/viewer/new.html`).
- PROVED + COND (2026-11-21, intake `RH.ClosedPolynomial`, `ClosedCerts.lean`): `Φ₂(X, X) = −(X − 8000)(X − 1728)(X + 3375)²` and
  `Φ₄(X, X)` by `ring`; the Hasse criterion of `j = 1728` at every prime `≥ 5`; those of `j = 8000`, `−3375` are `sorry` for all
  primes (each needs Deuring's criterion) and kernel-checked at the 58 certified levels, as are the coin formulas of rungs 1 to 3.
- PROVED (2026-11-21, intake `RH.HodgeKernel`, `plans_2026-11-21/hodge_kernel/`; no `sorry`, standard axioms): the Weil form is the
  pole-free form with the kernel of `ξ` removed (`weilForm_eq_H0`, `H0_kernel_self = −½`); its open inputs `HodgeIndex` and
  `RelPositive` are each equivalent to Weil positivity (`hodgeIndex_iff_stability`).

### 2026-12-13 — the Weinberg angle as a walk count (Tom: "what if its walking.. hopping based on walk count based on class", "run the walk count test against the weinberg running"; receipt `compute/receipts/2026-12-13_weinberg_walk`)

- NEG + TEST (2026-12-13, `compute/sage/weinberg_walk/`): the thesis's `sin²θ_W = Tr(B₂(167)³)/(3·7²) = 34/147` (Ch7 §7.6.2) as
  a walk count that runs with the shtuka's dimension. Three rules fixed before the run (thesis `Tr(A³)/147`, return chance
  `Tr(A³)/(hN³)`, matter share `(Tr(A³) − N³)/Tr(A³)`): on the genus at `p = 2` none is near 0.23 in rank 8 or 16 (16737, 1, 0;
  2.4×10¹¹, 0.50008, 0.00016), so nothing runs like `sin²θ_W`; on the class graphs `B₂(N)`, primes `N < 400`, the closed
  3-hop count takes 17 values with no drift in `N` (Eichler's trace formula), and 34 occurs at `N` = 103, 167, 223, 271. 34/147
  is 0.0000725 from 0.23122 (2.4 × ±0.00003). Single-step version already refuted: ym_gap `WickAngle.no_integer_rung`. Rank 24
  not run (Niemeier `T₂` spectrum not sourced).

- TEST + NEG (2026-12-13, receipt `compute/receipts/2026-12-13_weinberg_phi_running`; Tom: "would it be a phi^?", "it doesn't ahve
  the vaccume corrections", "they will be higher dimenasional fix phi^"): `φ⁻³ = √5 − 2 = 0.236068` is not a measured
  `sin²θ_W` (16σ from the low-energy 0.23867, about 160σ from the Z-pole 0.23122; with it `M_W = M_Z √2/φ = 79.70` GeV against
  80.37). The leading-log running (checked: 0.23862 at `μ → 0` against 0.23867) crosses it at `μ* ≈ 3.7–3.8` GeV, in the
  charmonium region; evidence only if the picture fixes that scale on its own. The fixed eight-dimension correction
  `φ⁻³ − φ⁻¹¹ = 0.231043` misses the Z pole by 5.9σ.
- TEST (2026-12-13, same receipt; Tom: "go back to boosted and dilation yes you will get + - alternatiing", "it will converge to
  the wineberge"): the alternating corrections `φ⁻³ − φ⁻¹¹ + φ⁻¹⁹ − ⋯` sum exactly to `φ/7 = (φ/2) sech(4 log φ) = 0.2311477`
  (the expansion of the time dilation of the boost `4 log φ`; `φ⁴ + φ⁻⁴ = 7`). It misses the Z-pole `0.23122 ± 0.00003` by 2.4σ
  and lies under the lowest point of the running curve (which rises above `M_Z` and below it), so no scale reaches it at leading log.
- TEST + NEG (2026-12-13, receipt `compute/receipts/2026-12-13_neighbour_exchange_coupling`; Tom: "Neighbour exchange is
  coupling"): the rank-16 genus's equilibrium one-way exchange flux `π_E π_D · gap16(p)/N(p)` (mass weights by reciprocity,
  `π_E π_D = 0.242586`) runs 0.2293 (p = 2), 0.2392 (p = 3), 0.2422 (p = 5) → 0.2426. Its range contains the measured
  running of `sin²θ_W` (0.2312 → 0.2387), but no prime matches: p = 2 is 64σ under the Z pole, p = 3 is 3.2σ over low energy.
- TEST + NEG (2026-12-13, receipt `compute/receipts/2026-12-13_class_gauge_bridge`; Tom: "Yes, build it"): the one-link SU(2)
  class law `e^{2β cos θ} sin²θ` has spin-½ ratio `r1(β) = I₂(2β)/I₁(2β)` (to 6.7e−16), and the coupling `β*(q)` with
  `r1(β*) = sech(½ log q)` is 12.98 (q = 2), 5.456 (3), 2.780 (5), 2.023 (7), 1.433 (11), 0.0885 (Δ, 2¹¹), 0.0313 (2¹⁴), inside
  the Lean bounds of `RH.ClassGaugeBridge.couplingStar_bounds`. NEG: `β*(2)` is not the SU(2) deconfinement crossover
  `β_W ≈ 2.30` (time extent 4): 25.97 in the plaquette normalisation, 4.33 for a 4D link with all six staples aligned. At the
  crossover every link sits below `β*(2)` (`r1 ≤ 0.8934 < 0.9428`).

### 2026-12-14 — OpenAI's ERH tensor watched beside LevelZ's one integer (Tom: "have we dug into that code and watched what happens", "Yes, run it", "sage math"; receipt `compute/receipts/2026-12-14_tensor_watch`)

- TEST (2026-12-14, `compute/sage/tensor_watch/`, POSITIVE): where LevelZ's linear loss sits and what in OpenAI's comparison
  replaces it. Their tensor (spec in the receipt's `SPEC.md`) is a written-down 0/1 centered label tensor (`View Plane E`,
  `View.withFinal`, `gain`) at `m = b^J ≥ 2^100000`, priced by existence-only `H`, `J`, `P_p` (Theorem A.1, compactness), so
  only the pieces every price must agree on were computed.
  - (A) The linear loss sits at moduli comparable to `x`: 93 % (flat) to 99.7 % (sin) of the rounding part of `E` comes from
    `q > x/4`; `E/(mx) → 0.0773 = γ − ½` (flat), `0.0092` at `x = 3242` (sin).
  - (B) The same Vandermonde as their two-leg tensor (Smith invariants `k!`) satisfies their product formula with total
    `≈ 1.28 N/log N` against real size `≈ N log N`: `1.5e−6` of the integer's count at `N = 20000`. One tensor without powers
    does not remove the loss.
  - (C) In the band `(x, 3x]` the integer's column multiplicity `⌊j/p⌋` keeps ½ of `log 3` per unit degree (a constant loss of
    `0.599`; `p μ_p` = 2/3, 4/9, 0 across the band), while Dwork's coefficients have `v(λ_k) ≥ k(p−1)/p²` at every power
    (exactly `k/(p−1)` for `k < p`; checked exactly, and in `ℚ(π)`), so the tag's band loss is `(2/3)/x`.
  - (D) The digit gain is exactly `A log q` per output for the residue `Y₁ − B` (or `Y₁ − B^m`), exactly 0 for `Y₁`.
  - (E) Per output, their ledger's loss `(m + A) log 3 − m S` stays in `[1.3, 3.0]` while the count `m S` grows. Loss/count is
    `3.3e−4` at `X = 10⁸` and falls like `1/m`. The integer in the band has loss/count `2 log 3X − 1`, growing; Tom's door has
    `(γ − ½)/(log x − 1 − γ)`. At Tom's windows (`x ≤ 20000`) Tom's ratio is still the smaller (`9.3e−3` against `2.5e−2` at
    `x = 20000`); the ledger passes it between `10⁵` and `10⁶` by that formula, not measured. `√X (S − log 3) ∈ [−1.26, 0.07]`:
    no excess at the true primes.
  - Read: the loss goes away at the primes comparable to `x`, where the integer's floor `⌊j/p⌋` becomes Dwork's linear
    `k(p−1)/p²` (a real-valued price over `ℚ(π)`, read through powers), with multiplicity `m` from Frobenius at `q` on `m`
    factors rather than from a column index `≈ m p`. The `m` tags per band prime are their kernel-checked theorem
    (`arithmeticBound`), not measured here.

### 2026-12-14 — Tom's physics against OpenAI's ERH machinery (Tom: "how does my physics work tie to this now", "can you write this up and test it please"; receipt `compute/receipts/2026-12-14_tensor_physics`; write-up `intake/raw/plans_2026-12-14/tensor_physics/NOTES.md`)

- TEST (2026-12-14, `compute/sage/tensor_physics/`, POSITIVE), with the joins proved in Lean
  (`RH.TensorPhysics`, `Vendor/Whole/Dec14/TensorPhysics/TensorPhysics.lean`, 15 theorems, standard axioms):
  - **The ½.** `m ≤ √X = 2·rungSpin (X + 1)` (`m_le_rungSpin`), and the tensor ledger's loss/count is about `3/√X`
    (`tensor_watch`).
  - **The band is one period of the boost.** A fundamental band has log-length `2·rapidity q`, the log of the horizon
    ratio of rung `q + 1` (`band_eq_horizon_ratio`). Measured: over a whole dilation period the band carries `log 3` to
    within `1.37/√(X/s)` at the true primes (`X = 10⁴ … 10⁷`, growth at most 5 % per decade).
  - **The pressure.** OpenAI's Bose density is the Bose–Einstein series (`axis_eq_tsum`). At `2η` it is `csch²η/4`, beside
    `κ = sech²η` (`kappa_and_bose`). Their Bose potential at `log q` is the bosonic primon mode `−log(1 − q^{−s})`
    (`potential_primon`), and the record's fermionic primon factor is a difference of two of them
    (`fermion_eq_bose_sub`).
  - **Dwork.** `π^{p−1} = −p` with `p − 1 = 2(r₊ − r₋)` at rung `p + 1` (`dwork_rung`). Measured: `π ∈ ℚ_p(ζ_p)` for
    every `p ≤ 31`, while globally `ℚ(π) = ℚ(ζ_p)` only at `p = 2, 3`.
  - **The digit.** `b^m = b` in `ZMod q` (`scale_digit_frobenius`).
  - Untested readings: tags as chemical potentials; Dwork on the sinh side of the Frobenius pair, `FrobTorus` on the
    cosh side. The pressure with tags was not computed.

### 2026-12-14 — the pressure with tags and the chemical potentials (Tom: "compute the pressure with tags and the chemical potentials"; receipt `compute/receipts/2026-12-14_tag_pressure`)

- TEST (2026-12-14, `compute/sage/tag_pressure/`, POSITIVE), with four more theorems in `RH.TensorPhysics` (19 in all,
  standard axioms):
  - **A tag is a chemical potential.** On one Bose mode, local valuations `v d ≥ κ d` put the local pressure below
    OpenAI's `potential t (a + λκ)` (`local_le_shifted`).
  - **The saving is the chemical potential times the Bose occupation** `tail` (`saving_bounds`).
  - **The Boltzmann bound.** If `k R ≤ log C(ℓ, k)` then `k/ℓ ≤ e^{1−R}` (`boltzmann_fraction`).
  - **Measured:**
    - Dwork's slope `(p−1)/p²` is sharp along `k = p^j`; at the printed points `v(λ_{p^j}) = p^j(p−1)/p² + 1/(p−1)`.
    - One wire with one Dwork tag keeps its exact local pressure below the shifted geometric pressure at all 72 grid
      points.
    - At band primes the effective chemical potential is exactly `λ log p/(p−1)`, `p²/(p−1)²` above the certified
      `μ_p`; `μ_p` is the deep-occupation limit. The saving is `μ_eff × occupation` to the printed digits.
    - At the real band primes (`q = 3`, `X = 10⁴ … 10⁸`) each prime carries `m(p−1)/p² log p`, which sums to `mS`. The
      net against the archimedean energy is `R = −2.86, −2.96, −2.24, −2.15, −2.37`, so `e^{1−R} = 23–52` constrains
      nothing at the true primes.
  - Not computed: multi-tag local pressure, OpenAI's actual multi-clause Bose systems, the exchange term.

### 2026-12-14 — several tags in the pressure (Tom: "Yes, multi-tag"; receipt `compute/receipts/2026-12-14_multi_tag`)

- TEST + NEG (2026-12-14, `compute/sage/multi_tag/`, PARTIAL):
  - **Proved and measured:** tags add only for separated factors. `n` factors with their own Dwork phases, locked to the
    same power, give `n` times the chemical potential (`RH.TensorPhysics.local_le_shifted_tags`, standard axioms; now 20
    theorems). Measured, below `G(a + nμ_p)` at all 144 grid points, and exactly `n` times the one-tag value at the band
    primes (0.97–1.04 at `p ≤ 7`).
  - **The shortcut gives one tag.** One phase raised to the `n`-th power (`θ^n`) carries one tag: `p²/(p−1)²·μ_p` at
    the band primes for every `n`, and the same slope as `θ` to six digits for `p ∤ n`. It fails the `n`-tag test at
    every point for `p ≥ 5`.
  - **The cap holds.** `m d_p < 1` at every `X = 10⁴ … 10⁸` (about `0.8/√X`).
  - **NEG** (hypotheses refuted on this grid):
    - "exactly `n`" holds only at band primes;
    - at `p = 2, 3` the shortcut passes the `n`-tag test with few quanta occupied, where `d/(p−1) ≥ n d d_p` for
      `n ≤ p²/(p−1)²`; its slope still gives one tag;
    - powering the phase by a multiple of `p` does not give slope `≥ 1` (`0.34 < 3 d_p` at `p = 3`). It is not the
      paper's multiple-of-`p` rule, which concerns a signal in `pR`.

### 2026-12-14 — deep occupation at p = 2, 3 (Tom: "run the deep occupation test at p = 2, 3"; receipt `compute/receipts/2026-12-14_deep_occupation`)

- TEST + NEG (2026-12-14, `compute/sage/deep_occupation/`, POSITIVE):
  - **The shortcut fails at depth.** At depth (`a` down to 0.001, `λ` down to 0.01, `⟨d⟩` up to 364), one phase raised
    to the `n`-th power (`θ^n`) fails the `n`-tag test wherever its slope is below `n d_p`. It fails at 13/18 points at
    `(p, n) = (2, 3)`, 10/18 at `(3, 2)`, 10/18 at `(3, 3)` and 18/18 at `(3, 4)`, with excess up to 0.81, 0.50, 0.54
    and 1.10.
  - **Where it passes.** `(2, 2)` and `(2, 4)` pass at every depth: there `θ^{2^j}` has slope exactly `2^j d_p`.
  - **Everywhere else it is one tag.** The shortcut stays below the one-tag pressure, and the separated product below
    `G(a + nμ_p)`, at all 144 points.
  - **Dwork's slope is reached** to `6·10⁻⁵` at depth (`K ≈ 2·10⁴`).
  - This settles `multi_tag`'s low-occupation passes at `p = 2, 3`: they were the shallow grid.
  - **NEG** (two details of the hypothesis):
    - the failures begin at `⟨d⟩` of order `p` (2.4–2.7 at `p = 2`, below 7.1 at `p = 3`), not "well above `p²`";
    - the excess settles at `λ ≥ 0.1`, but is still rising at `λ = 0.01`.

### 2026-12-14 — the paired-rows separation system, and Alpöge's piece (Tom: "compute the paired-rows separation system and then have what are we bringign form levents RH as the peice"; receipt `compute/receipts/2026-12-14_paired_rows`; reading `intake/raw/plans_2026-12-14/tensor_physics/ALPOGE_PIECE.md`)

- TEST (2026-12-14, `compute/sage/paired_rows/`, POSITIVE):
  - **The separation itself.** OpenAI's separation identity and the factorisation of the phases hold. They are proved in
    Lean (`RH.TensorPhysics.separate_phases`, `separate_exp`; 23 theorems, standard axioms), and checked coefficientwise
    through degree 9.
  - **The pairing costs a carry count.** The paired rows' coefficient `π^r/r!` has valuation `s_p(r)/(p−1)`, the base-`p`
    digit sum (`pair_coeff_valuation`). So their local and geometric pressures differ by a carry count, measured exactly by
    the digit product as `t·(R_H − R_P) = ½ log(t/e₀) + κ_p` (`κ₂ = 0.11047`, constant to five digits to `t = 10¹²`).
    Lemma r:pairrows's `O(t^{−1} log t)` therefore has constant `c/2`.
  - Post hoc: `κ_p` wobbles with period `log p` in `log t` (`±0.4` at `p = 1009`).
  - **The archimedean twin, for Alpöge's side.** The code chain `codeMat m` is exactly orthogonal (Hadamard gap 0) with
    depth `v₂ = m·2^{m−1}`. Vandermonde rows lose `≈ 0.44 N² log N`.
- READING (`ALPOGE_PIECE.md`), what we bring from Alpöge's RH:
  - **In use:** the Galois side, grh-compact (the glued genus's descent chain; rank-16 holonomy still has two open
    statements).
  - **His statements:** ERH ⇔ `CriticalLine` + `NoZeroRightOfOne`.
  - **For OpenAI's mechanism:** his near-orthogonal lifted period rows (`LinkS`), with inert-place depths and a period
    height. That is the archimedean twin of the paired rows. Its shape is proved over ℤ (`LiftAux`), and its node
    `lift_on_windows` is open. His tree is not in this checkout.

### 2026-12-14 — the two proofs on one shtuka (Tom: "okay its done can you explore way to stitch the two togethr e.g. a stuhuka and links my new physics thesis"; receipt `compute/receipts/2026-12-14_proof_stitch`; map `intake/raw/plans_2026-12-14/proof_stitch/NOTES.md`)

- LEAN (`RH.ProofStitch`, 20 theorems, standard axioms; in the tree at `Vendor/Whole/Dec14/ProofStitch/`):
  - Alpöge's `New.zeros_on_line New.grh` is OpenAI's `DirichletCriticalLine`, the node their route reaches only through
    the open `HeckeOfDirichlet` (`dirichletCriticalLine_of_alpoge`).
  - With OpenAI's `CriticalLine` in, Alpöge's ERH statement is exactly `NoZeroRightOfOne`
    (`alpogeERH_iff_noZeroRightOfOne`).
  - The shtuka picture takes `CriticalLine` from OpenAI and the GRH root from Alpöge (`shtuka_picture_proved`). Its
    open nodes are now only the genus at odd primes, `DeligneDelta` (or the 5040 mend), `DeligneBound` and `LehmerTau`.
  - The Kerr picture, the inner horizon `½` of every rung and the twists mod 5040 hold with no hypothesis.
  - A Gauss sum mod `p` is the Satake point `√p e^{iθ}` on the spin circle of rung `p + 1` (`gaussSum_on_spin_circle`).
- TEST (2026-12-14, `compute/sage/proof_stitch/`, POSITIVE):
  - OpenAI's tag value `θ(1)` is a primitive `p`-th root of unity with `θ(1) ≡ 1 + π`.
  - Gross–Koblitz holds with their `π`: `G_a = −π^a Γ_p(a/(p−1))` (`p ≤ 13`, all `a`, convention `ω^{−a}`).
  - Stickelberger: `v_p(G_a) = a/(p−1)`, and the quadratic Gauss sum is at `½`.
  - The Weil index's sign is `1` or `i` as `p ≡ 1` or `3 mod 4` (`p ≤ 1000`).
  - So OpenAI's tag slope and the Gauss sums of Alpöge's Weil representation are one scale.
- OPEN:
  - `NoZeroRightOfOne`.
  - The matter seam: grh-compact's `sphericalCompat_std` to `UnitaryHolonomy5040`. NEGATIVE as a definitions match
    (read the same day, `NOTES.md` §6). His theorem is for `U(n)` over a CM `E ⊇ μ₅₀₄₀`; the record's genus is over
    `ℚ(√-D)`, and his base change cannot start there. His traces are approximate at most Frobenii, exact only as roots at
    spherical places. The shtuka does not need it: `DeligneDelta ℓ` weaves rank 16.
  - Gross–Koblitz in Lean (no p-adic `Γ` in Mathlib).

### 2026-12-14 — the Hecke angle law against Wilson beyond spin ½ (Tom: "Put it all in"; receipt `compute/receipts/2026-12-14_hecke_angle_law`)

- TEST + NEG (2026-12-14, `compute/sage/hecke_angle_law/`, NEGATIVE): the one-link Wilson law at β*(q) (`r1(β*) = sech η`)
  equals the Hecke edge `(k + 1)/B_k(η)` at spin ½ only, by construction. At every q = 2, 3, 5, 7 and k = 2..6 it is below,
  by −0.28 % (q = 2, k = 2) to −75 % (q = 7, k = 6). The Hecke angle law is SU(2) Haar with one adjoint letter
  (`RH.HeckeAngleLaw`), not a Wilson law (`plancherel_ne_wilson`).

### 2026-12-14 — the lepton mass ratios against invariant gaps (Tom: "test the invariant gaps for the lepton mass ratios"; receipt `compute/receipts/2026-12-14_lepton_invariant_gaps`)

- TEST + NEG (2026-12-14, `compute/sage/lepton_invariant_gaps/`, NEGATIVE): at the thesis's levels (e 197, μ 263, τ 349),
  216 fixed rules (six statistics of the gaps `q + 1 − λ` of `T_q`, q = 2, 3, powers ±½, ±1, ±2) give no lepton ratio within
  1 %; the null over all prime levels in [101, 601] expects 0.015 chance hits. The rank-24 over rank-16 spectral gap is
  `(1 + p¹¹ + τ(p))/(1 + p + p² + p³)` (135 at p = 2, 4435 at p = 3), no lepton ratio. Structural: under Ramanujan every gap
  at q lies in `[(√q − 1)², (√q + 1)²]`, so two gaps differ by at most `coth²(η/2)` (34 at q = 2), below mμ/mₑ = 207.

### 2026-12-14 — the shell door: the twist mod 5040 lives at 2, 3, 5, 7 (Tom: "what abou the overlapping fields shells 2,3, 5", "Yes, build it"; notes `intake/raw/plans_2026-12-14/shell_door/NOTES.md`)

- LEAN (`RH.ShellDoor`, 20 theorems, standard axioms; in the tree at `Vendor/Whole/Dec14/ShellDoor/`):
  - A Dirichlet character mod 5040 trivial on the four shells is trivial.
  - Inertia at `p ∈ {2, 3, 5, 7}` acts on `ζ₅₀₄₀` by a unit of the `p`-shell.
  - For `ρ` unramified at `p`, its twist by `χ` is unramified at `p` exactly when `χ` is trivial on the `p`-shell.
  - At most one twist mod 5040 is unramified at the four shell primes.
  - The tear `ρ ⊗ χ₋₃` is ramified at 3.
- NEGATIVE, overlapping fields: fields containing `ζ₅₀₄₀` cannot fix the twist however they overlap, because their
  intersection contains `ℚ(ζ₅₀₄₀)`.
- OPEN:
  - `ShellInertia` (inertia fills each shell; classical, not in the record).
  - The existence of an extension unramified at the shells.
  - Schur's lemma for the twists, needed to reach `fabric_rank16`.

### 2026-12-14 — Ogg on the shtuka, and in the rings (Tom: "Ogg to the shtuka", "the rings", "put the rings in lean"; receipts `compute/receipts/2026-12-14_ogg_shtuka`, `2026-12-14_ogg_rings`; notes `intake/raw/plans_2026-12-14/ogg_shtuka/NOTES.md`)

- LEAN (`RH.OggShtuka`, 20 theorems, standard axioms; in the tree at `Vendor/Whole/Dec14/OggShtuka/`):
  - The shtuka's operator at its own prime (`heckeAt (ssGenus …) p`, Frobenius on the supersingular places) is the
    identity exactly when the flip is trivial. Otherwise it has an odd vector. This holds at every level, on the general
    genus, with no Brandt matrix.
  - In the FLT tree's rings: `x² = −p` is a trace-zero element of reduced norm `p`. Through the Čerednik–Drinfeld
    matching, a curve's endomorphism ring contains `√−p` exactly when its maximal order does.
  - Ogg (flip), Ogg in rings and Deuring's Frobenius criterion are nodes. The doors give the flip and the rings at Monster
    and non-Monster primes, and the two readings as one condition.
- TEST (2026-12-14, `compute/sage/ogg_shtuka/`, POSITIVE):
  - The flip is trivial exactly at the 15 Monster primes, for every `p ≤ 9999`.
  - Its odd sector has dimension `genus X₀(p)⁺`. It is the Fricke-even forms, with root number `−1` (`p ≤ 600`).
  - The Brandt matrix at `p` is the flip. At 167 the odd sector is the golden pair.
  - Root-number `−1` curves of prime conductor occur only off the Monster primes.
  - Run 1 was stopped: its count left out `j = 0, 1728`. The fix is recorded in RUN.md.
- TEST (2026-12-14, `compute/sage/ogg_rings/`, POSITIVE):
  - The number of endomorphism rings containing `√−p` equals the number of `j ∈ 𝔽_p`, at every `5 ≤ p ≤ 1200`.
  - All rings contain `√−p` exactly at the Monster primes. The rings without it come in Frobenius-swapped pairs.
  - A quick test before the receipt used the right orders (all the same order) and was discarded.

### 2026-12-14 — the Deuring door (Tom: "Yes, Deuring door", "is that not already there?"; `intake/raw/plans_2026-12-14/ogg_shtuka/NOTES.md` §5)

- READING: most of Deuring is in the record.
  - Every maximal order is a supersingular endomorphism ring: the FLT input statement, imported as a statement.
  - The class set ≃ the supersingular places at level 1: the FLT input statement.
  - Frobenius on places is the Frobenius twist of the curve: proved.
  - Čerednik–Drinfeld: proved.
  - Not there: Deuring's Frobenius criterion, and the other half (every supersingular ring is a maximal order).
- LEAN (`OggDeuring.lean`, 4 theorems, standard axioms): `OggRings` follows from Ogg on the curves, Deuring's Frobenius
  criterion, the record's Deuring statement and the other half (`oggRings_of_deuring`). The Frobenius twist raises `j` to
  the `p` (`j_frobeniusTwist`).

### 2026-12-14 — the shtuka's flip at composite level, against the Monster (Tom: "run the composite level moonshine test yes explore what we have already to connect"; receipt `compute/receipts/2026-12-14_moonshine_levels`; notes `intake/raw/plans_2026-12-14/moonshine_levels/NOTES.md`)

- TEST (2026-12-14, `compute/sage/moonshine_levels/`, MIXED):
  - The record's flip at level `N` is Aricheta's count `(n − f)/2 = genus X₀(Np)⁺ᵖ − genus X₀(N)` (270 of 270 pairs).
  - At all 64 genus-zero levels `N ≤ 120` of `X₀(N)⁺`, the shtuka's rationality primes are the primes whose Fricke
    element commutes with the Monster's class of order `N`. 49 has no class, and no prime reaches past order 119.
  - NEG as proposed: the label `X₀(N)⁺ ↔ NA` failed at 16, 28 and 33. Other classes match there (16B/C, 28B/C/D,
    33B). The literature gives 28B = `28+`.

### 2026-12-14 — Atkin–Lehner on the shtuka (Tom: "Yes, Atkin–Lehner"; `intake/raw/plans_2026-12-14/ogg_shtuka/NOTES.md` §6)

- LEAN (`OggAtkinLehner.lean`, 11 theorems, standard axioms):
  - The FLT tree's Atkin–Lehner automorphism `w_s` (`SSLevelDatum`) squares to the identity, since the level-`N`
    function field is generated by `j` and `j(Nτ)`. So it is an involution of the supersingular places.
  - For any group commuting with an involution, the invariant odd vectors are nonzero iff some orbit moves.
  - On the shtuka, the operator at `p` has a nonzero `w_s`-invariant odd vector iff not every supersingular point of
    `X₀(N)/w_s` is `𝔽_p`-rational. That is the condition measured in `moonshine_levels`.
  - Left as a hypothesis: Frobenius commutes with `w_s` on places. Proved the same day (Tom: "Yes, prove it"):
    both orders send `j ↦ j(sτ)^p` and `j(Nτ) ↦ j(Mτ)^p` (`frob_comm_atkinLehnerPerm`).

### 2026-12-14 — Frobenius is an involution of the supersingular places (Tom: "Yes, go after it"; `intake/raw/plans_2026-12-14/ogg_shtuka/NOTES.md` §7)

- LEAN (`OggFrobInvolution.lean`, `OggFrobCD.lean`, 7 theorems, standard axioms):
  - On the class set, the shift by a uniformiser `π` with `π·π = p·u` squares to the identity.
  - The FLT tree's prime-Hecke theorem says the Hecke matrix at the ramified prime is that shift.
  - The record's Čerednik–Drinfeld theorem says Frobenius on the supersingular places is that matrix. So Frobenius is
    an involution, under the Čerednik–Drinfeld data.
  - The shtuka's flip theorems (at `X₀(N)` and on Atkin–Lehner quotients) now hold with no hypothesis on Frobenius.

### 2026-12-14 — the stitch, what the repo has (Tom: "you should see what else we have in the repo to prove this", "get back to stiching please"; `intake/raw/plans_2026-12-14/proof_stitch/NOTES.md` §7)

- LEAN (`AlpogeAtRat.lean`, 3 theorems, standard axioms): Alpöge's ERH statement holds at `ℚ`, from OpenAI's `CriticalLine`
  and Mathlib's `ζ(s) ≠ 0` on `Re s ≥ 1`. So does `NoZeroRightOfOne` at `ℚ`.
- READING, the stitch's open nodes:
  - `NoZeroRightOfOne` beyond `ℚ` and `HeckeOfDirichlet`: not in the repo.
  - `DeligneDelta`, `DeligneBound`, `CountCL`, `WardBalanced16`: cited, not in the repo.
  - `LehmerTau`: Lehmer's conjecture, open; no repo module states `τ(p) ≠ 0`.
