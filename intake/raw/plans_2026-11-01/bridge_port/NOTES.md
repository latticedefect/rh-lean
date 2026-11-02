# bridge_port: Tom's OpenAI bridge, copied and fixed at rh-lean's pin (2026-11-01)

Tom: "I made the bridge", "so pull that stuff in"; then HalfChain (clean lemmas only) and "how they build on openai's
riemann lemmas as well". Intake files, not lake targets, nothing committed. Pin: Lean v4.33.1, Mathlib 0df444a.

**Source used.** The intake copy `intake/raw/openai_bridge/lean/OAI/` is byte-identical to
`new-physics/openai-math/lean/OAI/Bridge/` (@ 1929cbe2b, Lean v4.34.1) for every file ported here except
`HalfChain/ParametersCentralBudget.lean`, where the new-physics copy is newer and is the one used. OpenAI's own
`DirichletL/{Supremum,Continuation}.lean` are taken from new-physics (they are not in the intake copy).

## Files and axiom lines (each checked with `lake env lean`, one file at a time)

| file | contents | `#print axioms` (as printed) |
|---|---|---|
| `GramPhotonSplit.lean` | whole module: `photon`, `inner_eq_photon_add_cusp`, `norm_sq_cusp`, `photon_energy_le`, `norm_inner_le_split`, `low_bound_of_split`, `low_exponent_of_split` | `inner_eq_photon_add_cusp`, `norm_sq_cusp`, `low_exponent_of_split`: `[propext, Classical.choice, Quot.sound]` |
| `VisibleZeros.lean` | `NegPlaneG` (from PontryaginPencil §5) + VisibleZeros: `exists_dual_vectors`, Sylvester lemmas, `offline_pair_negPlane`, `no_offline_of_noNegPlane`, `LevelZeroSum`, `visible_on_line_of_noNegPlane` | all four: `[propext, Classical.choice, Quot.sound]` |
| `ArgumentPrinciple.lean` | whole module (Mathlib only), read end to end | all nine (`rectIntegral_inv_sub` ... `two_pi_I_inv_mul_rectIntegral_mul_logDeriv_entire`): `[propext, Classical.choice, Quot.sound]` |
| `KappaRH.lean` | `llc/urc/reflectFn` (LevelExplicit), `evAt/hPairHalf/comb/evLin` (PhotonLevelExplicit), KappaRH §2: `QΞf`, `zerosΞf`, `QΞf_eq_zero_sum_partner`, `QΞVf_eq_zero_sum`, `levelZeroSumΞf`, `visible_on_line_of_κf` | `hPairHalf_partner`, `QΞf_eq_zero_sum_partner`, `QΞVf_eq_zero_sum`, `levelZeroSumΞf`, `visible_on_line_of_κf`: `[propext, Classical.choice, Quot.sound]` |
| `HalfChain.lean` | OpenAI `Supremum` + `Continuation` (whole), HalfChain `Supremum` + `Continuation` (whole, θ = ½), `exists_central_budget_half` | all seven printed: `[propext, Classical.choice, Quot.sound]` |
| `Connect.lean` | new: `re_star_dotProduct_mulVec`, `index_le_one_of_noNegPlaneG`, `pfSpan_of_noNegPlaneG` | both theorems: `[propext, Classical.choice, Quot.sound]` |

`KappaRH.lean` and `Connect.lean` import siblings compiled with
`lake env lean -R intake/raw/plans_2026-11-01 -o .lake/bridge_scratch/bridge_port/<M>.olean intake/raw/plans_2026-11-01/bridge_port/<M>.lean`
(for `ArgumentPrinciple`, `VisibleZeros`), then
`lake env sh -c 'LEAN_PATH=$LEAN_PATH:<repo>/.lake/bridge_scratch lean <file>'`. `Connect.lean` also imports the built
sealed `Theorems.Thm_RH_ConnectWeil_pfSpan_iff_index_le_one`.

Namespaces: `OAI.Bridge.X` -> `RH.Bridge.X`; `OAI.SevenEighths.{Supremum,Continuation}` -> `RH.Bridge.{Supremum,Continuation}`;
HalfChain's θ = ½ copies -> `RH.Bridge.HalfChain.{Supremum,Continuation,Parameters}`. Statements verbatim.

## Drift fixes (v4.34.1 -> v4.33.1): 3, all in `ArgumentPrinciple.lean`, `rectIntegral_mul_logDeriv_of_factor` / `exists_factor_of_finite_divisor`
1. `logDeriv_mul` is stated at the pin for `fun z => f z * g z`, not `f * g`: dropped the `show … = (…) * g from rfl`
   rewrite and passed `(f := …) (g := g)` explicitly.
2. `logDeriv_fun_prod` does not exist at the pin; the same statement is `logDeriv_prod`.
3. `eventuallyEq_codiscreteWithin_iff_forall_eventually_nhdsNE` does not exist at the pin; the step is rebuilt from
   `mem_codiscreteWithin_iff_forall_mem_nhdsNE` (3 lines, same intermediate statement).
Every other file compiled unchanged. (In `Connect.lean`, which is new code, `push_neg` was written as `push Not` to avoid
the pin's deprecation warning.)

## Targets: ported / dropped
1. `offline_pair_negPlane`, `visible_on_line_of_noNegPlane`: **ported**. Cone = `NegPlaneG` + Mathlib. Not ported:
   `visible_on_line_of_noNegPlane_tower` (statement needs `SymmetricLevelTower`).
2. `PhotonLevelExplicit.visible_on_line_of_κ`: **ported in Tom's bare-level form** `KappaRH.visible_on_line_of_κf`
   (same hypotheses with `f` for `T.Ξ k` plus `hpartner`; KappaRH proves `QΞf_eq`, `zerosΞf_eq` by `rfl`). The tower
   form is **not ported**: its statement takes `T : SymmetricLevelTower`, whose `converges` field names OpenAI's
   `HeckeReciprocal.regularizedL η₀` and `E`.
3. `KappaRH.riemannHypothesis_of_kappaOne`: **not ported, for cone size, not for the sorry.** It goes through
   `SymmetricLevels.riemannHypothesis_of_symmetricLevels` -> `PhotonSector.riemannHypothesis_of_photonTower` -> OpenAI's
   Hecke-theta L-function (table below). The import closure of `Hecke/Reciprocal.lean` alone is 310 modules / 194k lines;
   that of `SymmetricLevels` is 2939 modules and does reach `DetectorInverseMarkedField`. Whether the theorem's actual
   dependency touches the golden sorry could not be checked here: the new-physics build is incomplete
   (`Detector/PrincipalRemainderBounds.olean` missing) and building is out of scope. Tom's own wiring report
   (`new-physics/openai-math/lean/scripts/wiring_report.txt`, 2026-11-01 02:07) lists it with `sorry leaves: []`,
   inputs `[STRUCT PreTower]` and `[OPEN KappaOne]`.
4. `GramPhotonSplit.inner_eq_photon_add_cusp`, `norm_sq_cusp`: **ported** (whole module).

## HalfChain: what was taken
HalfChain is OpenAI's detector chain moved to θ = ½ (generated by `gen_half.py`). `riemannHypothesis_half` has 19 sorry
leaves (wiring report). The Euler-region bounds at ½ (`unramifiedClosed_*_region_bound_half`) are `sorry`, so the
"Euler-product bounds at Re s = ½" in `PrincipalSlotEstimate` (`principal_correction_defect_half` and the rest) sit on a
sorry and were **not** taken. Taken (pure trio, no OpenAI decl outside the two small modules above):
- `HalfChain.Supremum.continuationMargin_half`, `_pos_half`, `_le_gap_half`, `continuation_boundary_gt_half`,
  `max_signal_exponents_half`: margin arithmetic for a continuation boundary above ½.
- `HalfChain.Continuation.common_signal_bound_with_margin_half`: two `O(x^a)` bounds give one at the margin exponent.
- `HalfChain.Continuation.nonzero_of_common_signal_half`: **the structural step**: a regularised `L` with a Mellin
  identity `Lreg·M[f] = R·G` and a signal bound at margin gives `L ρ ≠ 0` on `Re ρ > β − margin > ½`. Zero-freeness from a
  signal bound; a different route from the κ theorems (no Gram form), it does not compose with them directly.
- `HalfChain.Parameters.exists_central_budget_half`: the θ = ½ parameter budget (real arithmetic only); useful only to
  someone re-running the half chain.
Not taken: `ParametersHighData(Fine)` (needs OpenAI's 6-module parameter cone, 463 lines, low value), and everything in
`Detector/`, `PrimeRows/`, `Hecke/`, `Moments/`, `Dictionary/`, `Nonvanishing`, `PrincipalSignalComparison` (OpenAI's
300-module detector cone and/or the θ = ½ sorries).

## Dependency map: Tom's bridge theorem -> OpenAI lemma(s) used -> status
| bridge theorem | OpenAI lemmas used | status |
|---|---|---|
| `offline_pair_negPlane`, `visible_on_line_of_noNegPlane` | none (Mathlib) | ported |
| `visible_on_line_of_κf`, `ArgumentPrinciple.*` | none (Mathlib) | ported |
| `GramPhotonSplit.*` | none (Mathlib) | ported |
| `HalfChain.Continuation.nonzero_of_common_signal_half` | `Continuation.common_signal_bound` (two big-O bounds give the max), `nonzero_of_regularized_signal` (Mellin identity + identity theorem: `L ρ = 0` contradicts `R ρ·W ρ ≠ 0`), `signalMellin_analytic`, `gaussianMultiplier_analytic/_ne_zero`; `Supremum` margin lemmas | all sorry-free (2 modules, Mathlib-only imports, nowhere near `DetectorInverseMarkedField`); **ported** |
| `riemannHypothesis_of_kappaOne` (via `riemannHypothesis_of_photonTower`) | `HeckeReciprocal.regularizedL` (`regularizedLatticeL / 6`, the Hecke-theta continuation), `regularizedL_eq` (`= (s−1) L(χ,s)` off 0, 1), `LFunction_ne_zero_of_one_lt_re`, `HeckeDirichlet.character`, `HeckeDirichlet.LFunction_eq_dirichlet_product` (`L(η₀,s) = ζ(s)·(…)`), `CMTower.riemannHypothesis_of_zeta_ne_zero` | sorry-free per Tom's wiring report; not checked here; cone too large to copy (Hecke theta: 310 modules); **not ported** |
| `HalfChain.riemannHypothesis_half` | `riemannZeta_ne_zero_of_seven_eighths_lt_re_half` (whole θ = ½ detector chain) | 19 sorry leaves; **not ported** |

## Connections to rh-lean
- **Proved:** `Connect.index_le_one_of_noNegPlaneG`: if the complexified form `z̄ᵀ M z` of a real matrix has no `NegPlaneG`
  plane, every real plane has a nontrivial `v` with `vᵀ M v ≥ 0`. `Connect.pfSpan_of_noNegPlaneG`: with `M = gram x φ`
  this gives `PFSpan x φ` through the sealed `RH.ConnectWeil.pfSpan_iff_index_le_one`. So the bridge's κ ≤ 1 hypothesis,
  read on the Weil Gram, lands on rh-lean's photon-free positivity (the "physical states positive" of
  `paths/KreinGuptaBleuler.lean`, whose `physical_span_iff_index_one` is the same sealed statement).
- **Left:** the converse (real index ≤ 1 ⟹ no complex negative plane) needs `gram x φ` symmetric plus an inertia
  argument; not a one-liner. Door 1's `NoNegPlane x y` (function level, `Aq`) to the matrix form needs `Aq` bilinear in
  the coefficients (Door 1 has `Aq_lin2`); not done. `KappaOne` to KreinGuptaBleuler: `KappaOne` is not ported, and it is
  about zeros of a level `Ξ_k` (argument principle), not the Weil form on windows, so there is no one-line link.
  Composing `visible_on_line_of_κf` with rh-lean would need a `LevelZeroSum` for Mathlib's ζ (an entire level, e.g.
  `ξ`), which neither tree has.
