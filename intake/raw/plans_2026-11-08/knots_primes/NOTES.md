# knots_primes — Connes–Consani, "Knots, primes and class field theory", against the live path (2026-11-08)

Tom: "save the paper read it extract the math into lean and compare it with the proof we are workin gon".
Paper: `literature/papers/connes2026knotsprimes.pdf` (Contemp. Math. 842 (2026) 105–132, doi 10.1090/conm/842/16852), read
in full, pp. 105–132. Lean: `KnotsPrimes.lean` (25 theorems, no `sorry`, standard axioms; `KnotsPrimes.out` is the
`lake env lean` output). Compile: `lake env lean intake/raw/plans_2026-11-08/knots_primes/KnotsPrimes.lean`.

## The target
`dag/ROUTES.md` §1: the one open statement on the live path is `RH.Stitch.TransferStep.widen_core`: for `n ≥ 2`,
`PFLevel n` and a photon-free window `g` at level `n + 1` give `0 ≤ weilForm n g` (`widen_core_iff`: the same as
`PFLevel (n + 1)`).

## What the paper shares with our proof, tested in Lean
The paper has one formula that enters Weil's explicit formula, in its introduction (p. 106): the place `v` contributes the
trace of the kernel `δ(y − λx)`, `∫ δ(x − λx) dx = 1/|1 − λ|`, on the transverse space of the periodic orbit `C_v`.
`KnotsPrimes.lean` §A computes that trace at each place and matches it to our sealed Weil form, term for term:
- Real place: `trace_real` (`∫ φ(x − λx) dx = |1 − λ|⁻¹ ∫ φ`). In the half-density normalisation and summed over the sign
  group `{±1}`, `realTrace(λ) = |λ|^{1/2}(1/|1 − λ| + 1/|1 + λ|)`. At `λ = e^{−u}` it equals the sealed Lévy density:
  `levy_density_hasSum`, `Σ_n 2e^{−(2n+½)u} = realTrace(e^{−u})`. `levyTerm g n` is the `n`-th summand against
  `‖g‖² − A_g(u)` (`levyTerm_eq`, by `rfl`).
- `p`-adic place: off the unit sphere `|1 − u|_p = max(1, |u|_p)` (`padic_norm_one_sub`), so on the shell `|u|_p = p^{−m}`
  the half-trace is `p^{−|m|/2}` (`padic_halfTrace`). The orbit `C_p` has length `log p`. Its `m`-th winding carries
  `log p · p^{−|m|/2} = Λ(p^{|m|})/√(p^{|m|})` (`orbit_weight`), the `primeComb` coefficient. The windings `±m` carry the
  same weight (`orbit_two_windings`): that is the `2` in `−2·primeComb`.
- Together: `primeComb_eq_orbits` (`primeComb x g = Σ_{n≤x} w(n) A_g(log n)`, `w` the orbit weight) and
  `weilForm_eq_places`, the sealed `weilForm_eq_ground_state` written place by place:
  `W_x(g) = 2M₀² + E_∞(g) + Σ_{n≤x} 2w(n)(‖g‖² − A_g(log n)) + (k(0) − 2Σ_{n≤x} w(n))‖g‖²`.
Not done here: the interchange `levyEnergy g = ∫_{u>0} realTrace(e^{−u})(‖g‖² − A_g(u)) du` (Σ∫ = ∫Σ). The pointwise
identity is proved; the integrated one needs the summability that the vendored `arch_eq_levy` proof derives internally.

## What that says about `widen_core`
Every jump term is nonnegative: the local trace densities are positive (`orbitWeight_nonneg`; the sealed `levyTerm_nonneg`
and `combEnergy_nonneg`). The only negative term is the mass `(k(0) − 2Σ w(n))‖g‖²`. On photon-free windows (`M₀ = 0`),
`PFLevel x` is therefore the inequality `E_∞(g) + C_x(g) ≥ (2Σ_{n≤x} w(n) − k(0))‖g‖²` (the docstring of the sealed
ground-state identity says the same). The paper gives both sides a geometric meaning: jump energies along the periodic orbits
and along the archimedean point. It bounds neither side. It contains no inequality, estimate or positivity statement, and
nothing in it bears on the widening `n → n + 1`. In the semilocal language of its §4, the level-`x` windows see only the
windings `p^m < x` (the window's `A_g` vanishes beyond `log x`). Raising the level widens the test functions and adds no
orbit (the sealed `weilForm_succ_eq`), and §4 treats a fixed `S` only.

For `widen_core`, the paper's contribution is a dictionary, now checked in Lean: our sealed ground-state form is the
explicit formula as a sum of local traces over the places of `ℚ`.

## Every route (`dag/ROUTES.md` §2, read hypothesis by hypothesis, 2026-11-08)
Tom: "WIDDEN CORE IS NOT THE ONLY ROUTE HERE". The first version of this note judged only `widen_core`. Here each door is
named with what the paper, and FLT's abelian Artin reciprocity (anthropics/fermats-last-theorem @ 6e837e75,
`ArtinL.Abelian.exists_narrowRayClassChar_conductor_eq_localValue_u0`, not ported), could give it.
- **Weil form on windows (ζ).** `RH.Stitch.riemannHypothesis_of_widen_core`, `RH.Thesis.PhotonFree.zeta_ne_zero_of_photonFree`,
  `RH.Thesis.Transfer.zeta_ne_zero_of_base_and_transfer`, `RH.Thesis.Fib.zeta_ne_zero_of_golden_induction`,
  `RH.Paths.FirstFailure.rh_of_allLevels`, `RH.Thesis.BanachWiden.riemannHypothesis_of_banach_approx` / `_of_fixedPoint_approx` /
  `_of_ricciScaling_approx`, `RH.ConnectWeil.riemannHypothesis_of_matrices`,
  `RH.NaturalOfMeasure.riemannHypothesis_of_density` / `_of_measure`, `RH.Thesis.Throat.zeta_ne_zero_of_throat_gram`,
  `RH.Window.zeta_ne_zero_of_definite_double` / `_of_golden_fold` / `_of_krein_double` / `_of_photon_double` /
  `_of_square_plus_nonneg`, `RH.GoldenFold.zeta_ne_zero_of_linearGoldenFold`, `RH.Wire.riemannHypothesis_of_weil_eq_onLine`,
  `RH.Hammer.WeilCohnElkies.riemannHypothesis_of_magic2` / `_of_magicE` / `_of_magicP` / `_of_magicP_hodge`,
  `RH.ZQSwitch.Rung.riemannHypothesis_of_rungMagic`, `RH.RiemannRochAttack.rh_of_weilRR` / `rh_of_weilRRQ`,
  `RH.HodgeRealisation.rh_of_hodgeRealisation`, `RH.NaturalHodge.rh_of_natural` / `rh_of_natural_even`,
  `RH.NaturalHodgeWiring.riemannHypothesis_of_windowRealisation_tower`, `RH.DoorCascade.rh_of_curveTowerLimit`,
  `RH.HornWick.rh_of_door` / `rh_of_shedIsWeil`, `RH.Horn.rh_of_hornLimit`, `RH.Thesis.BornHeight.riemannHypothesis_of_construction`,
  `RH.CascadeBridge.rh_of_cascadeBridge`, `RH.WLevel.rh_of_wCascade`, `RH.Companion.companionUnitary_imp_leaf` /
  `_imp_mathlibRH` / `_imp_thesisRH`, `RH.WeilParity.riemannHypothesis_of_sectors`,
  `RH.ConnectLeeYang.riemannHypothesis_of_evenSector'`, `RH.PencilGaps.riemannHypothesis_of_eichlerGram_sectors`,
  `RH.Shot.zeta_ne_zero_of_weil_positivity`. Every one needs a positivity, a realisation or a decomposition of `W_x` (or of
  Weil's distribution) on windows. The paper gives the place-by-place form (`weilForm_eq_places`). A reading only: the
  Companion doors' `heckeW p g = √p (g(· + log p) + g(· − log p))` is the half-density scaling by `p^{±1}`, the generator of
  `C_p`. Nothing bounds or realises any of these forms. FLT reciprocity: nothing, since these doors are about `ζ` alone.
- **Operators.** `RH.BerryKeating.Operator.riemannHypothesis_of_berryKeating`, `RH.Shot.rh_of_selfAdjoint`,
  `RH.Shot.zeta_ne_zero_of_HSP` / `_of_hilbertPolya` / `_of_selfAdjoint` / `_of_selfAdjoint_of_noRealZero` / `_of_tower` /
  `_of_transport`. The paper cites the spectral realisation (`H¹(Y_ℚ, η)`, [CM] Thm 4.116) but builds no operator and no
  self-adjointness; its `K`-theory is topological. Nothing.
- **Limits of zero-free or real-rooted approximants.** `RH.ConnectLeeYang.leaf_of_leeYang_stages` / `rh_of_deBruijn_sequence` /
  `rh_of_leeYang_approximants` / `rh_of_realRooted_polynomials` / `rh_of_siteProd_approximants`,
  `RH.ConnectRuelle.rh_of_leeYang_ising_approximants` / `rh_of_leeYang_ising_diagonal` / `rh_of_primon_stages` /
  `rh_of_xiIsLeeYangLimit`, `RH.Hurwitz.riemannHypothesis_of_zeroFree_limit`,
  `RH.LeeYangHurwitz.riemannHypothesis_of_leeYang_stages`, `RH.Thesis.Polya.rh_of_realRooted_near_zero`,
  `RH.Hammer.DeBruijnWired.RH.Plans.FillM13.rh_of_lambdaT_le_zero`, `RH.Hammer.JensenClosed.RH.Jensen.rh_of_jensen_hyperbolic`.
  The stages' bound `a(p)² ≤ 4p` is Ramanujan's, which is not in the paper (FLT's Hasse and Eichler–Shimura route was
  tested 2026-11-07). Nothing.
- **Euler products and prime-sum towers on `Re s > ½`.** `RH.DeepRH.zeta_ne_zero_of_primeSum`, `RH.DeepRH.zeta_pole_corrected_door`,
  `RH.Shot.zeta_ne_zero_of_eulerProduct_converges`, `RH.Shot.zeta_ne_zero_of_goldenEulerProduct` (`ζ·L(χ₅)`),
  `RH.PhotonSector.riemannHypothesis_of_photonTower` (`(s − 1)ζ·L(χ₋₃)`), and the open
  `RH.PhotonRenorm.riemannHypothesis_of_renormalized` and `RH.SymmetricLevels.riemannHypothesis_of_symmetricLevels` (both
  built on the photon `regularizedL`). **This is where the paper touches a route.** For the golden and photon products the
  paper's double cover gives their Euler data. The fibre is `{±1}` and the monodromy at `C_p` is `χ(p)`
  (`chi5_monodromy`, `chiNeg3_monodromy`). The closed lifts of the `k`-th winding weigh `Λ(p^k)(1 + χ(p^k))/√(p^k)`
  (`quadCover_weight`). These are the Dirichlet coefficients of `−(ζ·L(χ))′/(ζ·L(χ))` (`golden_logDeriv`,
  `photon_logDeriv`, on `Re s > 1`). Each door asks for convergence or zero-freeness on `Re s > ½`, and nothing in the
  paper or in FLT reaches below `Re s = 1`.
- **Arithmetic bounds.** `RH.Collab.Mellin.riemannHypothesis_of_twisted_bound`, `RH.Thesis.MoebiusDoor.rh_of_mertensSqrt` /
  `riemannZeta_ne_zero_of_half_lt_re`, `RH.DoorDeBruijn.LiXi.riemannHypothesis_of_li_poly_lower` / `_of_li_subexp_lower` /
  `thesisRH_of_li_poly_lower` / `thesisRH_of_li_subexp_lower`, `riemannHypothesis_of_re_logDeriv_xi_nonneg`. Nothing.
- **Rungs and strips.** `RH.FoldOrbits.rh_of_foldStep` / `rh_of_rungDefinite` / `zeta_ne_zero_of_re_nonpos` /
  `zeta_ne_zero_of_rh`, `riemannHypothesis_of_all_rungs`, `riemannHypothesis_of_collapseRung_two`,
  `RH.RungRoute.riemannHypothesis_of_rungMaps` (open `rungMap_all`), `RH.DimensionCollapse.rh_of_strip`. Its `D = 2` rung,
  `GRHchi4` on `ζ·L(χ₋₄)`, is the `χ₋₄` double cover, covered by the general `LSeries_vonMangoldt_one_add_char`. No zero is
  located.
- **The golden route.** `RH.Golden.zeta_ne_zero_of_goldenRH` with the open `RH.Golden.goldenRH`: `ζ·L(χ₅) ≠ 0` on
  `Re s > ½`, the Dedekind zeta of `ℚ(√5)`. It needs `L(χ₅)` as well as `ζ`, so it is GRH-strength. The paper's double
  cover of `X_ℚ` for `ℚ(√5)` is its geometric home (`golden_logDeriv`). That is the explicit-formula side only.
- **Closed facts and conversions.** `RH.riemann_hypothesis`, `RH.riemann_hypothesis_of_zeta_ne_zero`, `RH.zeta_ne_zero_of_half_lt_re`,
  `RH.Hub.mathlibRH_imp_thesisRH`, `RH.Window.leaf_of_thesisRH`, `RH.P2M.riemannZeta_neg_odd_ne_zero`,
  `RH.Shot.riemannZeta_ne_zero_of_real`, `RH.Thesis.riemannZeta_ne_zero_of_mem_Ioo`, `riemannZeta_ne_zero_re_zero`. Nothing to add.
- **The open Connes–Consani statements.** `RH.Thesis.CC.Skel.sonin_trace_identity` and `eps_form_bound`, on windows with `x ≤ 2`:
  that is the semilocal `S = {∞}`, whose algebra is the paper's global sections `S(ℝ) ⋊ {±1}` (Thm 4.3(3)). The paper
  identifies that algebra and proves neither the identity nor the bound.

**Verdict.** The paper and FLT's Artin reciprocity discharge no hypothesis of any of the doors above, and none of the 8
open statements. The paper meets the routes twice, and both meetings are now proved in Lean:
- the ζ Weil form, place by place (`weilForm_eq_places`);
- the quadratic products `ζ·L(χ₅)`, `ζ·L(χ₋₃)` and `ζ·L(χ₋₄)` through their double covers (§B).

The only abelian fields our routes use are these three quadratic ones. There the factorisation `ζ_K = ζ·L(χ_K)` that
Artin reciprocity supplies is already written into our definitions, and §B ties the cover to it with Mathlib alone. So
the FLT port (767 files) adds nothing that any door needs.

## The rest of the paper, extracted (no bearing on any route)
- §2, the class field functor. Lemma 2.2 for an abstract action (`fiber_transitive`, `stabilizer_eq`, and `free_iff` = (2.8):
  unramified iff `χ(Stab) = 1`). Prop 2.4's arithmetic: `eq_zpow_of_unit_off`, `monodromy_unit`, and
  `monodromy_injective` (`n ↦ pⁿ` is injective into `ℚ_q`, so the linking of `C_p` and `C_q` is nontrivial). Remark 2.13:
  `eq_one_or_neg_one`. Thm 2.9 and 2.12(iv): the mapping torus of multiplication by `g` is `MappingTorus`, and its
  components are the fibres over `G ⧸ ⟨g⟩` (`connectedComponent_eq`). **Checked against Mathlib's splitting in `ℚ(ζ_m)`**:
  `primesOver_eq_components` (`#{primes over p} = #((ℤ/m)ˣ ⧸ ⟨Frob_p⟩)`, from `inertiaDegIn_eq_of_not_dvd`). Cor 2.10:
  `infinite_primes_nontrivial`, from Mathlib's Dirichlet theorem.
- §4. (4.1), the `S`-units are `±∏_{p∈S} p^{n_p}` (`sUnit_eq_prod`). Lemma 4.1 (`factor_iff`). Lemma 4.6 (`crossMat_mul`,
  `diag_aU`). §4.4's hexagon step: `rank K₀(A) = 3` and `K₁(A) ≃ ℤ²` (`hexagon`), from the `K`-groups of the strata given
  as inputs (Lemma 4.5 is not formalisable at the pin: no operator `K`-theory in Mathlib).
- Not extracted: Prop 3.1 (needs Kronecker–Weber, not in Mathlib), Prop 4.2 and Thm 4.3 (the sheaf on `Spec ℤ`), Prop 5.1,
  and the adelic instance of Lemma 2.2 (the stabiliser `∏_{v∈Z(x)} ℤ_v^*` inside `𝔸_ℚ`).

## §C, the golden orbit (Tom: "yes add it test it")
- `golden_halfTrace`: the Introduction's half-density trace `√λ/|1 − λ|` is exactly `1` at `λ = φ⁻²`, because `φ² = φ + 1`.
- `golden_halfTrace_unique`: among `λ = μ⁻²` with `μ > 1`, it is `1` only at `μ = φ`.
- `golden_selberg`: the same identity in Selberg's form, `2 sinh(log φ) = φ − φ⁻¹ = 1`, at length `2 log φ`: the
  translation length of `[[1,1],[1,0]]`, determinant `−1` (the norm `φ · ψ = −1` of the unit), so an orientation-reversing
  element of `PGL₂(ℤ)`, not a closed geodesic of `PSL₂(ℤ)\ℍ`.
- `golden_trace`, `golden_selberg_sq`: its square `[[2,1],[1,1]]` (trace 3, discriminant 5, the shortest closed geodesic of
  `PSL₂(ℤ)\ℍ`) has length `4 log φ` and Selberg denominator `2 sinh(2 log φ) = √5`, weight `1/√5`, not 1.
- The `1` is `φ − φ⁻¹ = φ + ψ = Tr φ`, with `φ⁻¹ = −ψ` from `N φ = −1`: the trace and norm of the unit of `ℤ[φ]`.
- Bearing: none on any door's hypothesis. It is a property of one orbit's weight; it does not touch where zeros lie.

## One reading, not a result
The covers `X_ℚ^χ` are where `L(s, χ)` sits: the monodromy `χ(p)` along `C_p` is the twist `Λ(n)χ(n)/√n` of the prime comb.
A Dirichlet-twisted Weil form would be the χ-isotypic part of the same sum over places. No route in `dag/ROUTES.md` uses a
character twist, and `RH.Collab.Mellin.riemannHypothesis_of_twisted_bound` twists by `t`, not by a character.

## Appendix: the 99 doors of `dag/ROUTES.md` §2 by family (generated from its headers, 2026-11-08)

**Weil form on windows** (44):
- `RH.CascadeBridge.rh_of_cascadeBridge`
- `RH.Companion.companionUnitary_imp_leaf`
- `RH.Companion.companionUnitary_imp_mathlibRH`
- `RH.Companion.companionUnitary_imp_thesisRH`
- `RH.ConnectLeeYang.riemannHypothesis_of_evenSector'`
- `RH.ConnectWeil.riemannHypothesis_of_matrices`
- `RH.DoorCascade.rh_of_curveTowerLimit`
- `RH.GoldenFold.zeta_ne_zero_of_linearGoldenFold`
- `RH.Hammer.WeilCohnElkies.riemannHypothesis_of_magic2`
- `RH.Hammer.WeilCohnElkies.riemannHypothesis_of_magicE`
- `RH.Hammer.WeilCohnElkies.riemannHypothesis_of_magicP`
- `RH.Hammer.WeilCohnElkies.riemannHypothesis_of_magicP_hodge`
- `RH.HodgeRealisation.rh_of_hodgeRealisation`
- `RH.Horn.rh_of_hornLimit`
- `RH.HornWick.rh_of_door`
- `RH.HornWick.rh_of_shedIsWeil`
- `RH.NaturalHodge.rh_of_natural`
- `RH.NaturalHodge.rh_of_natural_even`
- `RH.NaturalHodgeWiring.riemannHypothesis_of_windowRealisation_tower`
- `RH.NaturalOfMeasure.riemannHypothesis_of_density`
- `RH.NaturalOfMeasure.riemannHypothesis_of_measure`
- `RH.Paths.FirstFailure.rh_of_allLevels`
- `RH.PencilGaps.riemannHypothesis_of_eichlerGram_sectors`
- `RH.RiemannRochAttack.rh_of_weilRR`
- `RH.RiemannRochAttack.rh_of_weilRRQ`
- `RH.Shot.zeta_ne_zero_of_weil_positivity`
- `RH.Stitch.riemannHypothesis_of_widen_core`
- `RH.Thesis.BanachWiden.riemannHypothesis_of_banach_approx`
- `RH.Thesis.BanachWiden.riemannHypothesis_of_fixedPoint_approx`
- `RH.Thesis.BanachWiden.riemannHypothesis_of_ricciScaling_approx`
- `RH.Thesis.BornHeight.riemannHypothesis_of_construction`
- `RH.Thesis.Fib.zeta_ne_zero_of_golden_induction`
- `RH.Thesis.PhotonFree.zeta_ne_zero_of_photonFree`
- `RH.Thesis.Throat.zeta_ne_zero_of_throat_gram`
- `RH.Thesis.Transfer.zeta_ne_zero_of_base_and_transfer`
- `RH.WLevel.rh_of_wCascade`
- `RH.WeilParity.riemannHypothesis_of_sectors`
- `RH.Window.zeta_ne_zero_of_definite_double`
- `RH.Window.zeta_ne_zero_of_golden_fold`
- `RH.Window.zeta_ne_zero_of_krein_double`
- `RH.Window.zeta_ne_zero_of_photon_double`
- `RH.Window.zeta_ne_zero_of_square_plus_nonneg`
- `RH.Wire.riemannHypothesis_of_weil_eq_onLine`
- `RH.ZQSwitch.Rung.riemannHypothesis_of_rungMagic`

**Operators** (8):
- `RH.BerryKeating.Operator.riemannHypothesis_of_berryKeating`
- `RH.Shot.rh_of_selfAdjoint`
- `RH.Shot.zeta_ne_zero_of_HSP`
- `RH.Shot.zeta_ne_zero_of_hilbertPolya`
- `RH.Shot.zeta_ne_zero_of_selfAdjoint`
- `RH.Shot.zeta_ne_zero_of_selfAdjoint_of_noRealZero`
- `RH.Shot.zeta_ne_zero_of_tower`
- `RH.Shot.zeta_ne_zero_of_transport`

**Approximant limits** (14):
- `RH.ConnectLeeYang.leaf_of_leeYang_stages`
- `RH.ConnectLeeYang.rh_of_deBruijn_sequence`
- `RH.ConnectLeeYang.rh_of_leeYang_approximants`
- `RH.ConnectLeeYang.rh_of_realRooted_polynomials`
- `RH.ConnectLeeYang.rh_of_siteProd_approximants`
- `RH.ConnectRuelle.rh_of_leeYang_ising_approximants`
- `RH.ConnectRuelle.rh_of_leeYang_ising_diagonal`
- `RH.ConnectRuelle.rh_of_primon_stages`
- `RH.ConnectRuelle.rh_of_xiIsLeeYangLimit`
- `RH.Hammer.DeBruijnWired.RH.Plans.FillM13.rh_of_lambdaT_le_zero`
- `RH.Hammer.JensenClosed.RH.Jensen.rh_of_jensen_hyperbolic`
- `RH.Hurwitz.riemannHypothesis_of_zeroFree_limit`
- `RH.LeeYangHurwitz.riemannHypothesis_of_leeYang_stages`
- `RH.Thesis.Polya.rh_of_realRooted_near_zero`

**Euler products and prime-sum towers** (7):
- `RH.DeepRH.zeta_ne_zero_of_primeSum`
- `RH.DeepRH.zeta_pole_corrected_door`
- `RH.PhotonRenorm.riemannHypothesis_of_renormalized`
- `RH.PhotonSector.riemannHypothesis_of_photonTower`
- `RH.Shot.zeta_ne_zero_of_eulerProduct_converges`
- `RH.Shot.zeta_ne_zero_of_goldenEulerProduct`
- `RH.SymmetricLevels.riemannHypothesis_of_symmetricLevels`

**Arithmetic bounds** (8):
- `RH.Collab.Mellin.riemannHypothesis_of_twisted_bound`
- `RH.DoorDeBruijn.LiXi.riemannHypothesis_of_li_poly_lower`
- `RH.DoorDeBruijn.LiXi.riemannHypothesis_of_li_subexp_lower`
- `RH.DoorDeBruijn.LiXi.thesisRH_of_li_poly_lower`
- `RH.DoorDeBruijn.LiXi.thesisRH_of_li_subexp_lower`
- `RH.Thesis.MoebiusDoor.rh_of_mertensSqrt`
- `RH.Thesis.MoebiusDoor.riemannZeta_ne_zero_of_half_lt_re`
- `riemannHypothesis_of_re_logDeriv_xi_nonneg`

**Rungs and strips** (6):
- `RH.DimensionCollapse.rh_of_strip`
- `RH.FoldOrbits.rh_of_foldStep`
- `RH.FoldOrbits.rh_of_rungDefinite`
- `RH.RungRoute.riemannHypothesis_of_rungMaps`
- `riemannHypothesis_of_all_rungs`
- `riemannHypothesis_of_collapseRung_two`

**Golden route** (1):
- `RH.Golden.zeta_ne_zero_of_goldenRH`

**Closed facts and conversions** (11):
- `RH.FoldOrbits.zeta_ne_zero_of_re_nonpos`
- `RH.FoldOrbits.zeta_ne_zero_of_rh`
- `RH.Hub.mathlibRH_imp_thesisRH`
- `RH.P2M.riemannZeta_neg_odd_ne_zero`
- `RH.Shot.riemannZeta_ne_zero_of_real`
- `RH.Thesis.riemannZeta_ne_zero_of_mem_Ioo`
- `RH.Window.leaf_of_thesisRH`
- `RH.riemann_hypothesis`
- `RH.riemann_hypothesis_of_zeta_ne_zero`
- `RH.zeta_ne_zero_of_half_lt_re`
- `riemannZeta_ne_zero_re_zero`
