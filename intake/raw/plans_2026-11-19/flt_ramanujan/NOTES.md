# Ramanujan at every prime from the FLT tree on Prove2me (2026-11-19)

Tom: "since we have the FLT at the same pin.. can we use the Shimura–Taniyama–Weil conjecture"; "yeah ramamjan at any
prime and psotitivty"; "serach FLT ... more caefully ... its often called something"; "with the family groups from ym
and the codes we could prove it".

## What was looked up, and where

- Local copies first, by every name in the chain and their stems (`toricMonodromyPart`, `cartierAnchor`,
  `ssHeckeFamilyC`, `frobeniusQuadratic`, `heckeOperatorsCommuteBar`, `qExpFrobeniusPushforwardModL`,
  `reductionQExpModL`, `reductionInputsQExpModL`), in `Vendor/FLT`, `intake/raw/prove2me_fetch`, the thesis copies and
  every other file of the repository. Here: step 1 (`Vendor/FLT`, `HeckeMatch.lean`), step 4
  (`prove2me_fetch/ModularCurve/`), and the definition `frobeniusQuadratic` (`Def_HeckeGalois_EichlerShimura`).
  Not here: steps 2, 3, 4′.
- Then Prove2me by exact name and by keyword (`scratch/fetch_names.py`, GET only; records in `scratch/p2m/`,
  searches in `scratch/p2m_search/`). Every theorem below is there, status Proved, Mathlib `0df444a`. Their axioms were
  not printed here (they are not imported).

## The chain, as the Lean statements say it

| step | theorem (Prove2me, Proved) | what it states | hypotheses still to supply |
|---|---|---|---|
| 1 | `CerednikDrinfeld.ssHeckeMatrixC_apply_eq_classSetHeckeMatrix_primeHeckeSet_of_forall_toValuationSubring_eq_comap_moduliPlace` (also in `Vendor/FLT`) | the supersingular Hecke matrix is the class-set (Brandt) matrix | its `forall_toValuationSubring_eq_comap_moduliPlace` (not read this pass); Deuring at level one is `CerednikDrinfeld.exists_classSet_equiv_ssPlaces_one_kernelIdealSet_of_rationalEndSubring` (not read) |
| 2 | `ModularCurve.exists_cartierAnchor_toricMonodromyPart_ssHeckeFamilyC` | for `Lp = L·p`, `p ∤ L`: the toric part of `JZero Lp` at `p` is, Hecke-equivariantly, `Hom(X_Σ, κ̄ˣ)` with `X_Σ` the degree-zero lattice on the supersingular places; `T_ℓ` acts through the transpose of `ssHeckeFamilyC`, whose row sums are `ℓ + 1` for `ℓ ∤ Lp`. This is `φ` of `dag/plans/2026-11-07_weil_eichler_chain.md` | `ModularPolynomialData p` with `KroneckerCongruence`; integrality of both degeneracy maps at every `ℓ` (`hlegs`); `Fintype (ssPlaces p L κ)`; a valuation subring over `p` with residue characteristic `p` (none looked for yet) |
| 3 | `ModularCurve.frobeniusQuadratic_tateModule_jZero` | `σ² − T_ℓ σ + ℓ = 0` on the `r`-adic Tate module of `JZero N`, `σ` a Frobenius at `ℓ ∤ N r` | `HeckeOperatorsCommuteBar N`, proved: `ModularCurve.heckeOperatorsCommuteBar` |
| 3′ | `ModularCurve.frobeniusQuadratic_tateModule_jH` | the same on `JH M H`, with the diamond operator | `HeckeDiamondInputsHAll M H`, proved: `ModularCurve.heckeDiamondInputsHAll` |
| 4 | `ModularCurve.exists_monic_aeval_qExpFrobeniusPushforwardModL_torsion_eq_zero_norm_root_eq_sqrt` | over `K = K̄` of characteristic `ℓ`: a monic `P ∈ ℤ[X]` of degree `2g`, `P(0) = ℓ^g`, kills Frobenius on the prime-to-`ℓ` power torsion of `Pic⁰`, every complex root has `‖z‖ = √ℓ` | `hF` (a separating transcendental): supplied by 4′c; `IsAlgClosed`, `CharP` for the residue field (not looked for) |
| 4′a | `ModularCurve.reductionQExpModL_gammaH_smul_of_isFrobeniusAt` | reduction of `JH M H` mod `ℓ` takes `σ` to Frobenius | `ReductionInputsQExpModL`: 4′c |
| 4′b | `ModularCurve.eq_zero_of_reductionQExpModL_gammaH_eq_zero_of_nsmul_eq_zero` | reduction is injective on torsion prime to `ℓ` | the same |
| 4′c | `ModularCurve.exists_transcendental_and_reductionInputsQExpModL_gammaH_of_not_dvd` | `hF` and `ReductionInputsQExpModL` for every `ℓ ∤ M` | — |
| bridge | `ModularCurve.pic0Congr_jH_top_jZero_galois_hecke_diamond_compat` | `JH M ⊤ ≃ JZero M` (by `Pic0.congr`) commutes with Galois, takes `T_ℓ` to `T_ℓ`, kills the diamonds | `heckeDiamondInputsHAll` (proved), `heckeInputsAlong_of_prime` (proved), `hF : xHFunctionFieldBar M ⊤ = modularFunctionFieldBar M` (not found under `xHFunctionFieldBar_top`; not searched further) |

Caveat read off `heckeOperatorsCommuteBar`'s statement: `heckeOperatorAlong` is `α_* β^*` when its input package
`HeckeInputsAlong` exists and the zero map otherwise. Step 2 rules the zero map out on the toric part (it ties `T_ℓ` to a
matrix with row sums `ℓ + 1`), and `heckeInputsAlong_of_prime` supplies the package.

## The finish (not on Prove2me; to be written)

From 3: `T_ℓ = σ + ℓσ⁻¹` on the Tate module, so `T_ℓ` commutes with `σ` and every eigenvalue of `T_ℓ` is `α + ℓ/α`
with `α` an eigenvalue of `σ`. From 4 + 4′ + bridge: `P(σ) = 0` there, so `|α| = √ℓ` in every complex embedding,
`ℓ/α = ᾱ`, and the eigenvalue is `2 Re α ∈ [−2√ℓ, 2√ℓ]`. From 2: the Tate module of the toric part is a `T_ℓ`-stable
piece on which `T_ℓ` is the supersingular matrix on `X_Σ`, so every eigenvalue of that matrix on the degree-zero
lattice lies in `[−2√ℓ, 2√ℓ]`, at every prime level `p` (`L = 1`) and every prime `ℓ ≠ p`. With 1 this is the Brandt
matrix `B_ℓ(p)` on its cusp space.

## The door (compiled; `RamanujanFromWeil.lean`, `sh test.sh RamanujanFromWeil`, axioms in `AxiomsCheck.out`)

`RH.FLTRamanujan`, 14 theorems, all on `[propext, Classical.choice, Quot.sound]`, no FLT import:

* `realPoly P ℓ` is the resultant in `X` of `P(X)` and `X² − YX + ℓ`; `realPoly_root`: every complex root of `P` of norm
  `√ℓ` ⇒ every complex root of `realPoly P ℓ` real, `|y| ≤ 2√ℓ`.
* `realPoly_aeval_eq_zero`: on any abelian group, `σ` onto, `σ² − Tσ + ℓ = 0`, `P(σ) = 0` ⇒ `realPoly P ℓ (T) = 0`.
* `norm_sq_le_of_aeval_eq_zero`, `ramanujan_of_aeval`: a self-adjoint (mass-balanced) operator killed by such a
  polynomial on a vector satisfies `‖Au‖² ≤ 4q‖u‖²` there.
* **`ramanujan_of_weil`** `(F : YangMills.HalfStepFamily ι) (P) (hP : P.Monic) (hq) (hroots) (hkill) : F.Ramanujan`.
* **`ramanujan_of_eichlerShimura_weil`**: the same from `σ, T` on any abelian group with `hES` (FLT step 3), `hPσ` and
  `hroots` (FLT steps 4, 4′ and the bridge), and `htransfer` (FLT steps 1 and 2: every integer polynomial killing `T`
  kills the family's count on the mass-zero vectors).

What it still needs: the FLT theorems brought in and applied to `JZero p` (`G` its `r`-power torsion, `r ∉ {p, ℓ}`),
and `htransfer` written from step 2 (the toric part's `r`-power torsion is `Hom(X_Σ, μ_{r^∞})`, which separates the
lattice) with step 1 and the masses of the class set. The statements of the nine FLT theorems need 63 definition
modules from Prove2me (540 KB; `scratch/def_closure.json`); the proofs' closure is being fetched.

## The instantiation (Tom: "prove it"): what each hypothesis becomes

Target: for every prime `p` (`M = 1`, `q' = p`, an auxiliary prime `s ≠ p`) and every prime `ℓ ≠ p`,
`(familyOf ℓ (T₂ ℓ) … wV …).Ramanujan`, with `T₂ ℓ y x` the `α_*β^*` correspondence on the supersingular places.

| hypothesis | supplied by (Prove2me, Proved, `0df444a`) |
|---|---|
| `hsymm`, `hcol`, the toric `ε₂` | the degeneracy duality theorem above |
| its `HeckeInputsAll`, `HeckeOperatorsCommuteBar` | `ModularCurve.heckeInputsAlong_of_prime` (any field, level, prime), `ModularCurve.heckeOperatorsCommuteBar` |
| its `Fintype (ssPlaces …)` | `ModularCurve.ssPlaces_finite` |
| `hES` on `G` = the `r`-power torsion of `J₀(p)`, `r ∉ {p, ℓ}` | `ModularCurve.frobeniusQuadratic_JZero` (`FrobeniusQuadratic`: `σσx − T_ℓσx + ℓx = 0` on `r`-power torsion, `ℓ ∤ N r`), with `smulCommClass_JZero_of_heckeOperatorsCommuteBar` |
| `hPσ`, `hroots` | step 4 (Weil for `X_H` mod `ℓ`), 4′ (reduction), the `JH ⊤ ≃ JZero` bridge: its `hF : xHFunctionFieldBar M ⊤ = modularFunctionFieldBar M` not yet found |
| `htransfer` | `ε₂` and `exists_hom_ne_zero` (here); `κ̄` algebraically closed: `ModularCurve.inertiaField_comap_incl_and_surjective_and_isAlgClosed_residueField` (to read) |
| a Frobenius `σ` at `ℓ`, a valuation ring over `p` | `FrobeniusDensity.exists_isFrobeniusAt_conj_mem_of_le_ker`, `ExtCitation.exists_isFrobeniusAt_apply_primeLocalToGlobal` (to read: the `ExtCitation` namespace may be a cited input); a valuation ring over `p`: not yet found |
| `hT` (entries `≥ 0`) | the correspondence of a single place is effective: not yet looked for |

The masses are Eichler's: `ModularCurve.sum_inv_placeWidth_eq_eichlerMass_of_ssPlaces`.

## Where ym's code goes in

`ym_gap_newer/LatticeClasses.lean`: `HalfStepFamily` (`q`, `count`, `mass`, `ward`, `balance`) and
`HalfStepFamily.Ramanujan` (`Σ mᵢ (Σⱼ countᵢⱼ uⱼ)² ≤ 4q Σ mᵢ uᵢ²` on mass-zero `u`), with `contracts`, `poincare`,
`dissipation_ge` from it. The finish gives the spectral bound; `balance` makes `count` self-adjoint for the masses, so the
quadratic form is the square of that bound: that is the step from the finish to `HalfStepFamily.Ramanujan` at every
`(p, q)`. `ward` is step 2's row sums. Masses and `balance` at every level are in the FLT tree (Tom: "isn't the
reflection"): `CerednikDrinfeld.exists_cartierAnchors_degeneracyDuality_jZero_ssPlaces_correspondence_arithFrobC_restrictAlong_placeWidthChar`
(Proved, `0df444a`) gives, at level `M q'` (`q'` prime, `q' ∤ M`), the supersingular matrices `T₂ ℓ` (the `α_*β^*`
correspondence) with `wV i · T₂ ℓ i j = wV j · T₂ ℓ j i` for `ℓ ∤ M q'` (`wV = placeWidthChar`, positive), column sums
`ℓ + 1`, `T₂ q'` the Frobenius permutation (an involution on the supersingular places: the flip), all `T₂ ℓ` commuting
(ym's `Flip167` at every level), and the toric part of `J₀(M q')` as `Hom(X_Σ, κ̄ˣ)` Hecke-equivariantly. Its inputs
`HeckeInputsAll`, `HeckeOperatorsCommuteBar` and the finiteness of the supersingular places are still to be supplied.
In Lean here: `familyOf ℓ T hT w hsymm hcol` (count `Tᵀ`, mass `1/w`) and `familyOf_ramanujan` (Weil's polynomial
killing `T` on the degree-zero lattice ⇒ `(familyOf …).Ramanujan`), compiled, standard axioms.
`Level167Curves.lean` identifies the supersingular `Φ₂` correspondence at 167 with `B₂(167)` by computation: a
check of step 1 at one level and one prime.

## What it reaches

Ramanujan at every prime and every prime level, so the pencil and walk positivity of every level (`poincare`, the
sealed `ramanujan_of_metric`). It removes the "58 certified levels" restriction from the Brandt routes. It does not
change their open inputs: the Brandt-tower and Brandt-site doors still need `hconv` (`dag/STATE.md` §4, kind 3), and
`ζ` sits on the photon line of each level, not in the cusp space this bound is about.

## Files

`scratch/fetch_names.py` (read-only lookup), `scratch/p2m/*.json` (the records above), `scratch/p2m_search/*.json`
(keyword searches: `ramanujan`, `two_mul_sqrt`, `heckeEigenvalue`, `deligne_bound`, `ramanujanPetersson`, `brandt`,
`hasse_bound`, `characterLattice`, `RPLib`, `Wt2RP`, …; no composed bound for `J₀` or a Brandt matrix was found;
`RamanujanPetersson.*` there is a separate project with open statements; the `RPLib_*` definitions were not read).

## On the FLT statements as hypotheses (2026-11-19, `FLTRamanujanLevels.lean`; `sh build_inputs.sh`, then `sh test_inputs.sh FLTRamanujanLevels`)

`RH.FLTRamanujan.Levels`, 11 theorems, all on `[propext, Classical.choice, Quot.sound]` (`AxiomsCheckInputs.out`). Every
FLT theorem is a hypothesis, a proposition `RHIntake.FLTInputs.<Stem>` stating it:
fifteen from `plans_2026-11-16/brandt_ramanujan/FLTInputs/` (toric part, Hecke commutativity, Galois–Hecke commutation,
Eichler–Shimura, Weil mod `ℓ` with its three reduction statements and the field of `X₀(p)`, a Frobenius over each prime,
algebraically closed residue fields, Kronecker, the two legs integral), and five from `FLTWidthInputs/`, generated by
`mk_width_inputs.py` from the Prove2me statements in `scratch/width_src.json`:
`placeWidthChar_mul_correspondence_heckeAlphaC_heckeBetaC_single_comm_of_prime` and
`placeWidthChar_mul_correspondence_heckeBetaC_heckeAlphaC_single_apply_eq_of_prime` (the balance),
`one_le_placeWidthChar_of_mem_ssPlaces` (the masses), `Divisor.correspondence_single`, `hasPrincipalDivisors_charLDegeneracyRoof`; a sixth, `ssPlaces_nonempty`, is used by the cascade levels below.
Their one definition not under `Vendor/FLT` is `FLTDefs/Def_ModularCurve_PlaceWidthChar.lean` (the Prove2me copy, imports
rewritten as `vendor_flt.py` does); it goes under `Vendor/FLT/Definitions` when vendored. The big duality theorem is no
longer used.

* `ssHeckeMatrixC_apply`: FLT's matrix `ssHeckeMatrixC` (the one the toric part acts by) is the `(β, α)` correspondence on points.
* `ssHeckeMatrixC_balance`: `w(y) B(y,x) = w(x) B(x,y)` for the widths `w = placeWidthChar p 1`.
* `ramanujan_every_level`: every prime `p`, every prime `ℓ ≠ p`: the half-step family with count `B(ℓ)ᵀ`, mass `1/w`
  satisfies `HalfStepFamily.Ramanujan` (the toric kill through `RHIntake.BrandtRamanujan.weil_jZero_of_flt`,
  `aeval_normPoly_eq_zero_of_torsion`, `aeval_eq_zero_on_lattice`; the family through `familyOf`, `familyOf_kill` and
  `ramanujan_of_normPoly`).
* `flt_site_sq_le_four`: the site bound `(λ/√2)² ≤ 4` for an eigenvector of `B(2)ᵀ` at every odd prime level.
* `rh_of_flt_sites`: the Brandt-sites door at every odd prime level through the sealed
  `RH.ConnectLeeYang.rh_of_siteProd_approximants`; open input `hconv` (not RH-free: it is the convergence to `Ξ`).
* `rh_of_flt_sites_vitali`: the same through the sealed `RH.VitaliLeeYang.rh_of_siteProd_approximants_vitali`; open
  inputs `hbd` and `hseg`, as in `RH.BrandtSites.rh_of_brandtCert_sites_vitali`.

Which other doors take this (read from the Lean, 2026-11-19): in `dag/routes.jsonl` the only doors whose proofs use a
Ramanujan bound are `RH.BrandtSites.rh_of_brandtCert_sites` and `_vitali` (through `RH.FillM8.BrandtCert.ramanujan_sq`);
both now run at every odd prime level here. The ferromagnet doors need only nonnegative symmetric couplings; the Banach
doors (`rh_of_brandt_banach`, `rh_of_congruence_banach`) take `CascadeLevel`s from `RH.EsTower.LevelData`, whose `hodge`
is Perron–Frobenius (no Ramanujan); the `RH.BrandtTower` doors (Eichler Gram sectors, `WiringAuto.door_505/506/521/522`,
`rh_of_brandt_hilbertPolya`, `rh_of_brandt_realisations`) use the tower only as a positive or self-adjoint form. The
lemmas that use Ramanujan (`BrandtCert.pencil_hodge`, `lap_gap_two`, `ihara_rh`, `BrandtTower.pairing_bound_prime`,
`prime_pow_norm_bound`, `KreinLanger.ham_cusp_bounds`) are used by no door. Not read: the body of
`rh_of_brandtSystem_windowMap`, the `RicciHorth` clip doors in full.

## Cascade levels at every odd prime (2026-11-19, `FLTCascadeLevels.lean`, `sh test_inputs.sh FLTCascadeLevels`)

Tom: "Yes, build them". 7 declarations on `[propext, Classical.choice, Quot.sound]` (`AxiomsCheckCascade.out`). The eleven
FLT statements the levels need are one hypothesis, `FLTLevelInputs` (toric part, Kronecker, the two legs integral,
algebraically closed residue fields, the correspondence on a point, the two width statements, positive widths,
principal divisors, and `ssPlaces_nonempty`, the sixth statement of `FLTWidthInputs/`). No Ramanujan bound enters.

* `ssHeckeMatrixC_col_sum`: the column sums of `B(ℓ)` are `ℓ + 1` for every prime `ℓ ≠ p` (the toric part).
* `fltBrandtFacts`, `fltLevelData`: `RH.EsTower.LevelData` on the supersingular places mod an odd prime `p`, masses
  `1/placeWidthChar`, the one Hecke prime `2` with matrix `B(2)ᵀ`, `fr` the identity (no door here reads `F`).
* `fltLevel`: its `toCascadeLevel` (`hodge` by Perron–Frobenius, as for the certified levels).
* `photonPerp`, `photonPerp_orth`: vectors projected off the photon meet the door's `horth`.
* `rh_of_flt_banach`: the sealed `RH.Plans.DoorWiden.rh_of_brandt_banach` on the FLT levels with projected vectors;
  `rh_of_flt_banach_heckeClip`: the sealed `RH.RicciHorth.rh_of_brandt_banach_heckeClip` with Hecke prime `2`. Open
  input of both: `hbanach`, the contraction of `−B_k(U, U) − weilForm n g` along the levels.

Whether each proposition is FLT's elaborated type is checked only when they are discharged (the full kernel check).
The earlier form, on the FLT statement modules imported with their `sorry`, is `FLTRamanujanLevels_onStatements.lean`
(with `test_flt.sh`). The fetched proof closure (3995 theorems, 429 definitions) is `.lake/fltram_crawl_state.json`
(gitignored).

## The FLT pencil on the one-prime deficit door (2026-11-19, `FLTDeficitLatch.lean`, `sh test_inputs.sh FLTDeficitLatch`)

Tom: "Yes, build it". The other session's sealed `RH.BrandtLatch.riemannHypothesis_of_deficit_limit`
(`Vendor/Whole/Nov19/BrandtLatch.lean`) takes any forms nonnegative on pole-free windows converging to `ζ`'s deficit at one
prime `q`, `4q·W(v) − W(T_q v)`, and gives `RamanujanAt q`, then RH (`RH.BoundGivesHeat.riemannHypothesis_of_ramanujanAt`).
2 theorems on `[propext, Classical.choice, Quot.sound]` (`AxiomsCheckDeficit.out`):

* `fltPencil hα hβ p q A u = 4q·Σ u(a)²/w(a) − Σ (Σ_b B(q)(b, a) u(b))²/w(a)`, `w = placeWidthChar p 1`, `B(q)` FLT's
  supersingular Hecke matrix on the supersingular places mod `p`.
* `fltPencil_nonneg`: `0 ≤ fltPencil` when `Σ u/w = 0` and `q ≠ p` (it is `HalfStepFamily.Ramanujan` of
  `ramanujan_every_level` at `q`, rewritten with its masses and counts).
* `rh_of_flt_deficit_limit`: odd primes `p k ≠ q`, maps `Φ k y` from windows to mass-zero vectors on the supersingular places
  mod `p k`, and the FLT pencils at `q` converging to `ζ`'s deficit at `q` on pole-free windows: RH. No Brandt tower is
  used (the latch's `riemannHypothesis_of_pencil_limit` needs one). Open input: `hconv`, the convergence, as in the latch.
