# hurwitz_shtuka: `D₄ = Λ₂` as an absolute shtuka at every odd prime, no hypothesis; the doubling run `ℤ² → D₄ → E8` (2026-12-16)

Tom: "Build rank 4". Standing rule: "put it all in the tree".

The Lean is in the tree: `Vendor/Whole/Dec15/HurwitzShtuka/HurwitzShtuka.lean`, module
`Vendor.Whole.Dec15.HurwitzShtuka.HurwitzShtuka`, namespace `RH.HurwitzShtuka`, 803 lines. Pin: rh-lean's (Lean v4.33.1,
Mathlib `0df444a`). Built with `lake build Vendor.Whole.Dec15.HurwitzShtuka.HurwitzShtuka`, no warnings in the file. It
is not yet in `Vendor.lean` (the parent session adds it). `Axioms.lean` here prints the axioms of all 62 theorems and 19
definitions into `axioms.out`: 78 depend on `[propext, Classical.choice, Quot.sound]`, `redP` and `redP_apply` on
`[propext, Quot.sound]`, `e8Exps_eq` on `[propext]`. No `sorry`, no `native_decide`, no new axiom;
`scripts/forbidden-scan.sh` is clean. Plain `decide` (kernel-checked) is used twice, on finite facts: `2eᵢ ∈ D₄`
(`d4_twoSpans`) and the 256 cases of `sameParity_mod_four` over `ℤ/4`. No receipt: there is no numerical claim,
everything is a theorem.

Imports: `Vendor.Whole.Dec14.GaussianShtuka.GaussianShtuka` (which brings `AbsoluteShtuka`, `CdShtuka`, `CodeDescent`,
`ShtukaFamily`) and `Vendor.Whole.Dec14.CdBalance.CdClassOne` (for the citation `hurwitz_classNumberOne`). Neither brings
the grh-compact port: `DecidableEq (Fin 4)` resolves to `instDecidableEqFin` (checked), so `AbsShtukaInf (Fin 4)` here has
the same instance as `GlobalShtuka.lean` forces locally.

## Sources (file:line)

| What | Where |
|---|---|
| `LegModification`, `KneserData`, `kneser_shtuka`, `LegModuli`, `FrobeniusEquation`, `AbsShtuka` | `Vendor/Whole/Dec14/AbsoluteShtuka/AbsoluteShtuka.lean:86, 255, 482, 650, 672, 709` |
| `e8Kneser`, `e8Shtuka` (the template), `castVec`, `castVec_dot`, `e8` | `Vendor/Whole/Dec14/AbsoluteShtuka/AbsoluteShtuka.lean:630, 745, 516, 518, 527` |
| `InfModification`, `AbsShtukaInf`, `e8ShtukaInf`, `e8ShtukaInf_balanced` | `Vendor/Whole/Dec14/CdBalance/CdShtuka.lean:98, 174, 655, 666` |
| `mapLeg`, `realLat`, `discreteTopology_of_int`, `span_top_of_smul_single`, `span_inf_eq_top`, `covolume_scaleLattice`, `relIndex_map_inf_left` | `Vendor/Whole/Dec14/CdBalance/CdShtuka.lean:503, 532, 540, 559, 78, 62, 493` |
| `IntCoords`, `TwoSpans`, `disc_L'`, `infModOf` (the `½ x · y` version; generalised here to any form as `kneserInfMod`) | `Vendor/Whole/Dec15/GlobalShtuka/GlobalShtuka.lean:263, 266, 286, 321` |
| `gaussShtukaInf`, `gaussModuli`, `gaussModuli_eigen` (template), `gaussModuli_frobeniusEquation`, `gaussRep`, `trace_gaussRep`, `chi4Gal_frob`, `gaussCount_cast`, `gaussL_eq_lam` | `Vendor/Whole/Dec14/GaussianShtuka/GaussianShtuka.lean:823, 539, 550, 685, 662, 665, 602, 518, 97` |
| `lam`, `lam_three`, `lam_index`, `lam_not_integral`, `mem_lam_two`, `units_tower` | `Vendor/Whole/Dec14/CodeDescent/CodeDescent.lean:792, 801, 810, 870, 1087, 1108` |
| `redN` | `Vendor/Whole/Dec12/OpenaiErh/ConstructionA.lean:34` |
| `photonCount`, `photonCount_isotropic`, `photonExps`, `hasGaloisRep_photon` | `Vendor/Whole/Dec13/ShtukaRungs/ShtukaFamily.lean:155, 166, 238, 258` |
| `HasGaloisRep`, `e8Neighbours`, `rank8` | `Definitions/Def_U64_GluedGenus.lean:286, 318, 330` |
| `e8Exps`, `diagCyc` | `Definitions/Def_U64_E8Holonomy.lean:121, 97` |
| `trace_diagCyc_frob` | `Theorems/Thm_RH_GluedGenus_trace_diagCyc_frob.lean:38` |
| `globalHolonomy_rank8` | `Theorems/Thm_RH_GluedGenus_globalHolonomy_rank8.lean` |
| `HasGaloisRep.congr_vendored` | `Vendor/Dec12/GluedGenus.lean:101` |
| `classNumberOne_two`, `hurwitzOrder` (cited) | `Vendor/Whole/Dec14/CdBalance/CdClassOne.lean:213`, `Vendor/Whole/Dec14/CdBalance/CdGammaTwo.lean:76` |
| `ZMod.sq_add_sq` (`a² + b² ≡ −1 mod p`) | Mathlib `FieldTheory/Finite/Basic.lean:498` |
| `Finset.card_equiv`, `ZMod.intCast_zmod_eq_zero_iff_dvd` | Mathlib `Data/Finset/Card.lean:415`, `Data/ZMod/Basic.lean:513` |

Searched (`lam 2`, `D4`, `D₄`, `d4`, `Hurwitz`, `fourSq`, `e8V`, `e8Y`, `KneserData`): the only `D₄` lattice object is
`lam 2` (CodeDescent), used. Not used: the theta functions of `D₄` and `E8 = D₄ ⊕ D₄` glued
(`Vendor/Whole/Nov16/HawkingPage.lean:959, 942`), the rung-4 photon `σ₁(p)` (`Vendor/Whole/Nov22/HeckeTouch/RungsTouch.lean:99`),
the Hurwitz order of `CdGammaTwo`/`CdClassOne` (quaternion side, cited) and Seth Schultz's `hurwitzEmbed`
(`Vendor/Whole/Nov08/LatticeCollab/HurwitzOrder.lean:27`, quaternion side). `KneserData` occurs only in `AbsoluteShtuka`
and `GlobalShtuka` (`½ x · y`), both reused. `e8Kneser`'s Lagrange vector does not adapt to rank 4 (it needs
five coordinates `(1, 2f₀, …, 2f₃)` of norm `p²`); the rank-4 vector comes from `ZMod.sq_add_sq` plus a general lift
(`kneserOfIsotropic`), which also covers what `e8Kneser` does by hand.

## The mathematics, checked

Every statement of the brief is correct, and every one is proved except the class number of the lattice genus (data, as
for `rank8`). Points that needed care:

* **The form.** `D₄ = Λ₂` with the dot product `x · y` (integral, even, index `2` in `ℤ⁴`, so determinant `4`, `24`
  roots). The tree's `lam` is described with `½ x · y`; on `Λ₂` that form is not integral (`lam_not_integral`), so the
  rung uses `dotForm 4`, while the E8 rung uses `halfDot 8` on `Λ₃`. The scale of the form changes along the tower.
* **`D₄/pD₄` is split.** At odd `p`, reduction maps `D₄` onto `𝔽_p⁴` with kernel `pD₄` (`d4_mod_p`; `[ℤ⁴ : D₄] = 2` is
  prime to `p`), with the form `Σ xᵢ²`. With `α² + β² = −1` in `𝔽_p`, `x ↦ (z − αw, z + αw)` (`z = (x₀, x₁)`,
  `w = (x₂, x₃)`, `αw` the product by `α + βi`, of norm `−1`) is an isometry onto `𝔽_p² × 𝔽_p²` with `u · v`
  (`toHyp_dot`, `hypEquiv`). So the nonzero isotropic vectors number `(p − 1) · photonCount 4 p` by the tree's
  `photonCount_isotropic` at `m = 1`, and `photonCount 4 p = 1 + p + p² + p = (p + 1)²` (`photonCount_four`; the
  definition is `Σ_{j<3} pʲ + p^{4/2−1}`, as the brief says).
* **The Kneser vector.** `v₀ = (1, a, b, 0)` with `a` even, `b` odd, `p ∣ 1 + a² + b²` is in `D₄`, and
  `y₀ = (1 − a, 1, 0, 0) ∈ D₄` has `y₀ · v₀ = 1`; `v₀ · v₀ = 1 + a² + b²` is even and divisible by `p`, so `= 2pm`. The
  lift to `B(v, v) ∈ 2p²ℤ` is `kneserOfIsotropic`: `v = v₀ − pm·y₀`, `y = y₀ + (y₀ · y₀)·v₀`; then
  `v · v = p²m²(y₀ · y₀) ∈ 2p²ℤ` and `y · v = 1`.
* **No leg at `2`.** Not in the brief, proved here (`no_d4Kneser_two`): if `v ∈ D₄` and `v · v ∈ 8ℤ`, the number of odd
  coordinates is `0 mod 4`, so all coordinates have one parity, and `y · v` is even for every `y ∈ D₄`. So no
  `KneserData (dotForm 4)` on `D₄` has `p = 2`: the `D₄` legs are exactly the odd primes, as the `ℤ²` legs are the primes
  `≡ 1 mod 4` and the `E8` legs all primes.
* **Frobenius.** `photonExps 4 = (0, 1, 2, 1)`: `ε⁰ ⊕ ε¹ ⊕ ε² ⊕ ε¹`, trace `(p + 1)²` at a Frobenius element at odd `p`
  (`trace_d4Rep_frob`); the Frobenius equation of the one-class moduli is `hasGaloisRep_photon 4`, no new Galois input.

## Theorems

| Theorem | Statement |
|---|---|
| `dotForm_apply`, `dotForm_symm`, `dotForm_castVec` | the dot product on `ℚⁿ` as a bilinear form, symmetric, integer on `ℤⁿ` |
| `kneserOfIsotropic` (def) | Kneser data at `p` from `v ∈ L` with `B(v, v) = 2pm` and `y ∈ L` with `B(y, v) = 1`, any even integral `L`, any symmetric `B` |
| `mem_lam_two_iff`, `mem_d4` | `y ∈ Λ₂ = lam 2` iff `y₁ + y₂ + y₃ + y₄` is even; `d4 = Λ₂` in `ℚ⁴` |
| `d4_integral`, `dot_self_four`, `d4_even` | `D₄` is integral and even for `x · y` |
| `exists_even_shift`, `exists_odd_shift`, `exists_d4AB`, `d4AB_spec` | at odd `p`: `a` even, `b` odd, `p ∣ 1 + a² + b²` |
| `d4V0_mem`, `d4Y0_mem`, `d4_yv`, `exists_d4_vv` | `(1, a, b, 0)`, `(1 − a, 1, 0, 0) ∈ D₄`, dot product `1`, `v₀ · v₀ = 2pm` |
| `d4Kneser_L`, `d4Kneser_p`, `d4Kneser_v` | the Kneser data of `D₄` at `p`: lattice `D₄`, prime `p`, the lifted vector |
| `d4_kneser_step` | legs `{p}`, `down = up = p`, balanced, zero change of degree, `D₄ ⊓ L' = M`, `L'` integral and even |
| `sameParity_mod_four`, `two_dvd_of_mod_four`, `no_d4Kneser_two` | no Kneser data on `D₄` at `p = 2` |
| `disc_of_intCoords`, `span_of_twoSpans`, `disc_L'`, `relIndex_real`, `zlat_L`, `zlat_L'` | a Kneser step of any form on a sublattice of `ℚⁿ` with integer coordinates containing every `2eᵢ` gives lattices of `ℝⁿ` |
| `kneserInfMod_down_up`, `kneserInfMod_balancedInf` | that step with `∞` as a leg: indices `p`, `p`, balanced at scale `1` |
| `d4_intCoords`, `d4_twoSpans` | `D₄` has integer coordinates and contains every `2eᵢ` |
| `d4InfMod_down_up`, `d4InfMod_balancedInf`, `d4Inf_covolume` | `D₄`'s step in `ℝ⁴`: indices `p`, balanced at `∞`, `covol L' = covol D₄` |
| `photonCount_four`, `photonCount_four_pos` | `photonCount 4 p = (p + 1)²`, positive |
| `d4Moduli_eigen`, `d4Moduli_frobeniusEquation` | every eigensystem of the one-class moduli is `photonCount 4 p`; its Frobenius equation, no hypothesis |
| `d4ShtukaInf_balanced` | `d4ShtukaInf p` balanced at the finite leg and with `∞` as a leg |
| `redP_apply`, `redP_dot`, `redP_surjective`, `redP_eq_zero_iff`, `d4_mod_p` | `D₄/pD₄ = 𝔽_p⁴` with `Σ xᵢ²`: onto, kernel `pD₄`, the form carried over |
| `two_ne_zero_zmod`, `toHyp_dot`, `card_sumSq_eq_hyp` | `Σ xᵢ²` over `𝔽_p` is isometric to `u · v` on `𝔽_p² × 𝔽_p²`; equal isotropic counts |
| `d4_isotropic_count` | `#{x ∈ 𝔽_p⁴ : x · x = 0} − 1 = (p − 1) · photonCount 4 p` and `photonCount 4 p = (p + 1)²` |
| `photonExps_four`, `photonExps_eight`, `e8Exps_eq` | `R₄ = ε⁰ ⊕ ε¹ ⊕ ε² ⊕ ε¹`; `R₈` is E8's `ε⁰ ⊕ ⋯ ⊕ ε⁶ ⊕ ε³` |
| `e8Neighbours_eq`, `gaussCount_eq_photonCount_two` | `e8Neighbours p = photonCount 8 p`; at `p ≡ 1 mod 4`, `gaussCount p = 2 = photonCount 2 p` |
| `trace_gaussRep_frob`, `trace_d4Rep_frob`, `trace_e8Rep_frob` | at a Frobenius element at odd `p`, the three traces are `1 + χ₄(p)`, `(p + 1)²`, `e8Neighbours p` |
| `tower_lattices` | `ℤ² = Λ₁`, `D₄ = Λ₂`, `E8 = Λ₃` in `ℚⁿ` |
| `d4_lattice` | `[ℤ⁴ : Λ₂] = 2`, `24` roots of norm `2`, integral, even |
| `hurwitz_classNumberOne` | cited: `RH.CdBalance.classNumberOne_two`, the Hurwitz order's class set is a singleton |
| `doubling_run` | the capstone (below) |

Definitions: `dotForm`, `kneserOfIsotropic`, `d4`, `d4A`, `d4B`, `d4V0`, `d4Y0`, `d4Kneser p hp hp2 : KneserData (dotForm 4)`,
`IntCoords`, `TwoSpans`, `kneserInfMod`, `d4InfMod`, `d4Moduli`, `d4Shtuka p hp hp2 : AbsShtuka (Fin 4 → ℚ)`,
`d4ShtukaInf p hp hp2 : AbsShtukaInf (Fin 4)`, `redP`, `toHyp`, `ofHyp`, `hypEquiv`.

**`doubling_run`**, one statement, no hypothesis:
* the bundles are `Λ₁`, `Λ₂`, `Λ₃` of the code tower;
* `ℤ²`: at every `p ≡ 1 mod 4`, `gaussShtukaInf p` has leg `p`, legs `{p}`, moduli `gaussModuli`, zero change of degree
  with `∞` as a leg, count `= photonCount 2 p`; the Frobenius equation holds; the representation is
  `gaussRep = diagRep chi4Gal ![0, 1]` (`1 ⊕ χ₄`) with trace `1 + χ₄(p)` at Frobenius;
* `D₄`: at every odd `p`, `d4ShtukaInf p` has leg `p`, legs `{p}`, moduli `d4Moduli`, zero change of degree,
  `photonCount 4 p = (p + 1)²`; no Kneser data at `2`; the isotropic count of `Σ xᵢ²` over `𝔽_p`; the Frobenius equation;
  `photonExps 4 = ![0, 1, 2, 1]` with trace `photonCount 4 p` at Frobenius;
* `E8`: at every `p`, `e8ShtukaInf p` has leg `p`, legs `{p}`, moduli `ofGenus rank8`, zero change of degree,
  `e8Neighbours p = photonCount 8 p`; the Frobenius equation (`globalHolonomy_rank8`); `photonExps 8 = e8Exps =
  ![0, 1, 2, 3, 4, 5, 6, 3]` with trace `e8Neighbours p` at Frobenius.

## What is proved, and what is data or only an identification

Proved: the lattice `D₄ = Λ₂` and its properties, Kneser's step at every odd prime and its absence at `2`, both shtukas
(finite and with `∞` as a leg), the Frobenius equation of the moduli, `D₄/pD₄ = 𝔽_p⁴` and the isotropic count
`(p + 1)²` lines, the three representations and their Frobenius traces, the capstone.

Data, not proved here (as for `rank8` and `gaussModuli`):
* **Class number one of the genus of `D₄`.** `d4Moduli` has one class by definition and the class map is constant. The
  tree proves class number one of the Hurwitz order in the class set of the FLT tree (`hurwitz_classNumberOne`, cited
  from `RH.CdBalance.classNumberOne_two`): that is the quaternion-side counterpart, not the lattice genus statement.
  The link (the Hurwitz order with the trace form `tr(x ȳ)` is isometric to `D₄`) is a reading, not proved here.
* **The count as a count of modifications.** `d4Moduli.hecke p = photonCount 4 p` is data. Proved: it equals the number
  of isotropic lines of `D₄/pD₄` (`d4_mod_p`, `d4_isotropic_count`). Not proved: that the `p`-neighbours of `D₄` are in
  bijection with those lines, or that the neighbour `L'` built here is isometric to `D₄`.
* **`p = 2`.** The moduli's value at `2` is the formula `photonCount 4 2 = 9`; it is not a lattice count, and there is
  no leg at `2` (`no_d4Kneser_two`). The Frobenius equation is shown at `ℓ = 2` with exceptional set `{2}`, as at ranks 2
  and 8.

## Adding the rank-4 member to `GlobalShtuka.lean` (not done here; the file was not edited)

`GlobalShtuka.lean` carries the rank-2 rung as `gaussMember (_ : GlobalShtuka) p hp hp1 := gaussShtukaInf p hp hp1`. The
rank-4 rung goes in the same way:
1. `import Vendor.Whole.Dec15.HurwitzShtuka.HurwitzShtuka`;
2. `def d4Member (_ : GlobalShtuka) (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) : AbsShtukaInf (Fin 4) :=
   RH.HurwitzShtuka.d4ShtukaInf p hp hp2` and `theorem d4Member_eq … = RH.HurwitzShtuka.d4ShtukaInf p hp hp2 := rfl`
   (the `DecidableEq (Fin 4)` instance is `instDecidableEqFin` in both files);
3. a conjunct in `unconditional`: `d4Member` at every odd prime, its Frobenius equation, and `no_d4Kneser_two`;
4. optionally, one definition for every rung: `kneserInfMod` is `infModOf` with the form generalised from `halfDot n` to
   any `B`, field for field; that `infModOf K hi hs = kneserInfMod K hi' hs'` holds by `rfl` is unchecked.
