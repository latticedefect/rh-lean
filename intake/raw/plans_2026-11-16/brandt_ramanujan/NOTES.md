# Brandt Ramanujan from the FLT tree, and the twist (2026-11-19)

Tom, 2026-11-19: "yeah you can do it in RH-lean but also look at the twist". Task (relayed from the new-physics session):
prove `RHIntake.EichlerShimura.brandt_ramanujan` (`../eichler_shimura/BrandtRamanujan.lean`) from the FLT tree's
Brandt = supersingular Hecke, toric part, Eichler–Shimura and Weil-for-curves theorems, so that a `RH.BrandtTower` has real
Brandt data at every `ℓ`; and look at the twist.

**The twist, as read here.** Tom did not say which twist. This pass takes the record's `t ↦ 1/t`, the exchange of the two
horizons (sealed `twist_dual_rung`, `Vendor/Whole/Nov16/HawkingPage.lean`; `../hawking_page/NOTES.md` §5, which says
itself the intended twist is not settled). On the Brandt side that is the Atkin–Lehner/Fricke involution `w_q`. Other
readings not taken: the fermion sign `(−1)^F` (the factor at 2 of `D4 → D8`), ym_gap's centre twist and flux sectors,
FLT's diamond twist for `Γ_H` (`ModularCurve.exists_character_frobeniusQuadratic_diamondTwist_tateModule_jH`), quadratic
twists of elliptic curves.

## Where it stands

- **Proved here (compiled, standard axioms, no FLT theorem used):** `RamanujanOfToric.lean`,
  `RHIntake.BrandtRamanujan.ramanujan_of_toric`, the whole finish from FLT's four inputs to the bound, and the twist
  lemmas. 19 theorems, `RamanujanOfToric.out` (11 axiom lines printed, each `[propext, Classical.choice, Quot.sound]`).
- **Not done:** `brandt_ramanujan` is still `sorry`. Every hypothesis of `ramanujan_of_toric` has a named FLT supplier
  at the pin (table below), but none of those theorems is vendored here: their proofs need **7698 FLT files beyond the
  1217 in `Vendor/FLT`** (closure below). The vendoring waits for Tom's word.

## `RamanujanOfToric.lean`: what each theorem says

| theorem | statement |
|---|---|
| `normPoly ℓ P` (def) | `R(y) = A² + yAC + ℓC²` where `P(x) ≡ A(y) + C(y)x mod x² − yx + ℓ`: the norm of `P(x)` from `ℤ[y][x]/(x² − yx + ℓ)`, i.e. `Res_x(P(x), x² − yx + ℓ)` |
| `aeval_normPoly` | in a commutative ring, `st = ℓ ⇒ R(s + t) = P(s)P(t)` |
| `aeval_normPoly_of_commute` | the same for commuting `s, t` in any ring (through the commutative `Algebra.adjoin ℤ {s, t}`) |
| `norm_le_of_aeval_normPoly_eq_zero` | every complex root of `P` of norm `√ℓ`, `R(μ) = 0` ⇒ `‖μ‖ ≤ 2√ℓ` (roots `α, β` of `x² − μx + ℓ`; `R(μ) = P(α)P(β)`) |
| `aeval_normPoly_eq_zero_of_torsion` | on an abelian group, `σ` an automorphism, `T` additive: `σ² − Tσ + ℓ = 0` and `P(σ) = 0` on the `N`-torsion ⇒ `R(T) = 0` on the `N`-torsion (there `T = σ + ℓσ⁻¹`) |
| `dvd_of_forall_hom` | `ζ ∈ G` of exact order `N`, `v` in the degree-zero lattice `X` killed by every `φ : X →+ G` with `Nφ = 0` ⇒ `N` divides every coordinate of `v` |
| `aeval_eq_zero_on_lattice` | `R(T) = 0` on all `r^n`-torsion of `J`, `J ⊇ Tor ≅ Hom(X, G)` (injective `ι`, `T` acting by precomposition with `Bx`), `G` with elements of every order `r^n` ⇒ `R(Bx) = 0` on `X` |
| `aeval_mul_sub_eq_zero` | `R(Bx) = 0` on `X`, `Bx D = B D`, columns of `B` summing to `c` ⇒ `R(B)(B − c) = 0` as an integer matrix |
| `aeval_eq_zero_of_eigen` | `Q(B) = 0` ⇒ every complex eigenvalue of `B` is a root of `Q` |
| **`ramanujan_of_toric`** | all of the above: `B` integer, columns summing to `ℓ + 1`; `J` with `σ, T`, Eichler–Shimura and `P(σ) = 0` on every `r^n`-torsion, `r ≥ 2`, roots of `P` of norm `√ℓ`; `Tor ≅ Hom(X, G)` inside `J` with `T` acting by `D ↦ BD` ⇒ every complex eigenvalue `μ ≠ ℓ + 1` of `B` has `‖μ‖ ≤ 2√ℓ` |
| `inv_eq_conj_iff_norm_eq_one` | `t ≠ 0`: `t⁻¹ = t̄ ↔ ‖t‖ = 1` |
| `eq_conj_iff_norm_eq_sqrt` | `αβ = ℓ > 0`: `β = ᾱ ↔ ‖α‖ = √ℓ` |

The constants are out by construction: `X = characterLattice S` is the degree-zero lattice (`ModularCurve.mem_characterLattice`),
and the photon is removed by the factor `B − (ℓ + 1)`, which maps every integer vector into `X` because the columns of `B`
sum to `ℓ + 1` (FLT's `hcol`). `characterLattice_free_and_finrank_eq` (rank `|S| − 1`) is not needed: `dvd_of_forall_hom`
evaluates at single coordinates.

## The chain to `brandt_ramanujan`: what fills each hypothesis

Statements read on 2026-11-19 from `anthropics/fermats-last-theorem@6e837e753555` (cache `.lake/flt_es/src/`, fetched
from raw.githubusercontent.com, read as data). Axioms of these FLT theorems not printed here (not vendored).

| hypothesis of `ramanujan_of_toric` | instantiation | FLT supplier |
|---|---|---|
| `S`, `B` | `S = ssPlaces q 1 κ`, `κ` the residue field of `A` over `q`; `B = ssHeckeMatrixC q κ 1 ℓ` (= `ssHeckeFamilyC … ℓ`, `ℓ ≠ q`, by `if_neg`) | `ModularCurve.ssPlaces_finite` (`Fintype`); `ValuationSubring.exists_liesOverPrime_isFrobeniusAt_ratAlgClosure` (an `A` over `q`); `ValuationSubring.isAlgClosed_residueField_of_isAlgClosed`; `ValuationSubring.algebra_isAlgebraic_zmod_residueField_of_isAlgebraic_rat` |
| the Brandt matrix is `B` | `classSetHeckeMatrix Λ (primeHeckeSet Λ ℓ) i j = B (Φ₁ i) (Φ₁ j)` | `CerednikDrinfeld.exists_classSet_equiv_ssPlaces_one_kernelIdealSet_of_rationalEndSubring` (gives `Φ₁` and this equation for every prime `ℓ ≠ q`), its Deuring input `WeierstrassCurve.exists_supersingular_rationalEndSubring_range_eq_of_isMaximalOrder` (a supersingular `X₀` over `κ` with `End ≅ Λ`, any maximal `Λ`) |
| `J, T`, `Tor, ι, Tℓ`, `G, ε`, `Bx`, `hε`, `hcol` | `J = JZero q`, `T = heckeOperatorBar q ⟨ℓ, _⟩`, `Tor = toricMonodromyPart q (inertia at A)`, `ι` its inclusion, `Tℓ y = heckeGen ℓ • y`, `G = κˣ`, `Bx = heckeCharacterAction (ssHeckeFamilyC …)ᵀ (hcol ℓ)` (`heckeDivisorAction Bᵀ D = B D`), `n ℓ = ℓ + 1` | `ModularCurve.exists_cartierAnchor_toricMonodromyPart_ssHeckeFamilyC` at `L = 1`, `p = Lp = q`; its inputs: `ModularCurve.nonempty_modularPolynomialData`, `ModularCurve.kroneckerCongruence`, `ModularCurve.heckeAlphaCIntegral_unconditional`, `ModularCurve.heckeBetaCIntegral_unconditional`; `ιTℓ = Tι` from `ModularCurve.heckeModuleBar_heckeGen_smul` with `ModularCurve.heckeOperatorsCommuteBar` |
| `hG` | primitive `r^n`-th roots of unity in `κˣ`, `r ≠ q` | Mathlib (`κ` algebraically closed of characteristic `q`) |
| `σ`, `hES` | `σ` a Frobenius at `A'` over `ℓ` (`ValuationSubring.exists_liesOverPrime_isFrobeniusAt_ratAlgClosure`), acting on `JZero q`; `r ∉ {q, ℓ}` | `ModularCurve.frobeniusQuadratic_JZero` (`FrobeniusQuadratic`: exactly `σσx − heckeGen ℓ • σx + ℓx = 0` on `r`-power torsion, `ℓ ∤ q r`), its `SMulCommClass` from `ModularCurve.smulCommClass_JZero_of_heckeOperatorsCommuteBar` (not read) |
| `P`, `hP`, `hW` | the Weil polynomial of `X₀(q)` mod `ℓ` | `ModularCurve.exists_monic_aeval_qExpFrobeniusPushforwardModL_torsion_eq_zero_norm_root_eq_sqrt` with `Γ = Γ_H(q, ⊤)`, carried to `ℚ̄` by `ModularCurve.reductionQExpModL_gammaH_smul_of_isFrobeniusAt` and `ModularCurve.eq_zero_of_reductionQExpModL_gammaH_eq_zero_of_nsmul_eq_zero`, inputs from `ModularCurve.exists_transcendental_and_reductionInputsQExpModL_gammaH_of_not_dvd` (FLT's `D1_gamma1`, `D2_gamma1`, `D4_gamma1` in `P2M/Sol/S_ModularCurve_frobeniusQuadratic_tateModule_jOne.lean` do this at `H = ⊥`) |
| `JH q ⊤` is `JZero q` | `xHFunctionField q ⊤ = modularFunctionFieldFull q` | `ModularCurve.qExpFunctionFieldC_rat_gamma0_eq_modularFunctionFieldFull` with `CohCarrier.GammaH_top` (`GammaH M ⊤ = Gamma0 M`); FLT's bridge `ModularCurve.pic0Congr_jH_top_jZero_galois_hecke_diamond_compat` takes exactly this equality (after `laurentBaseChange`) as its `hF` |

Glue (a) of the brief (`ssHeckeFamilyC` against `classSetHeckeMatrix`) is the `if_neg` plus `Φ₁`; (b) (toric part ⇒ lattice)
is proved here (`aeval_eq_zero_on_lattice`), with no Tate module: everything happens on `r^n`-torsion; (c) (`P(σ) = 0` on
`J₀(q)[r^∞]`) is the Weil row; (d) (Deuring) is the Deuring row. No hypothesis is left without a named supplier.

### The FLT-facing assembly, to write once the closure is vendored (not elaborated: the statements need FLT definitions not vendored)

    /-- `P(σ) = 0` on the `r^n`-torsion of `J₀(q)` for the Weil polynomial `P` of `X₀(q)` mod `ℓ`.
    Not proved here: `exists_monic_aeval_qExpFrobeniusPushforwardModL_torsion_eq_zero_norm_root_eq_sqrt` and the three
    `*_gammaH_*` reduction theorems are not vendored (closure in the table below). -/
    theorem weil_jZero (q ℓ r : ℕ) [NeZero q] [Fact ℓ.Prime] [Fact r.Prime] (hℓq : ¬ ℓ ∣ q) (hrℓ : r ≠ ℓ)
        (A : ValuationSubring (AlgebraicClosure ℚ)) (hA : A.LiesOverPrime ℓ)
        (σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) (hσ : A.IsFrobeniusAt σ ℓ) :
        ∃ P : ℤ[X], P.Monic ∧ (∀ z : ℂ, (P.map (Int.castRingHom ℂ)).IsRoot z → ‖z‖ = Real.sqrt ℓ) ∧
          ∀ (n : ℕ) (z : ModularCurve.JZero q), r ^ n • z = 0 →
            aeval (DistribMulAction.toAddMonoidHom (ModularCurve.JZero q) σ).toIntLinearMap P z = 0
    -- proof: generalize F₀ := modularFunctionFieldFull q, rewrite it to qExpFunctionFieldC ℚ (GammaH q ⊤), `subst`;
    -- red (σ • z) = Fr (red z) by induction gives red (P(σ) z) = P(Fr)(red z) = 0 (Weil, `red z` is r^n-torsion);
    -- `P(σ) z` is r^n-torsion, so it is 0 by injectivity on prime-to-ℓ torsion.

    /-- `brandt_ramanujan`, from `ramanujan_of_toric` with the instantiation above. Not proved here: needs `weil_jZero`,
    `frobeniusQuadratic_JZero`, `exists_cartierAnchor_toricMonodromyPart_ssHeckeFamilyC`,
    `exists_classSet_equiv_ssPlaces_one_kernelIdealSet_of_rationalEndSubring`,
    `exists_supersingular_rationalEndSubring_range_eq_of_isMaximalOrder`, none vendored. -/

Points to check at elaboration, not yet checked: the `DecidableEq`/`Fintype` instances on `ssPlaces` must agree between
the toric theorem and the Brandt theorem (both take them as arguments; pass the same classical ones); step 1's `κ : Type`
(universe 0) is met by the residue field; `JZero (1 * q)` against `JZero q` (choose `Lp = q`, `hL : q = 1 * q`).

## Size of the import closure (computed before vendoring, as asked)

`scratch/closure.py` (BFS over `import` lines, files fetched to `.lake/flt_es/src/`, compared with `.lake/flt_artin/vendored.txt`):

| theorems | closure | already in `Vendor/FLT` | new files | new lines |
|---|---|---|---|---|
| step 1 (Brandt = supersingular Hecke, both class-set equivalences) | 2980 | 1217 | 1762 | 372 317 |
| step 2 (toric part, character lattice) | 7254 | 1036 | 6217 | 1 288 985 |
| step 3 (Eichler–Shimura on `J₀(N)`, Hecke commutativity) | 2314 | 801 | 1512 | 284 894 |
| step 4 (Weil for `X_H` mod `ℓ`, the three reduction theorems) | 4020 | 879 | 3140 | 611 828 |
| twist (`Mumford…frobenius_toric…`) | 18 | 7 | 10 | 1 076 |
| **steps 1–4 together** | **8916** | 1217 | **7698** (324 Definitions, 3687 Theorems, 3687 Sol) | **1 628 821** (116 MB) |
| statements only (`scratch/stmt_closure.py`: each theorem's own `P2M/Sol` import dropped) | 97 | 72 | 25, of which 5 are our frozen bundles (DUP): **20** | ≈ 4 300 |

The present `Vendor/FLT` (1217 files) builds to 2.8 GB of `.olean` and 5.6 GB of IR; at that rate the 7698 new files are
**≈ 50 GB** more, and a build many times longer than the first. The 20 statement files would let every FLT input above be
stated in Lean as a hypothesis of an assembled door, with the full vendor closing them later.

## Overlap with `../../plans_2026-11-19/flt_ramanujan/` (another session, same day)

That folder (`RH.FLTRamanujan`, door into ym's `YangMills.HalfStepFamily.Ramanujan`) has the same finish in another form:
`realPoly` (the resultant, as `normPoly` here), `realPoly_aeval_eq_zero` (as `aeval_normPoly_eq_zero_of_torsion`),
`exists_hom_ne_zero` (as `dvd_of_forall_hom`), and `ramanujan_of_eichlerShimura_weil` takes the toric step as a hypothesis
`htransfer`. Here the toric step is a theorem (`aeval_eq_zero_on_lattice`, from the equivalence `ε` as FLT states it) and the
conclusion is the eigenvalue bound `brandt_ramanujan` asks for. Three items that NOTES lists as not found are found here:
the `JH ⊤` field equality (`qExpFunctionFieldC_rat_gamma0_eq_modularFunctionFieldFull` + `GammaH_top`), a valuation ring
over `p` with a Frobenius (`exists_liesOverPrime_isFrobeniusAt_ratAlgClosure`), `κ̄` algebraically closed
(`isAlgClosed_residueField_of_isAlgClosed`). Not merged: the two finishes feed different consumers.

## Task 2: the twist on the Brandt side

**Lean (here).** In `ramanujan_of_toric` the twist is the swap of the Frobenius pair `σ ↔ ℓσ⁻¹` (Frobenius ↔
Verschiebung): on the torsion `T_ℓ = σ + ℓσ⁻¹` (inside `aeval_normPoly_eq_zero_of_torsion`) and `R(s + t) = P(s)P(t)` are
symmetric under it. With `t = α/√ℓ` the twist `t ↦ 1/t` takes `α` to `ℓ/α`; `inv_eq_conj_iff_norm_eq_one` and
`eq_conj_iff_norm_eq_sqrt` say it is complex conjugation exactly when `|t| = 1`, i.e. Ramanujan at `ℓ`.

**Reading (not Lean).** `twist_dual_rung`'s `t = √(D − 1)` is real and positive, where `t ↦ 1/t` fixes only `t = 1`; the
Satake `t` lies on `|t| = 1` under Ramanujan, where `t ↦ 1/t` is conjugation. The two are the same map of `ℂˣ`; nothing in
Lean relates the horizon ratio to a Satake parameter.

**The involution fields of `RH.BrandtTower` from Brandt data (FLT, not vendored except the first):**

- `T q` as the class-set matrix at the ramified prime: the vendored
  `CerednikDrinfeld.ssFrobMatrixC_apply_eq_classSetHeckeMatrix_primeHeckeSet_of_forall_toValuationSubring_eq_comap_moduliPlace`
  says `classSetHeckeMatrix R (primeHeckeSet R q) = ssFrobMatrixC` (Frobenius on supersingular places, a 0/1 matrix), under
  its own Deuring input `he` (a `toValuationSubring = comap moduliPlace` matching, not the `j`-matching that
  `exists_classSet_equiv_ssPlaces_one_kernelIdealSet_of_rationalEndSubring` gives; the two matchings not compared here).
- `T q * T q = 1`: `ModularCurve.frobOnPlacesGeomLevel_frobOnPlacesGeomLevel_eq_self_of_mem_ssPlaces_of_isAlgClosed`
  (Frobenius is an involution on supersingular places), with `ModularCurve.arithFrobC_smul_mem_ssPlaces` and
  `ModularCurve.arithFrobC_smul_eq_frobOnPlacesGeomLevel` for stability (not read). `T q 𝟙 = 𝟙` follows (a permutation).
- `T q` commutes with `T n`: `ModularCurve.frobOnPlacesGeomLevel_restrictAlong_degeneracyPair` (Frobenius commutes with
  both degeneracy maps); or through the toric part, where step 2 at `ℓ = q` has `heckeGen q` acting by `ssFrobMatrixCᵀ`, with
  `heckeOperatorsCommuteBar` and the argument of `aeval_eq_zero_on_lattice` applied to the commutator. Glue not written.
  The sibling NOTES cite one FLT theorem with the flip, its involution and the commuting family at every level
  (`exists_cartierAnchors_degeneracyDuality_jZero_ssPlaces_correspondence_arithFrobC_restrictAlong_placeWidthChar`, not read here).
- `T (q m) = T q T m`: by construction of the tower (as `CertTower`'s `T k = F^{v_q(k)} ⋯`).

**`a_q = −w_q`.** Step 2 at `ℓ = q` says `U_q` (`heckeGen q` on `J₀(q)`) acts on the toric part through the Frobenius
permutation: `U_q` is Frobenius on the character group. `w_q = −U_q` on `S₂(Γ₀(q))` (all new) and on the Eisenstein line
is not found in FLT by name. So the field `T p` of `RH.BrandtTower` ("Atkin–Lehner / Frobenius involution", with
`T p 𝟙 = 𝟙`) is `U_q = −w_q`, not `w_q`: on the photon `U_q = +1`, `w_q = −1`. Agrees with the record at 167: the sealed
`golden_flipOdd167` (`Vendor/Whole/Nov07/MonsterFlip.lean`) puts the golden plane exactly in the flip's `−1` sector, and
`167.2.a.a` has Fricke sign `+1` (from the brief, LMFDB, not rechecked), `a₁₆₇ = −1`. At 11 (by hand): both supersingular
`j` (`0`, `1728`) lie in `𝔽₁₁`, so the flip is the identity, `a₁₁(11a) = +1`, `w₁₁ = −1`.
FLT's `CerednikDrinfeld.heckeKernelMap_classSetHeckeData_apply_eq_neg_comp_classSetShift` is `T_q = −(shift)` on the
ribbon kernel, but in Ribet's two-prime setting (level `N q`, the quaternion algebra ramified at `q' ≠ q`), not at the
ramified prime. `CerednikDrinfeld.Mumford.PeriodUniformization.frobenius_toric_and_frobenius_quot_of_torsionEquiv` (Frobenius at
`r` on the toric `p`-torsion is `r ·` precomposition with `heckeKernelMap` at `r`) is for an abstract `PeriodUniformization`;
no instance for `J₀(q)` was found by name.

**The `±` split by `w_q`.** `B(q)` commutes with every `B(ℓ)`, so the two sectors (at 167: the golden plane `167.2.a.a`,
and the 12-dimensional `167.2.a.b` with the photon) are `B(ℓ)`-stable and `ramanujan_of_toric` bounds the eigenvalues on
both at once. `X₀⁺(q)` is not needed and is not in FLT's frame: its curves are `qExpFunctionFieldC K Γ` for
`Γ ≤ SL₂(ℤ)`, and `X₀⁺` (quotient by Fricke, outside `SL₂(ℤ)`) is not of that form; nothing under `X0Plus`/`XZeroPlus` in
the tree (the `AtkinLehnerQuotient` hits are for Shimura curves).

## Not read / not done

Not read: the proofs of the FLT theorems above; `smulCommClass_JZero_of_heckeOperatorsCommuteBar`, `arithFrobC_*`;
`exists_cartierAnchors_degeneracyDuality_…` (cited from the sibling NOTES). Not done: vendoring (Tom's word), the
FLT-facing assembly, the involution glue, the toric-part instance of `PeriodUniformization`.

## Running

From the repository root, one Lean process at a time:

    lake env lean -M 30000 intake/raw/plans_2026-11-16/brandt_ramanujan/RamanujanOfToric.lean

`RamanujanOfToric.out` is that file with eleven `#print axioms` lines appended (copy in `.lake/intake_build_bram/`).
The closure scripts: `/usr/bin/python3 -I scratch/closure.py <cache> <vendored.txt> <out-prefix> <Thm files>`,
`scratch/stmt_closure.py` (same, statements only). Not frozen.
