# Connection points: FLT's elliptic curves and Hecke operators to the explicit 167 graph (2026-11-01)

Folder: `intake/raw/plans_2026-11-01/connect_flt/` (new, untracked; nothing committed, no `lake build`).
Pin: Lean v4.33.1 / Mathlib 0df444a. Every theorem below has `#print axioms` = `[propext, Classical.choice, Quot.sound]`
(scratch check, not left in the files). No `sorry`, `axiom`, `native_decide`, `#eval`, `unsafe`, `extern`,
`implemented_by`, `partial def`.

| file | imports | content |
|---|---|---|
| `Connect167.lean` | Mathlib + `Vendor.FLT.Definitions.*` (ClassicalModularPolynomials, FibrePoly, Velu, VeluOrderTwo, ...) and the sealed `fibrePoly_phiTwo_j_eq_prod_veluQuotient2_j` | `Brandt167Isogeny.lean` verbatim (lines 1-198), then Part A (unconditional Vélu counts) and Part B (Frobenius = flip) |
| `Bridge167.lean` | Mathlib + the sealed `Theorems.Thm_RH_Thesis_Ricci_LevelInv_levelHecke_isPerm`, `..._CMFrob_classSetHeckeMatrix_primeHeckeSet_one_one_Lam0/Lam1` | the bridge structure, the CM-flip consequences, kernel-checked rigidity of the Hecke graph |
| `Cert83.lean`, `Cert41.lean` | Mathlib + two FLT `Def_` modules | Ramanujan LDLᵀ certificate and `Φ₂` factorisation at p = 83 and p = 41 |

## 0. Sources (Tom: "so not what was copied, what is in the thesis")

Brief-named intake files (`flt167/Brandt167Isogeny.lean`, `ramanujan167/Ramanujan167.lean`) were copied verbatim as instructed. Checked against the thesis
(read only, nothing copied except literals, nothing from their proofs; they use `native_decide`, this folder does not):

* `/Users/tomblackburn/Developer/new-physics/thesis_final/lean/Framework/Brandt/BrandtMatrix167.lean` : `B167` and `B3_167` (`BrandtModule(167).hecke_matrix(2)`, `(3)`).
  `B167` equals `brandt167` entry for entry (225/225, script check); in Lean: `brandt167_eq_thesisB167` (Connect167.lean, kernel).
* `/Users/tomblackburn/Developer/new-physics/openai-math/lean/OAI/Thesis/ClassicalRH/BrandtData.lean` (OAI, Lean v4.34.1): `B167` (same 225 entries),
  `eichlerWeights = ![2,1,…,1,3,1,1,1]` (`|Aut|/2`; our `mass167 = 6/weight`), `B167_eichler_relation : B167 * D167 = D167 * B167ᵀ`. In Lean here:
  `thesis_eichler_relation`, `thesisEichlerWeights_frob`.
* `/Users/tomblackburn/Developer/new-physics/openai-math/lean/OAI/Bridge/BrandtTower.lean` : `structure BrandtTower (p)` with fields `T_level_sq`, `T_level_comm`,
  `T_level_mul`, `photon_level`, `eichler`, `ramanujan` (Deligne input). The explicit 167 data supplies `T 2 = brandt167`, the level involution `frob167`
  (`frobMat_sq`, `frobMat_comm`, `frobMat_mulVec_one`) and the Eichler relation, and `brandt167_ramanujan` is the `ramanujan` field for `ℓ = 2` only;
  NOT instantiated: the structure needs `T n` for all `n` (only `B₂`, `B₃` are available) and it targets Lean v4.34.1, not the v4.33.1 pin.
* `/Users/tomblackburn/Developer/new-physics/thesis_final/lean/Framework/Brandt/Order167FromHurwitz.lean`: `inMaximalOrder _ := True`, `classNumber := 15` by a Sage appeal;
  it does not construct the class set, so it does not discharge `Bridge167.e`. `thesis_final/16_riemann_hypothesis/lean_flt_base` (v4.33.0) was not needed.
* Available but unused: `B3_167` (thesis), which would give the same `Φ₃`/Ramanujan (`λ² ≤ 12`) treatment at ℓ = 3 (not done).

## 1. Task (a): `veluQuotient2_j_count` unconditional at every vertex (Connect167.lean, Part A) - PROVED

Idea: the FLT theorem needs a curve with three distinct 2-torsion points over the field. Over `F167 = 𝔽₁₆₇[i] = 𝔽₁₆₇²`
every supersingular `j` has one (Sage: the Legendre equation `256(λ²−λ+1)³ = jλ²(λ−1)²` has roots in `𝔽₁₆₇²` for all 15 rows).
`splitCurve e` is `y² = (x−e₀)(x−e₁)(x−e₂)`, the points are `(eₗ, 0)`.

* `splitCurve_equation`, `splitCurve_veluGy` (`veluGy = −2y = 0`), generic over any field.
* `splitCurve_Δ`: `Δ = 16 ((e₀−e₁)(e₀−e₂)(e₁−e₂))²`; `splitCurve_quot_Δ_zero/one/two`: `Δ(W/⟨(eₗ,0)⟩) = 256 (eₗ−eₘ)(eₗ−eₙ)(eₘ−eₙ)⁴`
  (ring identities on FLT's `veluQuotient2`), so `splitCurve_quot_Δ_ne_zero` (hΔ of FLT's theorem) follows from distinct roots and `2 ≠ 0`.
* `witCurve i := splitCurve (rootsE i)`, `witCurve_j : (witCurve i).j = ssJ i` (kernel check `Δ · ssJ i = c₄³`, `witCurve_Δ_mul`).
* `witCurve_zero : witCurve 0 = { a₁ := 0, a₂ := 0, a₃ := 0, a₄ := -1, a₆ := 0 }` (`y² = x³ − x`, `e = (0, 1, −1)`);
  `witCurve_eleven : witCurve 11 = { a₁ := 0, a₂ := 0, a₃ := 0, a₄ := 0, a₆ := 1 }` (`y² = x³ + 1`, `e = (−1, −ω, −ω²)`,
  `ω = ⟨83, 31⟩`, `√3 = 62` mod 167). All other rows use `e = (0, 1, λ)` with the `λ` listed in `rootsE`.
* `structure Witness (i) : Prop` collects exactly FLT's hypotheses; `witness : ∀ i, Witness i`.
* **`veluQuotient2_j_count_unconditional (i j : Fin 15)`**: `∃ W` elliptic over `F167`, `∃ P : Fin 3 → F167 × F167` with `W.j = ssJ i`,
  `P` injective, on the curve, `veluGy = 0`, `∃ hΔ : ∀ l, (W.veluQuotient2 …).Δ ≠ 0` and
  `#{l | j(W/⟨P l⟩) = ssJ j} = brandt167 i j`.
* `veluQuotient2_j_count_CM`: the same at `i ∈ {0, 11}` with the explicit `a₄, a₆` of the curve exhibited.

So the statement "`B₂(167)` is the adjacency matrix of the 2-isogeny graph on the 15 `j`'s" (computed by FLT's Vélu quotient, not by `Φ₂`) holds for
every row with no hypothesis left except the data `ssJ` (see 6).

## 2. Task (b): Frobenius and the flip on the explicit graph (Connect167.lean, Part B) - PROVED

* `pow_167_eq_star : ∀ x : F167, x ^ 167 = star x` (Frobenius of `𝔽₁₆₇²/𝔽₁₆₇` is `i ↦ −i`; uses a `CharP F167 167` instance built here).
* `ssJ_frob167 : ssJ (frob167 r) = star (ssJ r)`, `ssJ_pow_167 : (ssJ r)^167 = ssJ (frob167 r)`, `ssJ_pow_167_eq_iff : (ssJ r)^167 = ssJ s ↔ s = frob167 r`
  (kernel on the 15 values). `frob167 = swap 4 6 * swap 7 8` is the permutation of `Ramanujan167.lean`.
* `frob167_swaps` (4↔6, 7↔8), `frob167_fixed_iff : frob167 r = r ↔ (ssJ r).im = 0`, `frob167_fixed_iff' : … ↔ r ∉ {4,6,7,8}`,
  `card_frob167_fixed = 11`, `frob167_fixes_CM : frob167 0 = 0 ∧ frob167 11 = 11`.
* Two proofs that Frobenius is a symmetry of `B₂(167)`: the kernel one `frob167_comm`, and the conceptual one:
  `fibrePoly_phiTwo_map (f : k →+* L) a : fibrePoly phiTwo (f a) = (fibrePoly phiTwo a).map f` (FLT's `Φ₂` has integer coefficients),
  then `isoNbr_frob167` and **`brandt167_frob_invariant : brandt167 (frob167 i) (frob167 j) = brandt167 i j`** (compare root multiplicities).
* The explicit level-involution package `frobMat := frob167.permMatrix ℤ` (finite-model analogue of units 18-19): `frobMat_sq : frobMat * frobMat = 1`,
  `frobMat_transpose`, `frobMat_mulVec_one` (photon), `frobMat_comm : frobMat * brandt167 = brandt167 * frobMat`, `frobMat_trace = 11`,
  `frobMat_CM : frobMat 0 0 = 1 ∧ frobMat 11 11 = 1`, `frobMat_minus_vectors` (e₄−e₆ and e₇−e₈ are in the −1 space, which has dimension (15−11)/2 = 2 = genus X₀(167)⁺).

## 3. The bridge to FLT's class set (Bridge167.lean) - PROVED given the bridge; the bridge itself is OPEN

Proved with no hypothesis (kernel): `aut_brandt167 : σ.permMatrix ℤ * brandt167 = brandt167 * σ.permMatrix ℤ → σ = 1 ∨ σ = frob167`
(backtracking search `search` with soundness `mem_search` and kernel evaluation `search_result`; agrees with Sage's `automorphism_group` of order 2).

The open hypothesis, as a Lean structure:

```lean
structure Bridge167 {a b : ℚ} (S : Submodule ℤ ℍ[ℚ, a, b]) where
  hdef : IsDefiniteRamifiedExactlyAt a b 167
  hS : IsEichlerOrder S 1
  e : ClassSet (Submodule.finiteIdeleStabilizer S) ≃ Fin 15
  hT2 : ∀ i j, classSetHeckeMatrix (Submodule.finiteIdeleStabilizer S) (primeHeckeSet S 2) (e.symm i) (e.symm j)
    = brandt167 i j
```

Conditional consequences (from the sealed units 18/19):

* `Bridge167.level_perm` (from `levelHecke_isPerm`): `∃ τ : Equiv.Perm (Fin 15), τ * τ = 1 ∧ ∀ i j, levelMat (e.symm i) (e.symm j) = τ.permMatrix ℤ i j`,
  `levelMat = classSetHeckeMatrix _ (primeHeckeSet S 167)`.
* `cm0_fixed` (from `classSetHeckeMatrix_primeHeckeSet_one_one_Lam0`, `167 = 3·55 + 2`): for `br : Bridge167 (a := -3) (b := -(3 * ((55 : ℤ) : ℚ) + 2)) (Lam0 55)`
  and `h1 : br.e (ClassSet.mk _ 1) = 11`, `τ 11 = 11`. `cm1_fixed` (`Lam1 41`, `167 = 4·41 + 3`, `br.e (ClassSet.mk _ 1) = 0` gives `τ 0 = 0`).
  The explicit counterparts are `frob167_fixes_CM`, `frobMat_CM`.
* `Bridge167.level_eq_frob167`: with `hcomm : levelMat * twoMat = twoMat * levelMat` and `hne : levelMat ≠ 1`, `levelMat (e.symm i) (e.symm j) = frob167.permMatrix ℤ i j`
  (the level involution of FLT's class set at 167 is the explicit Frobenius).

Hypotheses not discharged: `Bridge167.e` and `hT2` (class set ≅ the 15 rows, FLT's `T₂` ↦ `brandt167`: needs the class set of a maximal order of the
(−1, −167) algebra computed, i.e. Deuring/Eichler for p = 167), `h1` in `cm0_fixed`/`cm1_fixed` (unit 18 records it as not proved: needs FLT's `he` at the idele 1 plus
`End ⊇ Lam0 k ∋ ω ⇒ j = 0`), `hcomm` (commutativity of FLT's `classSetHeckeMatrix` for distinct primes is not vendored).

## 4. FLT's `ssFrobMatrixC` (unit 18) - OPEN (not wired)

`frobOnPlacesGeomLevel_eq_of_classSetHeckeMatrix_ne_zero` and `frobOnPlacesGeomLevel_fixed_Lam0/Lam1` take FLT's whole Cerednik-Drinfeld datum verbatim
(`κ`, `X₁` with `hss`, `θ₁`, `Λ₁`, `m`, `e : ClassSet … ≃ ↥(ssPlaces q' N κ)`, `he`, `data : ModularPolynomialData q'`, `hKr : KroneckerCongruence q' data`). Instantiating it at
`q' = 167`, `N = 1`, `a b = -3, -167` would give `frobOnPlacesGeomLevel … (e c).1 = (e c).1` for the CM class; the datum (`e`, `he`, `data`) is FLT's own input and is not
constructed in this repo. Pair it with `Bridge167.level_perm`: `ssFrobMatrixC = classSetHeckeMatrix _ (primeHeckeSet R q')` entrywise, so Frobenius on `ssPlaces 167 1 κ` is `τ`.

## 5. Task (c): p = 83 and p = 41 (Cert83.lean, Cert41.lean) - PROVED (data from Sage, written by a Sonnet subagent; re-compiled and re-checked here)

Same two templates, constant 83 replaced by `(p−1)/2`.

* `Cert83` (8 rows; `F83 = QuadraticAlgebra (ZMod 83) (-1) 0`): `mass_sum` (= 41), `brandt_selfAdjoint`, `brandt_row_sum`, `N_ldl`, `D_nonneg`, **`brandt_ramanujan`** (photon-free `λ² ≤ 8`),
  `brandt_ihara_rh`, **`fibrePoly_phiTwo_ssJ`** (`fibrePoly phiTwo (ssJ i) = ∏ j (X − C (ssJ j))^(brandt i j).toNat` with FLT's `phiTwo`), `frob83_comm` (swap 2 3),
  `mass_frob83`, `ssJ_frob83 : ssJ (frob83 r) = ssJ r ^ 83`, `cunningham_chain`.
* `Cert41` (4 rows; `ZMod 41`, all four `j` in `𝔽₄₁`, Ogg's prime, no swap): `mass_sum` (= 20), `brandt_selfAdjoint`, `brandt_row_sum`, `N_ldl`, `D_nonneg`, `brandt_ramanujan`,
  `brandt_ihara_rh`, `fibrePoly_phiTwo_ssJ`, `cunningham_p41`.
* Not done at 83/41: the Part A/B constructions (unconditional Vélu counts; `pow = star`). They are mechanical copies of Connect167 (Legendre `λ` per row from Sage).
* The Cunningham chain 41 → 83 → 167 is `Nat.Prime` + `2p+1` + `Σ mass = (p−1)/2` in each file; genus of `X₀(p)⁺` along the chain is 0, 1, 2 (swapped pairs 0, 1, 2) as in `Ramanujan167.lean`'s comment (only the 83 and 167 swaps are kernel-checked).

## 6. What remains open (quoted)

1. The data `ssJ`, `brandt167`, `mass167`, `isoNbr` come from Sage (`BrandtModule(167)`, `supersingular_j_polynomial(167)`). Proved: `brandt167` = `Φ₂`-root-multiplicity matrix on `ssJ`
   (`fibrePoly_phiTwo_ssJ`), = Vélu 2-isogeny counts (Part A), Ramanujan (`brandt167_ramanujan`). NOT proved: that the `ssJ i` are the supersingular `j` (FLT's `ssJSetHasse` quantifies over every curve of that `j`), that `brandt167` is
   FLT's `classSetHeckeMatrix` for the maximal order (this is `Bridge167`), and that `mass167` is `12/|Aut|`.
2. `Bridge167.e`, `hT2`; `cm0_fixed`/`cm1_fixed` hypotheses `h1`; `hcomm` (see 3).
3. FLT's Cerednik-Drinfeld datum for `ssFrobMatrixC` (see 4).
4. The bridge from these finite Hecke matrices to `weilForm` is a trace-formula identity that is not in Lean (unchanged from `Ramanujan167.lean`).
5. Ideas not done: the same unconditional Vélu witnesses at 83 and 41; `Φ₂` at the other ℓ (`phiThree`?) for `B₃(167)`; supersingularity of `ssJ i` via the Hasse invariant of `witCurve i` (it is a `Fin 15`-indexed concrete curve now, so `HasseInvariant` can be evaluated on it: this is the natural next step and is cheap).

Note: the repo's post-Bash hook reports "not in statements.lock" for the many new `Theorems/` stubs of other branches; unrelated to these files.
