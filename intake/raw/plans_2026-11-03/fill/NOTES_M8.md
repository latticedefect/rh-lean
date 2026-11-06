# Fill M8: `LevelData q` at 58 primes (2026-11-03)

Tom: "Fill it, let's go". M8 (STITCHES.md, chain I step 5; es_tower NOTES §3 blocker L1) = existence of `LevelData q`, so that
`LevelData.toCascadeLevel` gives a `CascadeLevel` with `hodge` proved at many primes. Lean: `FillM8.lean` (1945 lines, intake,
not built with `lake`; checked with lean-lsp only). `lean_verify` on `tower_levels`, `ram263`, `pencil293`, `gap263`, `ihara263`,
`BrandtCert.pencil_hodge`, `BrandtCert.lap_gap_two`, `BrandtCert.cascadeLevel_spec`: `propext, Classical.choice, Quot.sound` only.
No `sorry`, no `axiom`, no `native_decide`; `decide +kernel` (118 uses) only.

## 1. Route: (a) generic from FLT is not feasible; (b) certificates done

What FLT provides (read, not assumed), `Definitions/Def_QuaternionAlgebra_ClassSetHecke.lean`,
`Vendor/FLT/Definitions/Def_CerednikDrinfeld_ClassSetGraph.lean`, the two vendored theorems:
* `classSetHeckeMatrix U T : Matrix (ClassSet U) (ClassSet U) ℤ := of fun i j => heckeKernel U T j i`, `heckeKernel = Nat.card (HeckeIncidence …)`.
  So **nonnegativity is automatic** (a cast of `Nat.card`), but the index type `ClassSet U` is a quotient of units of `ℍ ⊗ 𝔸_f`, `Fintype`
  is a *hypothesis* everywhere, and no order with the right ramification is instantiated for a given `q`: no class number, no `ssCount`.
* `QuaternionAlgebra.IsEichlerOrder.exists_primeHeckeSet_eq_setOf_mul_of_isDefiniteRamifiedExactlyAt`: at the **ramified** prime `q' = q`,
  `classSetHeckeMatrix … (primeHeckeSet S q) = of fun i j => if classSetShift … π j = i then 1 else 0`. This is the Fricke / Atkin–Lehner
  involution as a permutation matrix (so route (a) would get `fr` and `B_fr` abstractly, if one had `T_2` and the instantiation).
* `ClassSetHeckeLaws` is a `Prop` **definition** (commutation of the `T_ℓ`, intertwining with degeneracy maps), used as a hypothesis in `classSetHeckeData`; not proved.
* Deuring bridge `ssFrobMatrixC = classSetHeckeMatrix` only for the Frobenius (`q'`) matrix, with a hypothesis `he` on `ClassSet ≃ ssPlaces`.
* **Not in FLT or the repo**: row sum `ℓ + 1` for `ℓ ≠ q`, mass self-adjointness (needs `classWeight`/reduced-norm adjointness of `T_ℓ`), `T_ℓ T_ℓ' = T_ℓ' T_ℓ`
  on the class set, Eichler's mass formula, the count `H(q) = ⌊q/12⌋ + ε`. So (a) yields only nonnegativity and the Fricke permutation; the three
  `BrandtFacts` fields that carry Perron–Frobenius (row sum, self-adjointness, positivity of masses) and the dimension are missing for every `q`. Route (b).

## 2. The data (`gen_m8.sage`, Sage 10.9 release 2026-05-04, run in this folder, 6 s)

Primes: **all 58 primes `11 ≤ q ≤ 293`**, total 719 classes, `H(q)` from 1 (q=13) to 25 (q=293). Includes the record's 23, 47, 107, 227, 263 and the
sealed 41, 83, 167. Not included: `q = 2, 3` (extra automorphisms in char 2, 3), `5, 7` (trivial, `H = 1`, masses 2, 3; would pass, range choice only), `q > 293`.
Per `q`:
```
S  = supersingular_j_polynomial(q)                  # sage.schemes.elliptic_curves.ell_finite_field
F  = GF(q^2, 's', modulus = x^2 - nr),  nr = least quadratic non-residue mod q     (j = a + b s)
js = roots of S in F, plus 0 if q = 2 mod 3, plus 1728 if q = 3 mod 4; sorted by (b, a)
B[i][j] = multiplicity of js[j] as a root of Phi_2(js[i], Y)   # Phi_2 = FLT's phiTwoC2/C1/C0 (same polynomial as Cert83), all roots asserted supersingular
mass[i] = 12/|Aut| = 3 (j=1728), 2 (j=0), 6 otherwise
fr[i]   = index of js[i]^q                                       # Frobenius = Fricke / Atkin-Lehner W_q
```
Sage-side asserts (all re-checked by the Lean kernel, so not trusted): row sums 3, `m_i B_ij = m_j B_ji`, `Σ mass = (q-1)/2`, `fr` an involution preserving `mass`
and `B`. Provenance check, **not** kernel-checked: `BrandtModule(q).hecke_matrix(2)` has the same characteristic polynomial as `B` and is isomorphic to it as a weighted
digraph (`brandt_iso = True` for all 58, in `m8_levels.json`). For `q = 41, 83, 167` the data is also isomorphic (weighted digraph), with the same charpoly and mass multiset,
to the **sealed** `Cert41.brandt`, `Cert83.brandt`, `brandt167` (`cmp_sealed.sage`). Provenance of the `j`'s (supersingularity), of `Φ₂`, and the identification with the
quaternionic Brandt matrix are Sage data, exactly as in Cert41/Cert83; the masses are `12/|Aut|` by the value of `j`, not computed from quaternion unit groups.
Files: `gen_m8.sage` (generator + proposal block), `gen_m8.log`, `m8_levels.json` (all data incl. the `j`'s as `(b, a)`, the char polys, the `LDLᵀ`), `gen_m8_lean.py`
(pure formatting of the Lean data section; the generic Parts 0 and 1 and the "named levels" block were written by hand around it), `cmp_sealed.sage`.

## 3. What the kernel checks (`FillM8.lean`)

* Part 0: verbatim copy of `es_tower/EsTower.lean` (intake files are not modules); replace by `import` when es_tower is promoted.
* `BrandtCert n` = integer `B`, `mass`, `fr`. `BrandtCert.Good c q` (one `decide +kernel` per level, `good<q>`):
  `n = ssCount q` (dimension = number of supersingular classes, `ssCount q = ⌊q/12⌋ + {0,2,1}` by `q mod 12 = 1, 11, other`), **Eichler's mass formula**
  `2 Σ mass = q − 1` (the completeness check on the listed `j`'s), masses `> 0`, `B ≥ 0`, row sums `3`, `m_i B_ij = m_j B_ji`, `fr` involutive, `mass ∘ fr = mass`, `B ∘ fr = B`.
* `BrandtCert.toLevelData : LevelData (Fin n)` (so `BrandtFacts` at `ℓ = 2`, `q`, Fricke; `primes = {2}`, `ℓ₀ = 2`), `LD<q>` for every level.
  `BrandtCert.cascadeLevel`, `cascadeLevel_spec`: `level = q`, `finrank V = ssCount q`, `0 < B H H`, `HodgeHyp B H` (the `hodge` field, Perron–Frobenius via `hodgeLap_hodge`).
* `RamCert n` = rational `L` (unit lower triangular, strict part stored) and `D`. `RamCert.Good r c` (`ram<q>`, `decide +kernel`): `N = L diag(D) Lᵀ` over `ℚ`
  for `N = s·M(8 − B²) + m mᵀ`, `s = Σ m`, and `D ≥ 0`. Generic proof (`ramanujan_sq`, the Cert83 proof with `n` and `41` made generic): a photon-free eigenvector has
  `λ² ≤ 8`. `D` has exactly one zero (the photon) at every level; largest numerator+denominator of an `L` entry has 30 digits (q=293). Consequences, generic and instantiated:
  `ramanujan_abs`, `ihara_rh` (roots of `2u² − λu + 1` on `‖u‖² = 1/2`), `pencil_hodge` (`HodgeHyp` of the pencil form with photon `1`), `lap_gap_two` (gap `3 − 2√2`);
  instantiated `pencil23/47/107/227/263/293`, `gap263`, `ihara263`. This is Ramanujan at `ℓ = 2` **unconditionally, by certificate, at every one of the 58 levels** (no Eichler correspondence).
* `LevelBundle q` and **`tower_levels : ∀ q ∈ levelPrimes, LevelBundle q`** (58 primes): `Good`, `Good` of the Ramanujan certificate, `n = ssCount q`, and a `CascadeLevel` with `level = q`,
  `primes = {2}`, `finrank = n`, `hodge`, `pos`.
* Representation note: `BrandtCert.B` is a plain function `Fin n → Fin n → ℤ` (turned into `Matrix.of` where needed) because `Decidable (∀ i j, 0 ≤ (B : Matrix …) i j)` is not found for the `Matrix`-typed field.

Not checked by Lean: that the integers are the Brandt matrix of the quaternion order of discriminant `q` (Sage data, §2); `Eichler correspondence` (L2) is untouched and unneeded here. Only `ℓ = 2` is present
(`LevelData.primes = {2}`); more primes `ℓ` need `B_ℓ(q)` (from `Φ_ℓ`) and the commutation `B_ℓ B_2 = B_2 B_ℓ` (`LevelData.B_comm`), same pipeline.

## 4. Is this a directed tower? No, and the maps are the remaining `CascadeBridge` field (not built)

`CascadeBridge` needs `ι` directed, `e : (L i).V →ₗ (L j).V` with `e_id`, `e_comp`, `e_B` (isometry of the Hodge form), `e_H`, `e_F`, `e_T`, the base `first = 167`, and `vis/U` with `U_compat`.
Findings from the data (so what a transition map between *these* levels would need):
1. **Photon normalisation** (DONE 2026-11-06, Part 3 of `FillM8.lean`: `normLevel`, `chain_photon_sq`). `toCascadeLevel` takes `H = m` (`Σ m = (q−1)/2`), so `B H H = ((q−1)/2)²`; `e_B` + `e_H` force `B_j(H_j,H_j) = B_i(H_i,H_i)`, impossible for `q_i ≠ q_j`.
   `first_eq` pins the base photon norm to `83²`. So the builder needs `H := (83/Σm)·m` (every field and `HodgeHyp` are invariant under a positive rescaling of `H`; a variant of `toCascadeLevel`, not done here).
2. **Fricke eigenspaces.** `e_F` + `e_B` make `e` an `F`-equivariant isometric embedding of positive definite spaces on `{Σx = 0}`, so `(n₊, n₋) = (#fixed + #2-cycles, #2-cycles)` of `fr` must be componentwise nondecreasing.
   Computed from `m8_levels.json`: **not monotone in `q`** (41: (4,0); 43: (3,1); 47: (5,0); 53: (4,1); 97: (5,3); 101: (8,1)), 40 of the 57 consecutive steps decrease in one coordinate. So the order is partial (e.g. 41 and 43 are incomparable; 53, with (4,1), dominates both).
   A directed family also cannot be finite (a finite directed preorder has a top element, and no listed level dominates both `n₊` and `n₋` of all others): the tower needs infinitely many primes.
3. **`e_T` at `ℓ = 2`** (2026-11-06: does NOT fail at `23 → 67`: `FillM8.lean` Part 4 `map23_67` builds an isometric, photon-, Fricke- and `T₂`-compatible `e`; level 23's spectrum `{3, φ⁻¹, −φ}` sits in level 67's. The general claim below is wrong for golden levels.) `e` must intertwine `T_2 = B₂ᵀ` for the shared prime `2`: the spectrum of `B₂(q)` on the cusp part must lie in that of `B₂(q')`. Different prime levels have different Hecke fields (Hecke eigenvalues of `S₂(Γ₀(q))` are not oldforms at `q'`), so this fails. Options: pairwise disjoint Hecke prime sets per level
   (`e_T` becomes vacuous, needs `B_{ℓ_q}(q)` with distinct `ℓ_q`), or a different choice of what is kept in a level.
4. **The real content is not the abstract embeddings.** Abstractly, positive definite `F`-isotypic spaces embed once the dimensions allow; what is not available is `U`/`vis`/`U_compat`/`U_weil`/`U_T`/`vis_exhaust`
   (STITCHES M1): `e` must be the one for which `weilForm x g = −B(U g, U g)` is compatible along `e`. That is RH-strength and untouched by this fill.
Needed to build the maps: (1) the renormalised builder, (2) a monotone cofinal chain of primes for `(n₊, n₋)` (or a family indexed by a poset with a chosen sparse chain), (3) a choice of `F`-equivariant isometric `e` along the chain (Hilbert-space colimit, functorial), (4) a resolution of `e_T` (disjoint prime sets or Hecke-compatible gluing), (5) M1.

## 5. Re-run
`cd` here; `sage gen_m8.sage` (writes `m8_levels.json`), `python3 gen_m8_lean.py` (writes `_data.lean.txt`, the Part 2 body), splice after Part 1. Lean: `lean_diagnostic_messages` on `FillM8.lean` is clean (no errors, no warnings in Parts 1 and 2; Part 0 has the linter warnings of `EsTower.lean`).

## 6. The tower by level divisibility (2026-11-06)

Distinct prime levels do not carry a `T₂`-compatible tower (Part 4 and the scan in LIVE_PROOF §8: of the 58 levels only
`23 → 67` and `23 → 199` join; nothing leaves 67, 107, 167 or 199). The standard Hecke-compatible tower is `167 → 167·N`
by degeneracy maps. Part 5 builds the first rung, `N = 3`: `gen_501.sage` (proposal block filled before the run) generates
the level-3 Eichler level in the 167 algebra in the supersingular model of `gen_m8.sage` (56 classes `(E, C₃)`; charpoly of
`T₂` = Sage's `BrandtModule(167, 3)`), `l501.json` is its output. Kernel-checked: `good501`, `fib501`, `hecke501`, `fr501`.
`formC_pull`: along a fibre map of index `ψ` the `J` part of `c J − Lap` scales by `ψ²`, the `Lap` part by `ψ`; so the
level-`167·N` form is `(1/ψ) J − Lap` (`toCascadeLevelC`) and the map is `ψ^{−1/2}·pull`. `map167_501`: isometry, photon,
Fricke, `T₂`. Next: `N = 5, 7, …` (each `T₂`-compatible since `2 ∤ N`), the maps `167·N → 167·NM`, and `e_comp`.
Part 6 (same day; Tom: "Yes, 167·5"): the tower convention, form `ψ⁻² J − ψ⁻¹ Lap`, photon `m_N`, map = plain pullback
(rational, composable: indices multiply), `CascadeLevel.scaleForm`, `towerLevel`, the generic `towerLevel_transition`
(integer hypotheses only). `gen_167N.sage N` generalises `gen_501.sage` (over GF(167⁸)); `l167x5.json`: level `167·5`,
84 classes, charpoly = Sage's `BrandtModule(167, 5)`. `map167_835`, and `map167_501T` (167·3 in the tower convention).
