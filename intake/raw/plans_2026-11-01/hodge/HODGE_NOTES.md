# Hodge index — notes (2026-11-01)

Tom: "should you try a hodge index, didn't openAI or anthropic have some new stuff on hodge", "so mine it".

Files: `Hodge.lean` (this folder; namespace `RH.Hodge`; 478 lines; no sorries; compiles at the pin with
`lake env lean intake/raw/plans_2026-11-01/hodge/Hodge.lean`, no errors and no warnings).
Imports: `Mathlib`, plus the sealed `Theorems.Thm_RH_Thesis_PhotonSplit_photon_split`,
`Theorems.Thm_RH_ConnectWeil_pfSpan_iff_index_le_one` and `Theorems.Thm_RH_ConnectWeil_pfSpan_iff_pfMat`.

## 1. Inventory of the source

Source (read-only): `new-physics/openai-math/lean/OAI/AlgebraicGeometry/Seshadri/`. Lean `v4.34.1`, Mathlib
`d13f23b7` (ours: `v4.33.1` / `0df444a`). It is OpenAI's formalization of maximal Seshadri constants on surfaces
(`Main.lean`: `maximalSeshadriConstants`).

- **Size:** 421 modules, 56,552 lines.
- **Checks:** grep finds no `sorry` and no `axiom`. The one hit for `extern`/`unsafe`/`native_decide`/`implemented_by`
  is a comment in `Cohomology/AffineDenominators.lean` ("adapted from an external source").
- **Hodge index is not there under any name.** No hit for Hodge, Castelnuovo, Severi, Néron, or signature. The
  ingredients are there.

**The model** (`Model.lean`):
- `Surface` is a scheme over `Spec ℂ` (fixed as ℂ). It is integral, `SmoothOfRelativeDimension 2`, and has a closed
  immersion into `complexProjectiveSpace N`.
- `LineBundle X` is a sheaf of modules that is locally ≅ `O`. Tensor and power exist (`Sheaves/TensorDivision`,
  `Sheaves/Restriction`). **No dual or inverse is constructed.**
- `LineBundle.IsAmple` means affine nonvanishing loci of sections of powers form a basis.
- `cohomology M n` is `Ext (O, M) n`. `eulerCharacteristic f d M` is `Σ_{n≤d} (-1)^n dim_ℂ H^n`.
- `selfIntersection S L := χ(L²) − 2χ(L) + χ(O)`.
- `curveDegree S L C := χ(L|_C) − χ(O_C)`.

**The pairing** (`Intersection/SurfaceTwistEuler.lean`):
`mixedEuler S L M := χ(L⊗M) − χ(L) − χ(M) + χ(O)`. This is the Riemann–Roch / Mumford definition of `L·M`.

Proved statements in `Intersection/` (exact names; `S : Surface`; `A`, `L` ample where `hA`/`hL` appear):

| theorem | file | statement |
|---|---|---|
| `mixedEuler_self` | BivariateSurfaceEuler | `mixedEuler S L L = selfIntersection S L` |
| `mixedEuler_comm` | CurveIdealDegree | `mixedEuler S L M = mixedEuler S M L` |
| `mixedEuler_tensor_right` / `mixedEuler_pow_right` | CurveIdealDegree / MixedIntersection | additivity in the 2nd slot, first slot ample |
| `mixedEuler_tensor_right_general`, `_tensor_left_general`, `_pow_right_general`, `_pow_left_general`, `mixedEuler_ample_twist_left` | IntersectionBilinear | full bi-additivity, for any `M N P`, given some ample `A` |
| `Surface.selfIntersection_tensor_general` | IntersectionBilinear | `(M⊗N)² = M² + 2 M·N + N²` |
| `Surface.selfIntersection_twist_general` | IntersectionBilinear | `(M^a⊗N^b)² = a²M² + 2ab M·N + b²N²` |
| `Surface.selfIntersection_pow`, `_twist`, `_twist_pow`, `mixedEuler_twist_pow` | BivariateSurfaceEuler | the same, for powers and twists |
| `Surface.twist_euler` | SurfaceTwistEuler | `χ(L^n⊗M) = χ(L^n) + χ(M) − χ(O) + n·(L·M)` |
| `Surface.power_euler_quadratic` | SurfaceQuadraticEuler | `2χ(L^n) = n(n−1)L² + 2n(χ(L) − χ(O)) + 2χ(O)` (Riemann–Roch shape) |
| `Surface.arbitrary_power_euler_quadratic` | GeneralSurfaceEuler | the same for **any** `M`, given one ample `L` |
| `generated_curveDegree_eq_mixedEuler`, `generated_curveDegree_eq_power_selfIntersection` | MixedIntersection, SurfaceQuadraticEuler | for `C ∈ \|L^d\|` integral: `deg_C M = d·(L·M)` |
| `cartier_euler_difference`, `IntegralCurve.cartier_euler_difference` | CartierEuler, ArbitraryCartierEuler | `χ(N) − χ(M) = χ(N\|_C)` for a Cartier curve `C` cut out by `M → N` |
| `IntegralCurve.ideal_mixed_degree` | CurveIdealDegree | `mixedEuler S M J = −curveDegree S M C` for `J = O(−C)` |
| `curveDegree_tensor`, `curveDegree_pow` | AmbientCurveDegree | the degree on a curve is additive |
| `IntegralCurve.ample_degree_positive` | SurfacePositiveSquare | `0 < curveDegree S L C` |
| `Surface.selfIntersection_pos` | SurfacePositiveSquare | `0 < selfIntersection S L` |
| `Surface.eventually_nonzero_power_section` | SurfacePositiveSquare | `L^n` has a nonzero section for `n ≫ 0` |
| `Surface.positive_square_eventually_effective` | PositiveSquareEffectivity | `0 < M²`, `0 ≤ L·M` ⟹ `∃ N>0, ∀ n ≥ N, ∃ s : O ⟶ (M.pow n).sheaf, s ≠ 0` |
| `Surface.positive_square_effective_divisible` | PositiveSquareEffectivity | the divisible-index variant |
| `Surface.effective_mixed_nonneg` | EffectiveDegree | `s : O ⟶ M.sheaf`, `s ≠ 0` ⟹ `0 ≤ mixedEuler S L M` |
| `IntegralCurve.negative_degree_section_zero` | CurveSectionDegree | a line bundle of negative degree on a curve has no sections |
| `Surface.cohomology_finite`, `Surface.H0_finite`, `Surface.power_H2_linear_bound` | SurfaceEuler, Cohomology/SurfaceH0Finite, Cohomology/GeneralSurfaceH2 | finiteness of cohomology; `h²(M^n) ≤ B + Cn` when `0 ≤ L·M` |
| `LineBundle.exists_ample_twist` | Geometry/AmpleFromCover | `∃ d>0, (L.pow d).tensor M` ample |

**Import closures** (Seshadri-internal; no other OAI modules):

| target | modules | lines |
|---|---|---|
| `IntersectionBilinear` | 256 | 35,526 |
| `PositiveSquareEffectivity` | 252 | 33,894 |
| `EffectiveDegree` | 265 | 36,879 |
| `AmpleFromCover` | 133 | 21,890 |

The union needed for Hodge index is **276 modules, 37,643 lines**: 63 Cohomology, 45 Sheaves, 40 Geometry,
34 Intersection, 25 Projective, 21 Divisors, 14 Bertini, and the rest.

**`intake/raw/thesis_lean_framework/Framework/NumberTheory/GrossKeating.lean`** (66 lines) is not usable.
- It has 6 `axiom`s: `bw32`, `bw32_rank`, `bw32_minNorm`, `bw32_rootless`, `whittaker_derivative_eq_intersection`,
  `tempered_at_ramified_from_rootless`.
- The last two conclude `True`. `representationDensityNorm2` is `opaque`.
- There is no intersection pairing in it. Nothing to mine.

## 2. What got proved (`Hodge.lean`)

### §1 Abstract Hodge index (Mathlib only)
`HodgeHyp B H := ∀ D, B D H = 0 → B D D ≤ 0`, for `B : LinearMap.BilinForm ℝ V`.
- `hodgeHyp_iff_not_exists`: this is the same as "no `D` with `B D H = 0 ∧ 0 < B D D`".
- `hodge_inequality` (needs `B` symmetric and `0 < B H H`): `B D D * B H H ≤ B D H ^ 2`.
  `hodgeHyp_of_inequality` gives the converse.
- `hodge_two_vectors`: in every plane `⟨u, w⟩` some nonzero `a u + b w` has `B ≤ 0`.
  `hodgeHyp_of_two_vectors` gives the converse.
- `posDef_finrank_le_one` (finite-dimensional): every positive-definite subspace has `finrank ≤ 1`.
- `span_posDef`: `span {H}` is positive definite of `finrank 1`.
- `hodge_index_abstract` packages all of these: negative semidefinite on `H⊥`, the Hodge inequality, and **exactly one**
  positive direction.

### §2 The dictionary with the sealed RH core
Set `B = negForm A₀ = −toBilin' A₀` and `H = x₀ = A₀⁻¹c` (the photon/pole direction). Then:
- `B(H,H) = −R`, where `R = ⟨c, x₀⟩`.
- `H⊥_B = c⊥`, the pole-moment-free classes.
- Hodge's "B negative semidefinite on H⊥" is photon-free positivity of `A₀`.
- Hodge's "one positive direction of B" is "A₀ has at most one negative direction".
- So the signs are flipped, and the photon plays the role of the ample class.

Theorems:
- `photonFree_iff_hodgeHyp`: photon-free ⟺ `HodgeHyp (negForm A₀) x₀`, for any `A₀`.
- `index_le_one_of_photonFree`: photon-free ⟹ the right side of `pfSpan_iff_index_le_one`, for any `A₀`.
- `photonFree_of_index_le_one`: the converse. It needs symmetry and `R < 0`, and goes **through the sealed
  `RH.Thesis.PhotonSplit.photon_split`** at `t = 0`: `Q(a x₀ + b w) = a²R + b²Q(w)`.
- `hodgeHyp_iff_index_le_one`: the precise correspondence. For symmetric `A₀` with `R < 0`: Hodge hypothesis for
  `(−A₀, x₀)` ⟺ `A₀` has no 2-dimensional negative subspace.
- `photon_is_ample_class`: `0 < negForm A₀ x₀ x₀` when `R < 0`.
- `photonFree_signature`: photon-free ⟹ `−A₀` has exactly one positive direction (subspace form).
- `pfMat_iff_hodgeHyp`: the sealed `PFMat x φ` ⟺ `HodgeHyp (negForm (gram x φ)) x₀`.
- `pfSpan_iff_hodgeHyp`: `PFSpan x φ` ⟺ the Hodge hypothesis. Uses the sealed `pfSpan_iff_pfMat`.
- `weil_hodgeHyp_iff_index_le_one`: on the Weil Gram matrix, Hodge hypothesis ⟺ one exceptional direction. It is
  composed from the sealed `pfSpan_iff_pfMat` and `pfSpan_iff_index_le_one`, with no symmetry of `gram` needed.

Reading: photon-free positivity (⟺ RH via the hub) is exactly **Hodge's hypothesis for the Weil form with the photon as
the ample class**. Weil's curve proof gets this hypothesis from geometry: positive square ⟹ effective ⟹ positive degree
against an ample class. §3 is that mechanism.

### §3 Hodge index for surfaces, from the Seshadri facts
`SeshadriSurface LB` abstracts Seshadri's types for one surface:
- `LB` stands for `LineBundle S.scheme`.
- `tensor` and `pow` are the line bundle operations; `IsAmple` is ampleness.
- `HasSection M` stands for `∃ s : O S.scheme ⟶ M.sheaf, s ≠ 0`.
- `mixedEuler` and `selfIntersection` are Seshadri's pairing and square.

`SeshadriFacts` has 10 fields. Each is the statement of the Seshadri theorem with the same name, with only those types
abstracted:
`mixedEuler_self`, `mixedEuler_comm`, `mixedEuler_tensor_right_general`, `mixedEuler_tensor_left_general`,
`mixedEuler_pow_right_general`, `mixedEuler_pow_left_general`, `exists_ample_twist`,
`positive_square_eventually_effective`, `effective_mixed_nonneg`, `selfIntersection_pos`.

There is one extra hypothesis that Seshadri does **not** have: `HasDuals S := ∀ M, ∃ M', ∀ P, mixedEuler P (M ⊗ M') = 0`.
- Concretely, it is `(M.tensor M').sheaf ≅ O S.scheme`, i.e. the dual line bundle.
- From that iso, the numerical form follows in a few lines from `eulerCharacteristic_iso`, `moduleTensorIso` and
  `moduleTensorRightUnit`.

Proved:
- `hodge_index_surface`: for `H` ample, `M·H = 0 ⟹ M² ≤ 0`.
  - Proof: if `M² > 0`, positive-square effectivity makes `M^N` effective.
  - The dual has `M·M' = −M²`, so `L = H^d ⊗ M'` is ample with `L·M = −M² < 0`.
  - That contradicts `0 ≤ L·M^N = N·L·M`.
  - Strictness ("effective of degree 0 ⟹ trivial") is not needed.
- `exists_smul`, `exists_combo`, `self_of_combo`: integer combinations `aU + bW` are realized numerically, and their
  squares expand.
- `hodge_inequality_surface`: `D²·H² ≤ (D·H)²` for every line bundle `D`.
- `hodge_two_classes_surface`: for any `U, W` there are `a, b ∈ ℤ`, not both 0, with `(aU+bW)² ≤ 0`.
- `numTrivial_of_perp_sq_zero`: `D·H = 0 ∧ D² = 0 ⟹ D·E = 0 ∀ E`, i.e. negative definite modulo numerical
  equivalence.
- `hodge_index_theorem_surface` packages them: `H² > 0`, negative semidefinite on `H⊥`, the Hodge inequality, and
  definite modulo numerical equivalence.

**Status: the Hodge index theorem for surfaces is proved from stated Seshadri hypotheses (plus duals), not from a port.**
Hypotheses discharged by Seshadri as it stands: 10 of 11. Not discharged: duals.

`#print axioms`, from a scratch copy with the lines appended, run with `lake env lean`:
- All 26 declarations depend on `[propext, Classical.choice, Quot.sound]`.
- The one exception is `self_of_combo`, which depends on `[propext]`.
- The 26: `hodgeHyp_iff_not_exists`, `hodge_inequality`, `hodgeHyp_of_inequality`, `hodge_two_vectors`,
  `hodgeHyp_of_two_vectors`, `posDef_finrank_le_one`, `span_posDef`, `hodge_index_abstract`, `negForm_symm`,
  `photonFree_iff_hodgeHyp`, `index_le_one_of_photonFree`, `photonFree_of_index_le_one`, `hodgeHyp_iff_index_le_one`,
  `photon_is_ample_class`, `photonFree_signature`, `pfMat_iff_hodgeHyp`, `pfSpan_iff_hodgeHyp`,
  `weil_hodgeHyp_iff_index_le_one`, `hodge_index_surface`, `exists_smul`, `exists_combo`, `self_of_combo`,
  `hodge_inequality_surface`, `hodge_two_classes_surface`, `numTrivial_of_perp_sq_zero`, `hodge_index_theorem_surface`.

### What a full port would take
To replace `SeshadriFacts` by real theorems at our pin:
- Port the 276-module / 37.6k-line closure, v4.34.1 → v4.33.1, by copy-and-fix. Mathlib drift is unknown; the
  categorical sheaf/Ext API is the likely drift surface.
- Add a dual line bundle (`Hom(M, O)` with `M ⊗ M^∨ ≅ O`), about 0.5–1.5k lines in Seshadri's `Sheaves/` style.
- Under this session's rules (no `lake build`, single-file `lake env lean`), a multi-module port cannot be compiled,
  because intake files cannot import each other. It needs a `Vendor/` module chain built by the pipeline: a sealing
  job, alone.

## 3. Road to Weil's RH for curves (plan only; not attempted)

**Target:** `C/F_q` smooth projective of genus `g`, `N = #C(F_q)`, `|N − q − 1| ≤ 2g√q`.

**Weil's route** (Hartshorne V Ex. 1.9–1.10), on `X = C × C` over `k = F̄_q`, with `f₁ = pt × C`, `f₂ = C × pt`,
`Δ` the diagonal and `Γ` the graph of `q`-Frobenius:
1. Numbers:
   - `f₁² = f₂² = 0` and `f₁·f₂ = 1`;
   - `Γ·f₁ = 1`, `Γ·f₂ = q`;
   - `Δ² = 2 − 2g` and `Γ² = q(2 − 2g)`, by adjunction, since `Δ, Γ ≅ C`;
   - `Γ·Δ = N`, which is transversal because `dF = 0`.
2. Castelnuovo–Severi from Hodge index with `H = f₁ + f₂`: `D² ≤ 2(D·f₁)(D·f₂)`.
   - This is the abstract consequence of `hodge_inequality` applied to the 2-dimensional span `⟨f₁, f₂⟩`; it is a few
     hundred lines on top of `Hodge.lean`.
3. With `D = rΔ + sΓ`: `g r² − (N − q − 1) r s + g q s² ≥ 0` for all `r, s ∈ ℤ`. Taking the discriminant gives
   `(N − q − 1)² ≤ 4g²q`. This is elementary algebra.

**What exists:**

| piece | where | status |
|---|---|---|
| Hodge index (abstract and surface, conditional) | `Hodge.lean` here | proved, conditional on `SeshadriFacts` and duals |
| intersection pairing, Riemann–Roch for `χ`, positive-square effectivity | Seshadri | proved, but **over ℂ only** (`Surface.structureMap : _ ⟶ Spec ℂ`, `baseScalars ℂ`, `complexProjectiveSpace`); Weil needs `F̄_q`, char `p` |
| fibre products of schemes, smooth/proper morphisms, `OrderOfVanishing`, `AlgebraicCycle`, function fields, Weierstrass curves | Mathlib (`AlgebraicGeometry/Pullbacks`, `Morphisms/*`, `OrderOfVanishing`, `AlgebraicCycle/Basic`, `FunctionField`, `EllipticCurve/*`) | present; **no Riemann–Roch, no genus, no intersection theory, no Hasse bound** |
| places, divisors, `Divisor K F`, degree, principal divisors, pull/push along correspondences with degree formulas, `IsFrobeniusEndo` on function fields and on Pic⁰, `IsCurveOver` | `Vendor/FLT/Definitions/Def_AlgebraicCurve_*` (Correspondence, DivisorClassGroup, DivisorPushPull, FrobeniusEndo, FrobeniusEndoPic0, IsCurveOver, PlaceEvaluation, …), plus about 40 `Thm_AlgebraicCurve_Place_*` | present (function-field side); the correspondence machinery is the divisor-theoretic shadow of `Γ` |
| sealed Hasse/Stepanov: `RH.Thesis.RHCurves.riemann_hypothesis_hec` | `Theorems/Thm_RH_Thesis_RHCurves_riemann_hypothesis_hec.lean` | proved for hyperelliptic `y² = f(x)`, `d = deg f ≥ 3`, `f` not a square, `q > 6d`: `\|q − N_aff\| < 5d√q`. This is Stepanov's elementary method: weaker constant, affine count, hyperelliptic only |

**Plan and size** (rough):
- A. Generalize Seshadri from ℂ to an algebraically closed field `k`, and port it to the pin.
  - About 280 modules, 38k lines touched.
  - The ℂ-specific parts: `Surface`, `baseScalars`, `complexProjectiveSpace`, and the Bertini/generic-hyperplane
    files, which use an infinite field and countable specialization.
  - Hardest part; weeks of agent time.
- B. Dual line bundles on Seshadri's `LineBundle`: 0.5–1.5k lines.
- C. `C × C` as a `Surface` over `k`: smoothness of a product of curves and a Segre closed embedding. 3–8k lines.
- D. Curve theory not in Mathlib: genus, Riemann–Roch on curves, and adjunction for `Δ`, `Γ ⊂ C × C`.
  - Also needed: Weil divisor = Cartier divisor on a smooth surface, giving `O(Δ)` and `O(Γ)` as `LineBundle`s.
  - Also needed: transversality `Γ·Δ = N`.
  - 10–20k lines. FLT's divisor/correspondence files cover the function-field bookkeeping.
- E. Castelnuovo–Severi from `Hodge.lean`, plus the discriminant step: about 0.3–0.5k lines.

Total: about 50–70k lines (A dominates).

**Cheaper alternative: Bombieri–Stepanov.** It needs Riemann–Roch on `C` only (part of D, 3–6k lines), the rationality
of `Z_C(t)` (2–4k), and a generalization of the sealed Stepanov auxiliary-polynomial argument (`Vendor/Nov01/Stepanov*.lean`, intake `hasse/`)
from hyperelliptic to general curves (5–10k). Total about 15–25k lines, with no surface theory. It
proves the theorem but does not build the Hodge-index mechanism.

The Weil route is the one that exhibits "one exceptional direction + definite complement" in the proved case.
`Hodge.lean` §2 shows that rh-lean's photon-free positivity is the same signature statement, with the photon
as `H`.
