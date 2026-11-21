# hodge_cohomology — what the outside tree has on the Hodge side, against what our record has (2026-11-21)

Tom: "is there anything in apolge on the hodge index ?", "we need the hodge cohomolgoy".

The outside tree is `.lake/alpo/x/lean/src` (175,187 modules), read as text only (`find`, `grep`, `sed`); nothing built,
imported or copied. Nothing below was checked by Lean on their side.

## 1. Their tree: no Hodge index theorem found by name; the Hodge cohomology is there

Searched: file names over the whole tree for `hodge`, `signature`, `castelnuovo`, `intersectionform`, `indextheorem`,
`lorentz`; file contents for `HodgeIndex`, `hodge_index`, `IndexTheorem`, `signature (1`, `one negative`, reversed
Cauchy–Schwarz, `Lorentzian`, `negative definite` in `Formalism/HarderNarasimhan`, `Formalism/HermitianLattices`,
`Formalism/SizeWindowBrackets`, `GroundTheory/HeightsAndTheta/Heights` (with `Intersections`, 385 files, and
`HodgeLowerBound`, 255 files), `ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/ArithmeticIntersection` (24 files),
`…/ArakelovGeometry`, `PositivityTheory`. No hit for a Hodge index theorem. Not searched: file contents outside those
directories (a whole-tree content search does not finish).

1,057 files have `hodge` in the name. Most are Hodge–Tate (p-adic) material. Without those, by directory:
365 in `Development/AbelianVarietyTheory/Proofs`, 330 in `Development/AutomorphicSpectrum/Proofs`, 23 in
`GroundTheory/HeightsAndTheta/Heights`, 19 in `Development/WeilBound/CoreStatements`, 17 each in
`Development/AutomorphicArithmetic/ThetaCorrespondence` and `…/Foundations`.

What is there (statements as written in their files):

| object | file:line | what it is |
|---|---|---|
| `Omega s j` | `Development/AbelianVarietyTheory/Definitions/GaloisGeometry/CoeEqAlgebraMapZeroEquiv.lean:45` | the sheaf of `j`-forms of `s : X ⟶ Sp k`, the sheafification of `formsPre s j` |
| `hodgeH s j q := coh (Omega s j) q` | same file, `:50` | **Hodge cohomology** `H^q(X, Ω^j)`, a `k`-module |
| `hodgePull` | same file, `:161` | pullback `hodgeH s j q →ₗ[k] hodgeH s' j q` along `f` with `f ≫ s = s'` |
| `hodgeTrace` | `…/GaloisGeometry/OmegaPullOmegaTraceOfSecTraceOne.lean:218` | trace `hodgeH s' j q →ₗ[k] hodgeH s j q` for `f` finite étale |
| `UpperTheory.finiteDimensional_hodgeCohomology_of_smooth_proj` | `Development/AutomorphicArithmetic/CommutativeAlgebra/FiniteDimensionalHodgeCohomologyOfSmoothProj.lean:44` | for `Z` integral, smooth of relative dimension `d` and projective over `ℂ`: `hodgeH s a b` is finite dimensional for all `a, b` |
| `UpperTheory.Cb.hodgeTrace_eq_sum_clopen_decomposition` | `Development/AutomorphicArithmetic/Foundations/EtaleClopenDescent/HodgeTraceEqSumClopenDecomposition.lean:229` | the trace as a sum over a clopen decomposition |
| `ExistsHodgeCohomologyEquivCechDifferentials` | `…/Foundations/EtaleClopenDescent/` and `Development/AbelianVarietyTheory/Proofs/SatakeParameters/` | Hodge cohomology computed by Čech differentials |
| `GlobalTheory.T.cechDifferential_adjoint_cupProductPairing` | `Development/AbelianVarietyTheory/Proofs/DivisorProofs/CechDifferentialAdjointCupProductPairingStatement.lean:7` | the Čech differential is adjoint for the cup-product pairing (a duality pairing) |
| `HolomorphicLefschetzFormula` (a `Prop`), `hodgeTrace_of_lefschetz_and_groupSide`, `ksHodge_of_inputs` | `Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/LefschetzSigmaSums/HodgeTraceFromLefschetzAndGroupSide.lean:102, 167`; `HodgeTraceOfLefschetzAndGroupSide.lean:44, 53` | a holomorphic Lefschetz formula on Hodge cohomology, with fixed points matched to a count on the definite side (`MarkWeightedFixedPointEqDefinitePairOdd`, `TraceDefinitePairsEqAutomorphicTrace`), on Kuga–Sato varieties (`KSProj`, `KSBc`) |
| `IsHodgeGram` | `Development/AutomorphicSpectrum/Definitions/GlobalGeometry/IsHodgeGram.lean` | a Gram matrix `Γ_ij = π · hermForm Hm (W_i, W_j)` from a polarised abelian variety (the Riemann form), not an index statement |
| `sigForm N j`, `InFlagDomain`, `gram_signature_two_one_*` | `Development/AutomorphicSpectrum/Definitions/MetricPeriods/GramSignatureTwoOneEntryZeroZero.lean` | Hermitian forms of signature `(N − j, j)` and their period domains (the ball for `(2,1)`) |
| `Heights/HodgeLowerBound/` | `GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/` (255 files; `DataHodge.lean`: `ComponentDataHodge`, `IsSubbundle`) | a lower bound for a height with respect to the Hodge bundle |

This is the cohomology of honest schemes (over `ℂ`, Shimura and Kuga–Sato varieties). Not read: every proof; the 19 files
under `Development/WeilBound/CoreStatements` with `hodge` in the name; `ArithmeticIntersection`'s contents.

## 2. Our record already has the Hodge index theorem and the dictionary

`intake/raw/plans_2026-11-01/hodge/` (`Hodge.lean`, `HODGE_NOTES.md`), frozen as `RH.Hodge.*` (26 theorems, standard axioms):

- **The dictionary** (`photonFree_iff_hodgeHyp`, `hodgeHyp_iff_index_le_one`, `photon_is_ample_class`,
  `photonFree_signature`, `pfMat_iff_hodgeHyp`, `weil_hodgeHyp_iff_index_le_one`): photon-free positivity of the Weil Gram
  matrix is Hodge's hypothesis for `−A₀` with the photon direction `x₀ = A₀⁻¹ c` as the ample class; the form has exactly
  one exceptional direction. `x₀` is a hypothesis there (`A₀ x₀ = c`, `c·x₀ < 0`).
- **The Hodge index theorem for a surface** (`hodge_index_theorem_surface`, `hodge_inequality_surface`): proved for an
  abstract `SeshadriSurface` from ten `SeshadriFacts` and `HasDuals`. The ten facts are theorems of OpenAI's Seshadri
  development (`new-physics/openai-math/lean/OAI/AlgebraicGeometry/Seshadri/`, 421 modules, read only) for complex
  surfaces; duals are not there. Its cohomology is `cohomology M n := Ext (O, M) n`, with
  `mixedEuler L M = χ(L⊗M) − χ(L) − χ(M) + χ(O)` and a Riemann–Roch shape `2χ(Lⁿ) = n(n−1)L² + …`.
- Today (`plans_2026-11-21/hodge_kernel/HodgeKernel.lean`, skeleton): the vector `x₀` is the kernel of `ξ` for the
  whole-line form: `M₀(h) = −H₀(Φ, h)` for every window `h` (`poleMoment_eq_neg_H0`, from the sealed `kernelNull`), with
  `M₀(Φ) = ½`. So the degree of a class against the ample class is its pole moment.

## 3. Where a cohomology is needed

The surface proof (`hodge_index_surface`) uses the facts in this order: if `M·H = 0` and `M² > 0`, then (i) some power of
`M` has a section (`positive_square_eventually_effective`: Riemann–Roch, `χ(Mⁿ)` grows like `n²M²/2`, and the top
cohomology is bounded), (ii) a class with a section pairs nonnegatively with every ample class (`effective_mixed_nonneg`),
(iii) `H^d ⊗ M^∨` is ample for large `d` (`exists_ample_twist`, `HasDuals`) and pairs negatively with `M`. Contradiction.

Of these, (ii) and (iii) ask for a notion of "has a section" and an ample cone; (i) is the one that needs cohomology: a
dimension `h⁰` (or an Euler characteristic) on classes with a Riemann–Roch formula whose quadratic term is the pairing.
For the Weil form the pairing is `−H₀`, the ample class is the kernel of `ξ`, the degree is the pole moment, and for a
nonnegative window `e` the degree is `∫ e(w) e^{−w/2} dw ≥ 0`, which is (ii) for that class. What the record does not have
is (i): a cohomology of the object whose intersection form is the Weil form. By hand (not in Lean): taking "effective" to
mean "a nonnegative window" with no equivalence makes (i) empty, since a photon-free nonnegative window is zero; the
content is in classes up to an equivalence under which powers acquire sections.

What the record has near (i): Connes–Consani's Riemann–Roch for `ℤ` at the level of the curve
(`plans_2026-11-14/s_count/`: `dim H⁰ − dim H¹ = ⌈deg₂ D⌉′ + 1`); OpenAI's surface cohomology and the outside tree's Hodge
cohomology of §1, both for complex varieties.
