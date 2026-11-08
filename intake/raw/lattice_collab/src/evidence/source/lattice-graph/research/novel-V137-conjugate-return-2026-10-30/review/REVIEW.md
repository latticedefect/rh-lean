# Independent V137 review

2026-10-30. Reviewer: `/root/v137_reviewer`, a fresh nonauthor. **PASS at the stated Lean scope.** Separate **PASS at the stated paper/exact-external scope.** No mathematical correction is required. Root owns integration and promotion; this review does not promote the complete profile classification, weighted coverage, or any RH obligation.

The reviewed author freeze is `eb57657c7ae099a6195b46ffb7abc4f9bdc6af8fccdf7b239674df8dce2ba5fe`. All 24 frozen files remain unchanged. The four mathematical source SHA256 values are:

| Module | SHA256 |
|---|---|
| ConjugateSlice | `ea826456f16a6d7c8c14aa1f909fba713adc6825bfc11221fb7eb88428388d6e` |
| Operator | `1afce49eb91931fa82ccf5e17c9709a7f2a2ae40c9fd1f29f0998fb1d40000a4` |
| ConicArithmetic | `4342dee1067e27cbe04acbe8b398bedbe50b909d2fdfb05dfc113adead88e621` |
| ReturnLaw | `855ac52d64f024d1c41f36dc0f1943fe3f737fbd104d5e48892be9994df35995` |

## Exact Lean semantics

`InOriginalLattice` is the existing existential `physicalVec (latticeVec c)` with original integer coefficients, `physicalVec=k/12`, and the literal `Generations.octB` basis. It is not coordinatewise integrality in a substituted lattice. `slice_lattice_iff` proves both directions for arbitrary real `(a,b,c,d)` in coordinates `(a,0,0,b,c,0,d,0)`: `2a,c,3b,d−a−b` must be integers. Its explicit converse coefficient vector retains the half-integral scalar possibility and the factor-three coordinate.

The actual `star` and `fieldMul` tables are connected by definitional integer bridges to `Generations.starZ` and `fieldZ`. `octConj` negates coordinates 1–7, while `fieldConj` negates 4–7 only. The metric is `(1,2,3,6,1,2,3,6)` and the profile is the existing degree-eight `fieldNormPoly`, with no asserted abstract field identification.

For the real balanced outer vector `b=(s,u,0,0,t,0,0,0)`, `ckOperator` is exactly `−M_a c_K outer(b)/normSq(b)`. Since the imported `outer_square` proves `outer(b)^2=−normSq(b)^2 I`, `ck_inverse_composition` establishes `B A_b=M_a c_K`; the minus sign is required. `ck_outer_decomposition` first retains the imbalance polynomial. `ck_balanced_outer` removes it only under `s²+t²=2u²`. No circular forward convention is substituted.

`ck_represented_input_iff` and `ck_represented_pair_iff` quantify over every real input to the operator. Their hypotheses are explicit: nonzero balanced `b`, unit conic `6x²+3y²=1`, and nonzero input factor `i`. Balance supplies `u≠0`. The proved positive Gram determinant permits the imported V133 `factorization_iff_plane` to give the entire represented plane. The conversion through V134 `normalized_representation_iff` and `normalized_representation_output` forces `j=B bar(i)`. The resulting `ckIn/ckOut` coordinates have the correct signs, exchange of real parameters, and factor order. `ck_swap_composition` and `ck_swap_profile` prove the direct ordered composition and full polynomial-profile identity. They do not infer a semilinear operator from profile equality.

For integer outer data, `primitive_ck_pair_lattice_iff` requires `s²+t²=2u²`, `gcd(s,t)=1`, and `D>0`. It does **not** require a unit conic or primitive conic numerators. It proves simultaneous original-lattice membership exactly when

    λ=M m, μ=M n,  m,n∈ℤ,
    δ=gcd(3Q,2P+Q), M=D/gcd(D,uδ).

The first lattice coordinates and primitive balance supply `gcd(2s,t)=1`; Bézout forces both parameters to be integers before the remaining content/denominator argument. The imported integer gcd and denominator lemmas work for real parameters and signed integer data. No sampled rationality assumption is used.

`primitive_ck_represented_lattice_iff` adds the integer conic equation and combines the exact plane with this mesh. It still does **not** assume `gcd(P,Q)=1`. `ck_mesh_input_norm` and `ck_mesh_output_norm` give `2u²M²(m²+n²)`. `ck_mesh_input_ne_zero_iff`, `ck_return_norm_lower_bound`, and `ck_attained_least_return_norm` prove the exact nonzero domain, bound over every represented lattice pair, and attainment by `(m,n)=(1,0)`. The positive least physical norm is `2u²M²`; it is not field-norm J or an analytic gate bound.

The stronger orientation conclusions add `gcd(P,Q)=1`. `primitive_conic_odd`, `conic_denominator_three`, and `primitive_conic_not_three` establish the required parity and prime-three restrictions. `opposite_conic_delta_product` proves `δ(P,Q)δ(P,−Q)=3`. Primitive balance proves `3∤u`, and `gcd_conic_three` supplies the exact cancellation factor. Consequently `opposite_conic_mesh_ratio` retains both alternatives for the factor-three mesh change; `opposite_ck_minimum_ratio` with `D>0` proves two positive minima and the factor-nine change. These are coordinate orientations, not cancellation of external positive/negative histories.

## Independent build and dependency evidence

The fresh six-module build used the frozen `check.sh` with only `V137_BUILD_DIR` redirected to `review/build-fresh.zr6cmk5r`. It ran in pinned image `sha256:615d1fbcfd63347082d3d1c7bf03baf7d4cd9b752afdcf707ca03fab3a00bcea`, Linux ARM64, network disabled, Lean 4.28.0 and mathlib `8f9d9cff6bd728b17a24e163c9402775d9e6a365`. Default proof limits were retained. The initial sandbox attempt could not access Docker; its failed log is preserved separately. The authorized retry finished successfully without a warning or error.

All six fresh objects match the author objects byte for byte. The independently parsed source inventory has 68 public and 17 private declarations. The actual four-module environment adds 58 generated constants, giving 143 mathematical environment constants. Together with 32 named upstream suppliers, all 175 distinct names are audited; 260 raw outputs include deliberate overlap between source and environment audits. There are no missing or unexpected names, and only `propext`, `Classical.choice`, and `Quot.sound` occur.

The environment enumerator selects actual module indices, not merely public-name prefixes. All mathematical generated constants are included. Only the separately inspected Audit/Inventory command implementation auxiliaries are excluded from mathematical endpoints. Source scans supplement, rather than replace, the transitive axiom checks. No admissions, custom unproved axioms, native shortcuts, unsafe declarations or raised limits occur in the candidate or 18 reused local sources.

Every one of the 18 imported source/object pairs matches the independently preserved V136 release. The complete local import closure and actual object search precedence are checked. Relevant suppliers were read directly: V115 coordinates, conjugations, norms and physical lattice; V133 defect/Gram factorization; V134 normalized representation and outer square; V135 lattice and Bézout/denominator laws; V136 integer gcd equivalence. No old mathematical dependency was rebuilt merely to change its evidence format. Exact declarations, imports, object paths, axioms and hashes are in `REVIEW_VALIDATION.json`; `verify_review.py` reproduces these checks read-only.

## Separate paper and exact-external review

The discovery manifest SHA256 is `a779cb02385f2c4b53b25eb191be3b73152246bd383c24a0892d7fd65a814973`; all 19 files match. One `certify.py --check` replay passed, with matching stdout after the author's command/exit header. The independently written `paper_check.py` imports no discovery code. It reconstructs the original basis and two tables, the slice inverse and polynomial factor identity, all 80 stored pairs (64 nonzero and 16 zero), all 16 orientation submesh rejections, full ordered 8×8 operators, and 40 finite valuation comparisons. It checks the supplied nonprimitive labels rather than silently treating them as primitive. These are selected exact cases, not a parameter/shell scan or universal proof by samples.

The universal paper extension is sound at its stated scope. With `d=gcd(s,t)>0`, valuations of `d²|2u²` imply `d|u`, including prime two. The normalized balance forces odd primitive coordinates and `3∤U`, where `U=u/d`. The original slice conditions then give `λd,μd∈ℤ` and the remaining two content conditions, yielding the exact positive mesh `D/(dδgcd(D,U))`. Positivity gives unique integer parameters; the sum of two integer squares proves the minimum and its four axial attainments. Scaling the outer content changes the parameter mesh, not the attained physical norms.

The input-only rectangular mesh has area `D/(d²|U|δ)`. Dividing the return mesh area by this gives the stated integer index `|U|δD/(δg0)²`. Divisibility of both original coefficient vectors preserves the forced pair under common scaling; exact mesh necessity then proves joint coefficient primitivity iff `gcd(m,n)=1`. It does not imply separate primitivity of each factor.

For every prime, the valuation formulas follow from the gcd mesh. At three, `v₃(U)=0` is essential; at two, all normalized labels are odd. Removing common pair content proves the stated 3-adic and parity refinements, including a zero coordinate with infinite valuation. Primitive rational conic labels exist because common numerator content divides D prime by prime. Rational axis exclusions use the odd valuation of 2, 3 or 6, and do not exclude real-only axes from the real operator theorem.

The supplementary modulo-eight corollary explicitly uses the standard finite-field criterion `−2` is a square modulo an odd prime iff that prime is 1 or 3 modulo 8. A prime dividing U gives a nonzero square root of −1 and hence is 1 modulo 4; a prime other than three dividing D gives a square root of −2. The intersection is 1 modulo 8. This paper corollary is not required by the mesh proof and has not been formalized here.

General nonprimitive outer normalization, existence of primitive labels for all rational conic points, the explicit valuation/index/joint-primitivity/modulo-eight statements remain **paper_argument**; finite reconstructed values remain **exact_external**. The Lean scope is exactly the source hypotheses above. All outer labels, parameter zeros, both conic orientations, ordered factors and external history signs remain distinct. No complete exceptional coverage, original-weight calibration, signed every-height bound, uniform transfer or exact RH implication is supplied. The coordinate named `t` in these formulas is not the external analytic height.

No live review jobs or unresolved review work remain. Frozen author/discovery sources and prior releases were not edited. Later changes require reassessment of the affected evidence.
