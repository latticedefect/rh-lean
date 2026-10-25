# Anthropic Langlands--Tunnell / JL exactness audit -- 2026-09-13

## Bottom line

The pinned Anthropic source contains more of the arithmetic crossing than the
public theorem statement exposes.  Its public cusp-realization theorem returns
only `HeckeEigensystem.AgreesAwayFromFinite Pi Φ'`, but the checked solution
chooses `Φ'` by changing only the level of `Pi`; its `a` and `b` coefficient
functions are definitionally unchanged at **every** finite place.

This removes a prospective exceptional-prime obstruction once a stronger
public theorem is exported.  It does **not** by itself construct a
`HeckeEigensystem` from the RHClose Brandt carrier, identify the photon
complement with the automorphic cuspidal space, or prove the required
cut-trace/covariance equality.  RH is not proved.

## Exact upstream findings

1. The bare `HeckeEigensystem` input has only four fields: a level, a proof
   that the level is nonzero, and coefficient functions `a` and `b` on finite
   places
   ([`Def_AutomorphicForm_HeckeEigensystem.lean:9-18`](../../external/anthropic_flt_selected_2026_09_12/Definitions/Def_AutomorphicForm_HeckeEigensystem.lean#L9-L18)).
   It imposes no Euler, automorphy, or cuspidality law by itself.  Its
   `AgreesAwayFromFinite` predicate is exactly finite-exception equality of
   both coefficient functions ([lines 37-39](../../external/anthropic_flt_selected_2026_09_12/Definitions/Def_AutomorphicForm_HeckeEigensystem.lean#L37-L39)).

2. `JLData` stores the local depth function `m`, its positivity and local
   triviality conditions, the coefficient functions `a` and `ad`, boundedness,
   transformation laws, a lower-support condition, and nonvanishing
   ([`Def_LanglandsTunnell_JLData.lean:35-68`](../../external/anthropic_flt_selected_2026_09_12/Definitions/Def_LanglandsTunnell_JLData.lean#L35-L68)).

3. `IsJLNice` is formulated for an already supplied `HeckeEigensystem Pi` and
   records the twisted functional-equation package
   ([`Def_LanglandsTunnell_JLData.lean:98-121`](../../external/anthropic_flt_selected_2026_09_12/Definitions/Def_LanglandsTunnell_JLData.lean#L98-L121)).

4. `FinWhittakerDatum` gives the unramified Hecke eigenfunction law and central
   eigenvalue law away from its finite set `S`
   ([`Def_LanglandsTunnell_JLConverse.lean:162-187`](../../external/anthropic_flt_selected_2026_09_12/Definitions/Def_LanglandsTunnell_JLConverse.lean#L162-L187)).
   The resulting global candidates `jlSeries` and `jlForm` are explicit
   ([lines 279-295](../../external/anthropic_flt_selected_2026_09_12/Definitions/Def_LanglandsTunnell_JLConverse.lean#L279-L295));
   the synthesis layer defines the corrected `jlSeries'` and `theForm`
   ([`Def_LanglandsTunnell_JLSynthesis.lean:223-241`](../../external/anthropic_flt_selected_2026_09_12/Definitions/Def_LanglandsTunnell_JLSynthesis.lean#L223-L241)).

5. The JL-data construction accepts an arbitrary lower depth profile `mlow`
   and returns `J` with `mlow v ≤ J.m v`
   ([`Thm_LanglandsTunnell_Converse_exists_jlData_isJLNice_of_forall_isNicePinned.lean:9-35`](../../external/anthropic_flt_selected_2026_09_12/Theorems/Thm_LanglandsTunnell_Converse_exists_jlData_isJLNice_of_forall_isNicePinned.lean#L9-L35)).

6. The public cusp theorem returns a genuinely cusp-realizable `Φ'` and only
   publishes `AgreesAwayFromFinite Pi Φ'`
   ([`Thm_LanglandsTunnell_Converse_exists_isArithGenuineCuspRealizable_of_isJLNice.lean:51-67`](../../external/anthropic_flt_selected_2026_09_12/Theorems/Thm_LanglandsTunnell_Converse_exists_isArithGenuineCuspRealizable_of_isJLNice.lean#L51-L67)).

7. Inside the exact solution, however, `withLevel Pi N hN` copies `Pi.a` and
   `Pi.b` definitionally
   ([`S_LanglandsTunnell_Converse_exists_isArithGenuineCuspRealizable_of_isJLNice.lean:2237-2242`](../../external/anthropic_flt_selected_2026_09_12/P2M/Sol/S_LanglandsTunnell_Converse_exists_isArithGenuineCuspRealizable_of_isJLNice.lean#L2237-L2242)).
   Its advertised away-from-finite relation is then witnessed by the **empty**
   exceptional set and two `rfl` proofs
   ([lines 2244-2246](../../external/anthropic_flt_selected_2026_09_12/P2M/Sol/S_LanglandsTunnell_Converse_exists_isArithGenuineCuspRealizable_of_isJLNice.lean#L2244-L2246)).
   The final solution chooses exactly this `withLevel` object
   ([lines 15510-15520](../../external/anthropic_flt_selected_2026_09_12/P2M/Sol/S_LanglandsTunnell_Converse_exists_isArithGenuineCuspRealizable_of_isJLNice.lean#L15510-L15520)).

Therefore the loss of exact all-place Hecke coefficients is an **interface
loss**, not a loss in the constructed witness.  Because `withLevel` is private
and the public theorem is opaque, RHClose cannot recover the definitional
equalities from the public theorem alone.  The clean upstream change is a
stronger exported theorem (or corollary) whose conclusion includes
`∀ v, Φ'.a v = Pi.a v ∧ Φ'.b v = Pi.b v`.

8. There is also a more direct route over `ℚ` that bypasses the
   Langlands--Tunnell functional-equation reconstruction.  The retained theorem
   `exists_level_isArithGenuineCuspRealizable_of_continuous_cuspidal_heckeEigen_rat`
   accepts an explicit adelic function `h` together with continuity, rational
   left invariance, central equivariance, cuspidality, growth, sphericality,
   Hecke-eigenfunction and central-eigenvalue hypotheses
   ([`Thm_AutomorphicForm_exists_level_isArithGenuineCuspRealizable_of_continuous_cuspidal_heckeEigen_rat.lean:18-49`](../../external/anthropic_flt_selected_2026_09_12/Theorems/Thm_AutomorphicForm_exists_level_isArithGenuineCuspRealizable_of_continuous_cuspidal_heckeEigen_rat.lean#L18-L49)).
   It returns a genuine cusp realization of exactly `⟨N, hN, a, b⟩`
   ([lines 50-54](../../external/anthropic_flt_selected_2026_09_12/Theorems/Thm_AutomorphicForm_exists_level_isArithGenuineCuspRealizable_of_continuous_cuspidal_heckeEigen_rat.lean#L50-L54)).
   Therefore a genuine quaternionic Jacquet--Langlands lift producing `h`
   would feed the Anthropic cusp machinery directly and preserve the packet's
   coefficients, with no `AgreesAwayFromFinite` weakening.

## New local finite theorem

RHClose now proves the basis-free simultaneous spectral decomposition before
asking for any arithmetic Jacquet--Langlands identification:

- reciprocal-Eichler normalization makes every Hecke matrix symmetric
  ([`JacquetLanglandsAdelicLift.lean:138-165`](JacquetLanglandsAdelicLift.lean#L138-L165));
- casting preserves all-index tower commutation
  ([lines 167-177](JacquetLanglandsAdelicLift.lean#L167-L177));
- the canonical normalization preserves that commutation
  ([lines 179-217](JacquetLanglandsAdelicLift.lean#L179-L217));
- the normalized family is symmetric and pairwise commuting as Euclidean
  linear maps
  ([lines 219-249](JacquetLanglandsAdelicLift.lean#L219-L249)); and
- joint-packet membership is exactly the all-index eigenvalue law
  ([lines 251-269](JacquetLanglandsAdelicLift.lean#L251-L269)); and
- Mathlib's commuting-symmetric-family theorem gives both spanning by and an
  internal orthogonal direct sum of the all-index joint eigenspaces
  ([lines 251-282](JacquetLanglandsAdelicLift.lean#L251-L282)).

Thus a common finite Hecke packet decomposition is no longer an extra field of
`CanonicalCenteredCutTraceMatch`.

## Exact remaining seam

The preferred finite arithmetic crossing can now be stated without hiding
linear algebra:

1. choose the rational-place/index identification and the central coefficient
   `b`, then package every non-photon joint Brandt character `χ : ℕ → ℝ` as
   the bare data of an Anthropic `HeckeEigensystem`;
2. construct the classical Jacquet--Langlands adelic cusp function attached to
   each non-photon Brandt packet and prove the explicit continuity,
   automorphy, cuspidality, growth, spherical, Hecke and central eigenlaws
   required by the direct `ℚ` theorem;
3. prove the photon line is the complete Eisenstein contribution and that the
   remaining joint eigenspaces, including their multiplicities, exhaust the
   selected cuspidal space;
4. identify the resulting packet trace with the selected Anthropic `cutTrace`;
5. identify that packet sum with `compactHorizonPairCovariance`; and
6. combine it with the still-required orientation-energy realization and
   compact-cutoff limit.

The structure constructor in step 1 is elementary, but the correct place-index
map and `b` normalization are substantive.  Steps 1, 2's Jacquet--Langlands
construction, 3, 4, 5, and 6 are not supplied by the source inspected here.
Once step 2's explicit hypotheses exist, the retained direct theorem gives the
exact cusp realization without an exceptional-prime loss.  The longer
Langlands--Tunnell route remains an alternative, but would additionally need
its functional-equation/Whittaker/non-Eisenstein hypotheses and the stronger
public exactness export described above.

## Source integrity

The selected bundle is pinned to Anthropic commit
`aa2d8b34692b16c70f699536de0d8e75b9a3e9ef`.  Its manifest currently covers
57 files and 2,547,309 bytes; every listed byte count and SHA-256 was checked
against the local bundle with zero mismatches.  All ten eigensystem,
Langlands--Tunnell, and direct cusp-realization interface files added in this
pass compare byte-for-byte with the pinned partial
upstream checkout.  This is a source-reading bundle: upstream uses Lean 4.33.1
and the selected files' transitive dependency closure was not compiled in
RHClose's Lean 4.28.0 toolchain.
