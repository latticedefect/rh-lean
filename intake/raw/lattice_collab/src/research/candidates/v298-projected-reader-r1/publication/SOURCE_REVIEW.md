# V298 projected reader: intended-object source review

**Verdict: SOURCE PASS, pending a fresh integrated rebuild and a complete transitive axiom audit.**
I found no DEFECT. There are four NOTEs and one GAP, listed below. This is a semantic review of the source only; it is **not acceptance**.

Provenance: a fresh `rh:reviewer` subagent, not the author, working in a bounded context. It ran no Lean, lake, build or math programs. It read no transcripts. It wrote nothing under the project.

## Hashes (all re-hashed; every one matches the manifest)
- Manifest `MATHEMATICS_DEVELOPMENT_RESULT.json`: 5c0c7b29…1a45. PACKET.json: 396bdb01…06aa.
- The 15 listed sources match `source_sha256` exactly:
  - Reader 47283a7b
  - Arithmetic 7dbcc499
  - Descent 5b333127
  - ArithmeticPrefix 71b8b783
  - Variance 09051a2b
  - CubicStability e72cb439
  - Kernel 40c07794
  - Combined caf861d9
  - OriginalMellinRH 30f91925 (equal to the packet's `formal/modern/OriginalMellinRH.lean`)
  - HolomorphicRH 420ae929
  - MultiplierAlgebra 0f160c8d
  - Continuum a0aa3613
  - Mellin 4fac1b58
  - MultiplierIntegral f0cb8823
  - RH ea5bbb32
- Upstream sources I read, whose hashes match DEVELOPMENT_PLAN:
  - WindowLPFindings.lean 679ea1b5
  - DeterminantTransfer.lean (V291) a27a2355
  - EndpointBounds.lean 578cc76f
  - V295 FullConvolutionSupport 7d714520

## Main theorem (ProjectedRH.lean:17-18)
```
theorem riemannHypothesis_of_projectedTwoWidthBound
    (h : ProjectedTwoWidthBound) : RiemannHypothesis
```
`h` is the sole hypothesis. `RiemannHypothesis` is Mathlib's definition (Mathlib/NumberTheory/LSeries/RiemannZeta.lean:160). It is not shadowed by anything in the owned or upstream sources (checked by grep).

`ProjectedTwoWidthBound` is defined at ProjectedReader.lean:31-33:
```
∀ ε : ℝ, 0 < ε → ∃ C X0 : ℝ, ∀ x : ℝ, X0 ≤ x →
  |Dtilde x 2 V282.f| + |Dtilde x 4 V282.f| ≤ C * x ^ ε
```
This matches the packet endpoint word for word: ∀ε>0 ∃C X0 ∀ real x≥X0. The quantifier order is correct and nothing is weakened. x is real and `x^ε` is `Real.rpow`. Because X0 is existential, the bound is never required at small or negative x.

## Checks

**1. Intended objects. PASS**
- `V282.blk x w = Ico ⌈x⌉₊ ⌈w*x⌉₊` (WindowLPFindings:36). `kW` is literal (:44). `f n = Λ n − 1` uses Mathlib `ArithmeticFunction.vonMangoldt` (:33).
- `logMean`, `ell`, `variance`, `b` and `ktilde = kW − b·ell` (Reader:15-25) form the ordinary-log projection of kW on the literal block. `Dtilde` (:27-28) sums over the literal block.
- `b` divides by `variance`. `variance_pos` (Reader:83-95) is proved for every real x≥256 and w∈{2,4}, using the two points ⌈x⌉₊ and ⌈x⌉₊+1. It is used where needed: `ktilde_log_moment` (:107), `scaledBeta_eq` (Continuum:451). The quantitative floor `variance_lower` (Variance:76) is also proved.
- The continuum `V_pos` (Continuum:160) is proved and used in `Cbeta_nonneg` and `V_D_mul_M` (MultiplierIntegral:241).
- I re-derived the continuum kernel by hand: `kappa = A/u − L/√u − β(log u − mean)` (Continuum:23-24). Each part matches the exact limit:
  - A = ∫u^{-1/2}
  - L = ∫u^{-1}
  - mean = wL/(w−1)−1
  - V = ((w−1)²−wL²)/(w−1) = ∫(log u−mean)²
  - B = 4L(√w−1)−(√w+1)L² = ∫(A/u−L/√u)log u
- `ktilde_eq_scaled` (Continuum:458) is an exact finite identity linking the discrete objects to the grid; there is no approximation in it.

**2. Unconditional combined bound. PASS**
- `combined_abs_le` (Combined:483-485): for x≥256 and w=2∨4,
  `|Dtilde x w V282.f + Σ_{q∈Icc 2 (V295.Q x w)} Λ q · lowerColumn x w q| ≤ 13*C0*(1+log(4x))`.
- Only the combined expression is bounded. Neither summand is claimed bounded.
- The bound goes through the exact identity `exact_descent_centered` (Descent:94) and `fullWeighted_abs_le` (Combined:445).
- `lowerColumn` (Descent:13-15) uses the literal ktilde, `P_E (V295.E x)` and the literal block.
- C0 = 2M0+3J0 and B0 = 8192·log4/log(7/5)² (Reader:35-38) are explicit. B0 matches my recomputation of |b| ≤ 4x·(8/√x)·log4 / (x·log(7/5)²/256).
- The upstream helpers are unconditional: V291 `block_card_le_seven_halves`, `kW_abs_le` and `block_subset_four` need only x≥128 and w=2∨4; V295 `E`, `Q` and `lower_support_bounds` are literal.

**3. Suppliers. PASS**
- `pointwise_error` (Continuum:922): |ktilde − x^{-1/2}κ(n/x)| ≤ Ckappa/(x√x). Its only hypotheses are hx, hw and block membership.
- `actual_reader_error` (Continuum:947): |Dtilde f − Y| ≤ 4·Ckappa·(1+log 4x)/√x. Same hypotheses.
- The grid errors (`grid_error_of_lipschitz` :246, `seven_grid_errors` :657) carry analytic hypotheses on F. Those are discharged for the seven concrete functions (:591-598), and the real-ceil endpoints are kept.
- Mellin pieces:
  - `Y_isBigO_rpow` (Mellin:79) derives every ε from `h` plus the bounded error.
  - `differentiableOn_mellinReader` (:222) covers Re s>1/2.
  - `differentiable_correction` (:298) is entire. It is the literal n∈Ico 1 ⌈w⌉₊ correction, including n=1.
  - `productContinuation_eq_integral` (:586) and `productContinuation_eq_LSeries` (:603) hold for Re s>1. The latter is proved by absolute interchange (`integral_tsum_dilate_inv` :389) against the actual `LSeriesSummable` of Λ−1.
  - `kernelSum_eq_lower` (:493) correctly reduces x≤1 to the n<w correction. The n=0 term vanishes through `hK0` and the definition of `LSeries.term`.
- I checked the change of variables by hand: ∫x^{-s-1}Σf(n)K(n/x)dx = L(f,s)·∫K(u)u^{s-1}du = L(f,s)·M(s−1).

**4. Multiplier. PASS**
- `Continuum.M w z = ∫_1^w (kappa w u)·u^z` (MultiplierIntegral:34) uses the same `kappa` as the error suppliers. `Mellin.integralMultiplier` (Mellin:26-27) is syntactically identical to it, and ProjectedRH:29 unfolds both.
- `D_mul_M` (:192) proves D z·M w z = Apoly·w^z + Bpoly for every complex z. The proof is FTC with an explicit primitive (:121-182), with no division.
- `V_mul_Apoly`/`V_mul_Bpoly` (:218-234) match `widthAhat`/`widthBhat` (Algebra:135-146), using V·β = B with V≠0.
- `resultant_factorization` (Algebra:378): z³(z+½)(z+1)²·qhat, under r²=2 only.
- The coefficient signs and stability (Algebra:529) come from proved enclosures:
  - log 2 from 24 series terms (:417)
  - √2 from squares (:427)
  - `norm_num` rational comparisons
  - Routh–Hurwitz (CubicStability:17), with every hypothesis discharged
- `common_zero` (MultiplierIntegral:256) is stated on the OPEN band −1/2<Re z. It uses `actual_common_mode_eq_zero` (Algebra:640), which is valid for an arbitrary t, so it is stronger than needed. The cases z=−½ and z=−1 are excluded by the strict inequality.
- `differentiable_M` (:347) is proved by dominated differentiation.

**5. Coverage and endpoint. PASS**
- `riemannHypothesis_of_multiplier_continuations` (HolomorphicRH:17-24) has hypotheses hM and hG (holomorphy on Re s>½), hseries (Re s>1) and hcover (Re s>½, s≠1). All four are discharged at ProjectedRH:23-40.
- Coverage: if M₂(s−1)=0, then M₄(s−1)≠0, because otherwise `common_zero` gives s=1. The band condition passed is (−1)/2<(s−1).re.
- The endpoint uses the identity theorem, plus the ODE M·ζReg′ = −ζReg(M·ζSing+G) on the band. ζReg vanishes locally at an off-line zero ρ′≠1 with M(ρ′)≠0 (`eventually_eq_zero_of_deriv_eq_mul`). That contradicts ζReg(2)≠0.
- `zetaReg`/`zetaSing` (OriginalMellinRH:31,58) are built from Mathlib's `riemannZeta`. `deriv_zetaReg` (:73) uses Mathlib's `LSeries_vonMangoldt_eq_deriv_riemannZeta_div` and `LSeries_one_eq_riemannZeta`.
- `vonM n := (vonMangoldt n : ℂ)` (:70) is a definitional cast of Mathlib's vonMangoldt, and `LSeries 1` is Mathlib's constant-1 sequence.
- `LSeries_actual` (Mellin:378) identifies L(f) with L(vonM)−L(1). `exists_zero_re_gt` reflects zeros with Re<½ through the functional equation.

**6. No smuggled suppliers. PASS**
- Grep across all 15 sources: there are no `sorry`, `admit`, `axiom`, `native_decide`, `opaque`, `implemented_by`, `extern`, `set_option`, `variable`, `instance`, `macro`/`notation`/`elab`, `Classical.choice` or `choose` tokens. The only hits for "axiom" are in doc comments (Mellin:8, Continuum:6, RH:8, Algebra:19,505).
- `decide` appears only on tiny ℕ facts (Cubic:46, Algebra:635-636), checked in the kernel.
- No `def` encodes a conclusion. `cutY`, `correction`, `productContinuation`, `M`, `D`, `Apoly` and `Bpoly` are concrete constructions.
- The top-level hypotheses of each supplier in the main chain are only hx, hw, hs, h or block membership, and every lemma premise is discharged by a term.
- The internal Abel lemmas `hF` (Combined:160,180) and `hlt` (:368) are discharged inside `fullWeighted_abs_le`, whose statement has only hx and hw.
- None of these hypotheses is vacuous. `h` is a nontrivial arithmetic statement, about f=Λ−1 rather than a degenerate object.

**7. Manifest scope. PASS, with NOTE 1**
- The manifest's `unproved` list (ProjectedTwoWidthBound, independent signed H, original TwoWidthBound and S/I) and its `review_scope` correctly say that nothing here proves H or RH.

## NOTEs and GAP
- **NOTE 1 (manifest wording).** The entry "Independent signed H" should name the signed projected lower-column law explicitly: Σ_{q∈Icc 2 Q} Λ(q)·lowerColumn x w q = O(x^ε) for w=2,4. Given `combined_abs_le`, that law is equivalent to `ProjectedTwoWidthBound` up to O(log x). It is the actual open supplier.
- **NOTE 2.** The packet's optional endpoint, a direct lower-column-bound ⇒ RH theorem, is not delivered. It is optional, so this is not a defect.
- **NOTE 3 (scope, AGENTS item 7).** H is plausibly RH-strength. By a heuristic explicit-formula argument, Y = O(log²x) under RH; this is not proved in either direction. The conditional theorem is a reduction to H, not progress on the uniform transfer or the signed one-height inequality.
- **NOTE 4.** OriginalMellinRH also carries the legacy twisted endpoints (:329, :402), which the main theorem does not use. They are harmless, but they will appear in the axiom audit.
- **GAP (for the later stage).** Every manifest `log_sha256` is e3b0c442…, the hash of an empty file. An empty log is not build evidence. Imported upstream code comes from the v295 `run/objects` .oleans (e.g. WindowLPFindings.olean cc71ca3e). A fresh integrated rebuild plus a transitive `#print axioms` audit must confirm three things:
  - that object/source correspondence;
  - that only propext, Classical.choice and Quot.sound appear;
  - that there is no `sorryAx`.

## Open items
1. `ProjectedTwoWidthBound` (H), or equivalently the signed lower-column subpower law.
2. The original TwoWidthBound and the S/I nodes.
3. An integrated rebuild with the transitive axiom audit, followed by final acceptance review.

**Scope:** source semantics of the 14 owned modules plus legacy OriginalMellinRH, at the hashes above. This covers (a) the unconditional combined bound for all real x≥256, w∈{2,4}, and (b) the conditional H ⇒ Mathlib `RiemannHypothesis`. No build, axiom or acceptance claim is made.
