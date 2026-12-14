# tensor_watch — what OpenAI's ERH tensor is (spec, written before the run)

Sources. Lean: the port `Ports/OpenaiErh/OAI/NumberTheory/ExtendedRiemannHypothesis/` (paths below are relative to it;
`../Transcendence/` is `Ports/OpenaiErh/OAI/NumberTheory/Transcendence/`). Paper: OpenAI, "The extended Riemann hypothesis
for Dedekind zeta functions", December 11, 2026, TeX source
`The-extended-Riemann-hypothesis-for-Dedekind-zeta-functions-December-11-2026.tex`, sha256
`7231eac3da04b6f8792231b635667fc9b011441e90845778a89990e4068f2916` (read from the session scratchpad copy of their release);
"l." is a line of that file.

## 1. The tensor

- **Entries.** Zeros and ones. The tensor of the comparison is a *centered label tensor* (paper l. 2217–2230): a finite
  label set `E`; at the origin `O` one leg carrying the label `e` itself; at each other plane site one leg carrying what is
  known there. In Lean it is a `View Plane E` (`Price/View/Defs.lean:12`: for each site, the equivalence relation "same local
  data"), turned into a tensor by `View.layout`/`View.expand` and priced by `Price.center` (`Price/View/Cost.lean:24`,
  "coefficients all one"). The tensor is `Σ_{e∈E} e_e ⊗ ⊗_{sites} e_{[e]_site}`.
- **T⁺** (`View.withFinal`, `Comparison/Gain.lean`; paper l. 2697–2711): `T` plus, for each *low signal*
  `x_i : E → 𝓞_K` (`Low`, `Comparison/LowSignal.lean:39`), a leg at `Low.dest = v_i · D` holding `x_i mod α`
  (`Low.res`), plus one leg at `finalSite = D/100` holding the exact output values `(y_1(e), …, y_n(e))`. "The latter have
  distinct basis vectors for distinct values in `𝓞_K`, even when two values are congruent modulo `α`" (l. 2703–2710).
- **Sites and parameters.** Sites are points of the plane; `D = (1, 0)`. `Scale` (`Primes/Scale.lean:63`): `b ≥ 2`,
  `m = b^J = q^u` with `J ≥ 100000`, prime scale `X = m² b^100` (`Primes.Xval`); bands `L` (log-length at least
  `log q − m⁻³`, `RegularL`) and `H` (dilations, `RegularH`). The paper's version: `m = q^u ≍ X^{1/2−δ}`,
  `A = ⌊√log m⌋` extra base-`q` digits, outputs `y < q^{m+A}` (l. 708–727). Digit prime `q ≥ 10⁶`
  (`critical_line_of_comparison`, `Comparison/CriticalLine.lean`).
- **Prices.** `H : ColdPrice K` and `J : ColdPrice (ZMod q)` (`Price/Defs.lean:74`), the geometric tensor functional in
  characteristic 0 and over `𝔽_q`; at a finite place `v`, tensor functionals `P_v` (`ColdPrice.Sample`,
  `Price/ProductFormula.lean:66`). The rules (`FlexPrice`, `Price/Defs.lean:37`; paper l. 2244–2300): additive under `⊗`
  (`val_tmul`); `val_smul`: `P(cT) = P(T) + λ log|c|_v` (`H` cold: `H(cT) = H(T)`); not increased by local maps with
  integral entries (`mono_kernel`); a direct sum on sites `S` combines by `soft_{W(S)}` (`Price.direct`), `W = Flat.width`
  (`../Transcendence/Tensor/Flat/Defs.lean:31`), which is half the perimeter of the convex hull (l. 2248–2262); `H` is
  homogeneous under dilation (`ColdPrice.hom`).
- **How each place prices it.** The product formula, `ColdPrice.ProductFormulaAt` (`Price/ProductFormula.lean:74`), paper
  Theorem r:input (l. 2362–2385): `0 ≤ Σ_{v finite} n_v (H(T) − B_v(T)) ≤ λ Σ_{w|∞} n_w log F_w(T)`, `B_v` the supremum of
  the admissible `P_v`, `F_w` the Euclidean norm of the coefficient array (`archEu`, l. 50; `Price.arch`, l. 55). At a band
  prime `p` (the tag test uses `p ≥ X/m^{5ξ}`, Definition r:admissible, l. 2903), a *tag* (rules l. 5022–5050: `p ∣ x` gives
  every tag; `x^p ≡ z mod p` gives tag 1; tags of factors add) lowers the score by `d_p log p` per power, `d_p = (p−1)/p²`
  (Theorem r:tagpressure, l. 5085–5100), because Dwork's `exp(π(SX − S^pX^p))`, `π^{p−1} = −p`, has every `[S^k]`
  coefficient of valuation `≥ k d_p` ((r:dworkgain), l. 5209; Lean `LocalData.dwork_integral`, `Pressure/Tag/Dwork.lean:147`;
  the prime weight `Primes.dLog`, `Primes/Dirichlet.lean:47`). At `q`, `J` comes from `H` by reduction (`exists_reduction`,
  `Price/Residue.lean`).
- **How the real size enters.** Through heights and positions, not through a determinant: every output value has
  `WidthLE (y j e) (m·c + C√log m)` (`Admissible.height`, `Comparison/Gain.lean`; `WidthLE` = `‖σ y‖ ≤ e^h` at every
  embedding, `Primes/Digit/Defs.lean:28`), i.e. `log|y| ≤ m log q + O(√log m)` over `ℚ`; and the archimedean term of the
  product formula, `λ log‖T‖₂`, once per sector tensor (paper l. 1175–1183: `log|z^k| ≤ k(m log q + o(log m))`).
- **What the inequality compares.** The excess per output `gain H J V lows y = (J.center T⁺ − H.center T − charge lows)/n`
  (`Comparison/Gain.lean`; paper (r:normalized), l. 2715–2721). Upper side `ArithmeticBound`
  (`Activation/Statement.lean:27`; proved, `arithmeticBound`, `Activation/Theorem.lean:109`; paper Theorem r:bound, l. 2977):
  under the prime excess `m S ≥ m log q + m^ξ`, `gain ≤ B` for every `Admissible` family. Lower side `GainLowerBound`
  (proved, `gainLowerBound`, `Comparison/UnboundedGain.lean:32`; paper Theorem r:construction, l. 2988): for every pair of
  cold prices, some admissible family has `gain ≥ (Δ log q/100) A − o(A)`, `Δ = ½∫₂³(1+t²)^{−3/2}dt`.
- **Written down or existence.** The label tensors `T`, `T⁺` are written down by the construction (`gainLowerBound`), but
  at `m = b^J ≥ 2^100000` in the Lean (`m ≍ X^{1/2−δ}` in the paper) with at least `q^{m+A}` labels: not computable.
  `H`, `J` and every `P_v` exist by Theorem A.1 of the adelic-comparison paper and compactness (`ColdPrice.exists_pf`,
  `Price/Global.lean`); they are not unique and have no formula. The sector tensors to which the product formula is applied in
  the upper bound are chosen near the supremum of a pressure over tensor powers (l. 1114–1122, 1175): existence only. There is no
  Siegel-lemma auxiliary here and nothing for a lattice search to find: the comparison is between a supremum over powers
  and a written-down label tensor.

## 2. What computes at small size, exactly

Values every price allowed by the rules must take (so they hold for their `H`, `J`, `P_p` whatever those are):
- **Two legs one unit apart (matrices).** `H(U) = log rank U` (paper l. 2184–2187); `J(U) = log rank` over `𝔽_q`;
  `P_p(U) = log Σ_k |s_k(U)|_p` with `s_k` the Smith invariants of `U` over `ℤ_p` (`mono_kernel` both ways with
  `GL(ℤ_p)`, then `Price.direct` at width 1 and `val_smul`; the paper's `log(1 + p⁻¹)` for `[[1,1],[1,1+p]]`, l. 963–980).
  So each prime's price, the real-place size and the product-formula total of any integer matrix compute exactly.
- **Shared labels.** `D_S(r)` has value `W(S) log r` for every price (direct sum of `r` units, l. 2299–2300): copies of
  independent labels compute exactly (half-perimeter law, l. 898–903).
- **Dwork's coefficients.** Exact rationals times `π^k`.
- **The ledger of Theorem r:bound's two sides** at real primes, `m S(X, s; E)` against `m log q + A log q`: exact sums. That
  every band prime carries `m` tags for every admissible output is their theorem, not computed here.
