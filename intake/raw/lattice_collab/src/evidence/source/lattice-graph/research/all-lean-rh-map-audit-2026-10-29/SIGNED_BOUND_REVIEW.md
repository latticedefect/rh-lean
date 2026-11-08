# Signed and subdimension proof audit

Read-only source review by `/root/desert_signed_discovery`, 29 October 2026 (America/Los_Angeles). No old source was edited, no Lean build rerun, and no mathematical experiment or new proof started. The final user clarification prioritizes files created today; the complete-workspace search remains evidence, not a claim that every old proof was re-reviewed semantically.

## Coverage and evidence

Root's inventory and this worker's independent read/hash pass agree: **7,184 Lean paths, 3,090 distinct SHA256 contents**. Hidden/ignored snapshots and `branch/` were included. The root inventory reports no enumeration errors or symlink directories omitted. This worker searched every distinct source for signed bounds, actual weights, sine mass, family flattening, desert, gate, taper/Cesàro and related declarations. The initial broad text pass found170 groups; broader weight/trigonometric and gate/budget passes found274 and381, including comments and unrelated uses of Λ. Root's stripped-code queries found258 signed groups and129 weight groups. These are search counts, not proof counts.

- `data/rh-map-audit-2026-10-29/signed-bound-dispositions.jsonl` records one disposition for every one of the3,090 content groups. It deliberately distinguishes exact scoped review, today's assigned review, transferred review, and no-hit screening.
- `data/rh-map-audit-2026-10-29/signed-today-paths.jsonl` records **all38 paths assigned to this worker,37 distinct contents**:16 canonical Generations modules,21 scratch paths, and the earlier `I1HalfPower` namespace file. Each has an explicit disposition, relevant declaration/header comparisons and evidence limits.
- Root owns the other68 of today's105 content groups: V109–V119 components, wrappers and audits. Those are not silently counted as independently reviewed here. The created-today set has110 paths; creation means filesystem birth time on29 October in Los Angeles, not merely a date in its folder name.

All16 canonical components match the existing merged `Generations.lean` **byte-for-byte from their first declaration to the final namespace end** (after removing that closing namespace wrapper). This preserves their actual proof context: components importing only Mathlib can also use declarations assembled earlier in the merged file. The saved `scratch/full_build.log` has739 audit lines, no `error:` or `warning:`; it records only permitted standard axioms. For these16 components,258 named theorem/lemma records have matching audit entries; 15 additional helper declarations lack individual audit entries, but occur inside the matching merged source. The audited endpoints include their actual transitive dependencies. These helpers are not separately upgraded by a standalone audit. A source/header match or clean empty scratch log is not an independent successful build certificate. No scratch result is promoted on that basis.

## Today's actual signed/family ingredients

All paths in this table are under `research/lean-generations-2026-10-26/Generations/`. These are established ingredients at the exact indicated scope, not merely numerical discovery.

| File and declarations | Exact content and bound boundary |
|---|---|
| `Gate.lean:27–52`, `magnet_eq_W_sub_two_sineMass`, `magnet_le_iff_sineMass_ge` | Actual **untapered prime-only** weights log(p)/sqrt(p), every N,t. M=W−2S; M≤B iff S≥(W−B)/2. The genuine all-height theorem `qal_trivial_range:154` assumes log(4)(2sqrt(N)+1)≤B. It does not prove the desired growing-cutoff range for arbitrary polylog exponent. |
| `HalfPower.lean:29–66` | Half-height clock squares to the original clock and is multiplicative; at an anchored clock it is±1; its imaginary square is sin²(tu/2), and its derivative norm is |t|/2. |
| `HalfPair.lean:86–96`, `weyl_disc`, `sineMass_eq_weyl` | Sine mass is exactly the weighted squared gap between positive and negative half-clocks, divided by4. `dual_eq_conj_iff:126` and `rh_iff_mirror_eq_conj:145` are equivalences, not proofs that the mirror condition holds at every zeta zero. |
| `HalfPowerRigidity.lean:126,143` | For any roots φp²=clock(t,log p) and nonnegative finite weights, Σw sin²≤Σw‖φ−1‖²; some ±sign choices make the latter≤2Σw sin². Thus replacing the sine floor by best root distance retains the same unestimated quantity within factor2. This comparison is itself fully proved. |
| `HalfPowerRigidity.lean:220,401,436,468` | Multiplicative square-root choices are a fixed half-clock times a completely multiplicative sign. `tfree_zero_estimate` bounds the set of clock values satisfying a polynomial slot identity, **assuming a specified coefficient polynomial is nonzero**. `integrality_capture` assumes integer coefficients with nonzero total and a unit clock; its lower bound subtracts distance-to1 times weighted coefficient size. Neither supplies those slot identities or near-alignment for the actual primes. `central_derived_sign` proves a GL₂ scalar/SL₂ decomposition is unique up to a common sign. |
| `HalfFamily.lean:123–168` | Exact full Boolean-family square, energy and imaginary-square sums equal2^k times actual M,W,S. The average is exact finite algebra, not a statistical argument. `integer_parseval:292`, `family_avg_squares:321`, `rs_sum_is_family_avg:376` retain actual integer weights and squarefree kernels. The last is a finite-cut identity, not a Riemann–Siegel remainder theorem. |
| `PartialFamily.lean:59,135,165,179,187,205` | Actual integers whose exponents outside the chosen prime set are even have fibers q_T·m² and cut sqrt(N/q_T); exact Walsh, average, square and opposite-family formulas, with sign(−1)^card(T). Quarter-power weights are connected to the half-height clock. These links must remain on the map as proved. |
| `HalfSolutions.lean:21–51` | Products over every root return1−c (and the norm version); sums over every sign of reciprocal Euler factors return2^k times the squared-factor product. These are exact identities under the stated root/non-pole premises. |
| `RootTower.lean:35,91,154,168` | For **every positive integer n**, averaging root characters filters exactly exponent vectors divisible by n; the finite family average keeps exactly nth powers k^n with k^n≤N. `level_zeta_avg` uses weights m^(−s/n) and returns the corresponding shortened sum k^(−s). This includes half/quarter/eighth levels and is stronger than a handful of finite tests. It does not estimate the signed shortened sums. |
| `HalfDimension.lean:71,151,155,169` | Finite Rankin/Euler bounds, exact half-log/cut relation, and fullW≤rankinW at1/2. `qal_rankin_range` has the explicit remaining premise rankinW≤B; it is not an independent signed cancellation theorem. |

The previously omitted HalfPair and HalfPowerRigidity comparisons should be visible beside HalfFamily/PartialFamily on the map. RootTower should also be explicit: the all-level filtering and height/cut coupling are already proved. The next missing estimate cannot be described as missing sign algebra, missing root-family averaging, or a missing family-to-height identity.

## Today's arithmetic sign and subdimension structures

| File | Exact proved scope and semantic limit |
|---|---|
| `SignRule.lean:55,86,95,102,162` | Octet associator sign is(−1)^det over F₂³; explicit multiplication table, composition norm, alternativity and character grading. These are universal on the stated algebra, not merely signs sampled at primes. |
| `Cayley24.lean:99,180,217` | Explicit four-complex-coordinate Cayley form is invariant under the displayed place permutations/conjugation; octet grading kills non-lines and the seven line values match16·octSign. Preserve this actual coordinate correspondence. The comments' general number-field/Galois narrative is broader than the explicit permutation theorem. |
| `Octavians24.lean:84–156` | Integer-coordinate multiplication and norm, lattice/basis closure, ideal-action, Gram and inverse certificates, positivity and explicit norm witnesses. The current actual-shell construction uses this table. A comment identifying E₈ by an external classification is not an additional Lean classification theorem here. |
| `Roots24.lean:23–114` | The displayed24-element table agrees with starZ and fieldZ; roots form the stated Moufang multiplication, with explicit nonassociativity and associative noncommutative even-index subloop. No three-prime arithmetic invariant or height estimate is asserted. |
| `TwentyFour.lean:37–114` | Exact mod24 prime-square property and cosine/cosh complex-height decomposition; p^τ2cosh(τlog p)=p^(2τ)+1, including p+1 and p³+1. The equality alone is not an identification with prime-class counts. |
| `Diagonal.lean:43,103,138,155` | Exact diagonal clock decomposition and quartic rotation-energy constraints under explicit triviality equations, plus a nonvacuous witness. No all-prime weighted estimate. |
| `Lock24.lean:42–211` | CM half-lock sign, explicit cyclotomic divisibility, unit fusion and place phases, and all8 parity patterns via finite representatives. The fundamental-unit-basis assertion in the header is explicitly PARI evidence; it is not formalized by `lock24_onto`. |

Root owns today's V109–V119 certificate review. This worker also inspected their signed candidates: V109's energy/associator witnesses; V110's RootJunction signed48nbcd identity and actual paired witnesses; V111's polynomial Mellin numerator; V112's flow algebra; V113's radial covariance cancellation; and V114's SourceJacobi/Nontracial/Collision certificates. Their headers and exact statements keep finite/rational identities separate from the larger paper-level shell/projection or limiting-state assertions. In particular SourceJacobi's ODE, moments and nonzero residues are not a formal proof of the actual full-shell degree32 projection.

## Every assigned scratch path

The machine-readable table records each path individually. Header comparison found these repeated canonical components, with no extra quantitative signed result:

- `cay_check`, `diag_check`, `gate_full`, `half`, `hs_check`, `lock_check`, `oct_check`, `rig_check`, `roots_check`, `rt_check`, `sign_check`, `tf_check`: every parsed declaration header matches a merged-source header after whitespace normalization.
- `gate`, `hd_check`, `hf_check`, `hp_check`, `pf_check`: all headers match except a same cosine identity with parameter renamed x versusψ. No stronger inequality appears.
- `gnames`: lookup commands only.
- `line_test`: a single Cayley basis-value example; no standalone import context. Its relevant result is already in the audited canonical Cayley lines.
- `det_test`: two proofs attempted for a4×4 determinant value−16, no height bound.
- `fv`: three Frobenius/dual headers match canonical results; the two extra prototypes are the elementary half-clock sine-gap formula and nonnegativity of one norm square. Neither is an aggregate prime sine floor. No independent build is claimed for the scratch extras.

The separate `sprint-I1-halfpower/lean/HalfPowerRigidity.lean` is the earlier namespace version. Its saved `check_HalfPowerRigidity.log` explicitly audits the two sine-mass comparisons with standard axioms. Later canonical results were inspected directly; the earlier file is not counted as an independent discovery.

## Older candidates located by the full-corpus search

These are retained as useful dependencies or conditional interfaces, not proposed replacements for today's objects.

- `Generations/Rigidity.lean:241` proves the logarithmic **scale-sum** payback law for ψ-errors. `prime_error_pieces:332` still contains signed Möbius sums; `RigidityBlocks.lean:80,152,166,291` supplies exact telescoping and conservation, not estimates of the residual pieces. Saved full_build.log audits the payback law. It does not bound the one-height G observable.
- `Generations/Shells.lean:175` proves lattice pinning of **primeMiss+compMiss**, with explicit bound(B−A)‖s‖A^(−Re(s)−1). It does not independently control primeMiss. The saved build audits this exact statement.
- `Generations/ZetaSieve.lean:194` and `Target.lean:66` prove early-generation/no-birth control under a positive full-prime budget below the lens. The unrestricted late target is not a consequence. `Compensated.lean:574` actually proves `¬RobustTarget` for an older uncompensated fixed-window proposal; do not revive that proposal as a proved bound.
- `discovery-msm-2026-10-24/lean/ETCRung5d.lean:226` / merged `EulerTimeCrystal.lean:829`: `primesum_integral_bound` is a **height-integral** bound, not pointwise. `weighted_cos_bound` likewise integrates in t. Saved referee-R6/R45/R7/F2/R9 logs audit the named integral result. `ETCRung10.lean:39` proves the Fejér per-prime positivity barrier |c₁|≤2c₀; `ETCSprintD.lean:66` proves an exact Cesàro hyperbolic kernel formula, not a zeta prime-sum bound.
- `RHClose/Gate.lean` is an import aggregator. It contains no completed originalMangoldtGate declaration.
- `RHClose/FlankCrossSign.lean:149`: RH follows from `StepClosureSign`; the latter explicitly requires all-rung flank positivity and nonnegative interior/flank cross terms. Exact identifier search over all3,090 source contents found its definition/use only in this file and one verification-name list, not a supplier theorem. This is search evidence, not a proof that no unnamed route exists.
- `RHClose/SignedCuspPairing.lean:291`: a signed prime-energy limit for fixed test window/height, assuming the supplied InvolutedHeckeTower and EichlerTraceTower structures. `abs_signedSynthesis_le_sum:64` bounds signed energy by two positive energies. Neither statement estimates current original G with its taper and moving-height quantifiers. No new branch-build certification is claimed by this worker.
- `RHClose/SignedMetricCovariantGolden.lean:159–189`: arbitrary signed affine2×2 shell families inherit algebraic self-adjointness, commutation and intertwining. The actual Brandt restriction and cofinal arithmetic family are not constructed there.
- `RHClose/PressureToothEstimate.lean:186` and `PressureBesselSupplier.lean:628,801`: conditional estimates retain the supplied positive spectral floors/support, exact Hilbert/automorphic source realization, and operator/output bounds. The finite canonical source-factorization identities are real progress but do not instantiate a bounded actual height state for current G.
- `RHClose/PolyaMovingPrime.lean:75`: a quantitative Abel/PNT estimate for a fixed compact profile whose support translates with w. Its constants are chosen after that profile; it is not uniform control of profiles oscillating with the current height t. `GroundEnergyFloor.lean:325` retains−kappa, and `logSquareFloor_neg:412` explicitly makes that particular floor negative under its archimedean premise.
- `RHClose/PointSampleTransferObstruction.lean:177,211` gives a useful exact obstruction: the prime autocorrelation term does not factor through raw point samples, and the literal Q5+arch/pole correction cannot converge to the Weil form for its witness. This rules out that exact raw transfer only.

The root and formalizer cover the remaining branch RH interfaces/transfer candidates and today's analytic modules. This report's per-group disposition file explicitly leaves that review ownership visible.

## Effect on the provisional RH map

1. Keep today's strong exact sign, root-tower and family/cut theorems as proved inputs, and add the recovered HalfPair Weyl identity and HalfPowerRigidity comparison.
2. Keep all38 assigned paths accounted for, including scratch prototypes. A filename, successful numeral certificate, no forbidden-token hit, or empty log is not evidence that a parent analytic claim is proved.
3. **No reviewed candidate in this assigned set closes the independent signed every-height bound for the original tapered all-prime-power G/H.** This conclusion is based on the exact statements above. It is not a claim that a keyword pass establishes semantic absence across arbitrary Lean encodings.
4. The exact RH implication remains a separate obligation. Root's map should retain the genuine fixed-height compensated interfaces and not convert their premises into the moving-height polylogarithmic gate by narration.

The recovered results narrow the next question: which additional quantitative inequality uses the already-proved actual half/quarter/eighth family structure to control the signed readout, with every original prime-power coefficient? No new discovery was started during this audit.
