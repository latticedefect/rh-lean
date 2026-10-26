# The connections between the pieces (LIVE_PROOF.md 7.14)

Picture: `connections.svg` (and `connections.png`, dpi 60), source `connections.dot`. Source of truth: LIVE_PROOF.md 7.14 (47 rows), its closing paragraph, the two 2026-10-25 entries at the end of section 8, `dag/plans/2026-10-25_kappa_to_rh_assessment.md` section 1, and section 0.1 for what is sealed.

Where a row lists several statuses, the type shown is the one the drawn edge carries: T if the Lean part is the relation itself, S if a sorry is part of it, N if the relation is stated negatively. Rows 28, 32, 43, 47 are drawn as two edges (a, b). The thick red edge is the one connection not established and is not a row of the table.

| row | from | to | type | what it says | where |
|---|---|---|---|---|---|
| E1 | collided pairs: an L zero next to | the front: height below which the | X | PROPOSED: a law for the front in p from the level error, the Gross weights and the Ward zeros | to explore; cached levels; LIVE_PROOF §0.4 item 1 |
| E1b | the front: height below which the | zeros of the levels | X | PROPOSED: the front law gives the heights H_k any tower needs | LIVE_PROOF §0.4 item 1 |
| E2 | the photon (all-ones vector) | the Ward identity: photon-eigenvalue subtraction | X | PROPOSED: write the Ward identity on the photon line (exact Dirichlet-series identity) | §7.5 step 3, §7.9; LIVE_PROOF §0.4 item 2 |
| E2b | the Ward identity: photon-eigenvalue subtraction | renormalised level R = F + ... | X | PROPOSED: the same subtraction as PhotonRenorm | LIVE_PROOF §0.4 item 2 |
| E2c | the Ward identity: photon-eigenvalue subtraction | 1/L(eta): coefficients, | X | PROPOSED: the counterterm side = the inverse object (bit 5) | LIVE_PROOF §0.4 item 2 |
| E3 | Gross-weighted family sum | Gross-Waldspurger: the level weights w_f | X | PROPOSED: w_f >= 0 and one root number as a theorem about central values, not a field | LIVE_PROOF §0.4 item 3 |
| E4 | the thesis's Krein space Pi_7 at 167 | pencil Pi_1 space (metric) | X | PROPOSED: which Krein metric, and where the Fricke sign sector sits (generator test part D) | §7.12.15; LIVE_PROOF §0.4 item 4 |
| E5 | Eichler-Selberg weight-k | the (p,k) joint limit of level and weight | X | PROPOSED: the joint (p,k) limit against the dual-side conductor result | §7.12.10 (ii); LIVE_PROOF §0.4 item 5 |
| E5b | the (p,k) joint limit of level and weight | conductor form of the level | X | PROPOSED: does the joint limit reproduce arch_108 where the weight aspect alone failed | LIVE_PROOF §0.4 item 5 |
| E6 | the coincidence of 6: sextic gain 1/6, motive line 7/12, | Gross-weighted family sum | X | PROPOSED: is the 6 of the mass, the sextic gain and the motive line one object | §7.5 hints; LIVE_PROOF §0.4 item 6 |
| E6b | the coincidence of 6: sextic gain 1/6, motive line 7/12, | OpenAI's probe | X | PROPOSED: the sextic gain 1/6 | LIVE_PROOF §0.4 item 6 |
| 1 | the level's dual side | Fricke / Atkin-Lehner | T | dual side equals Fricke involution acting by x -> -x | CMStripLevel.fricke, levelCoeff_fricke; DualCancel |
| 2 | Poisson dual of the | Fricke / Atkin-Lehner | C | Poisson dual of each lattice is Fricke partner; exact, 225 pairs | sage/70_poisson_dual_is_fricke.sage |
| 3 | photon tower's dual correction | L(eta0) (conductor 3) | T | photon dual correction equals L(eta0,s-1) times conductor power | PhotonLevelSignal.norm_F_sub_R_le |
| 4 | renormalised level R = F + ... | L(eta0) (conductor 3) | S | renormalised level tends to L_*; tower existence carries a sorry | PhotonRenorm; photon_renorm.sage |
| 5 | eta level's zero count | conductor form of the level | C | eta level zero count matches conductor 108, not p | forward_zeros/RESULTS.md T2 |
| 6 | the level's dual side | conductor form of the level | T | D vanishing gives conductor |D| form (proved); its remainder open | DualConductor.F_eq_conductor_form; level_explicit |
| 7 | level-p Eisenstein scattering | conductor form of the level | T | scattering channel phase correction is its own conductor divergence | ScatteringChannel.delta_residual_le |
| 8 | the level's dual side | character with eta-bar^2 != 1 | T | D vanishes on the window iff eta-bar^2 != 1 | DualCancel.B_char_eq_zero |
| 9 | the level's dual side | the photon (all-ones vector) | T | cancelled dual leaves no real-character weight; zeta comes from photon | DualCancel.main_weight_real_char_eq_zero |
| 10 | eta row S(n) = <P_eta, B(n) P_eta> | 6*a_eta(n), n < N | C | S(n) equals 6 a_eta(n) for every n below N | brandt_rows; RowFamily.window |
| 11 | eta row S(n) = <P_eta, B(n) P_eta> | 1/L(eta): coefficients, | T | Dirichlet inverse of the row on the window is 1/L(eta) | Window.inverse_window; vonMangoldtOf_window |
| 12 | eta row S(n) = <P_eta, B(n) P_eta> | 1/L(eta): coefficients, | C | Moebius-inverted eta row matches OpenAI's c=0 signal of 1/L(eta) | brandt_rows/rows_inverse.py |
| 13 | renormalised level R = F + ... | 1/L(eta): coefficients, | T | inverses 1/R_k on Re s=3 tend to 1/L(eta) | HalfConnect.SignalTower.signalShift_tendsto |
| 14 | forward level F_k | L(eta), cubic character | T | F_k tends to L(eta) locally uniformly on Re s > 1/2 | CMStrip.strip_tendsto; Hurwitz |
| 15 | zeros of the levels | L(eta), cubic character | T | each level zero is near an L(eta) zero or above front | FrontStrip, StrongFrontExp, photon_zero_pinned_eta0 |
| 16 | the photon (all-ones vector) | the pole of zeta(s)zeta(s-1) | T | photon is the Eisenstein vector; pole of zeta(s)zeta(s-1) | BrandtTower.photon_eigen; PrincipalPhoton |
| 17 | the photon (all-ones vector) | pencil Pi_1 space (metric) | T | photon is the pencil metric's one negative direction | WilsonPencil; pontryagin_index E |
| 18 | the pole of zeta(s)zeta(s-1) | window form Q = arch - comb | C | pole is the Weil form's one negative square; kappa 1 for zeta | pontryagin_index A-C |
| 19 | kappa(arch - comb) = 1 | RH | P | kappa = 1 on every window iff RH (Weil criterion) | LIVE_PROOF §7.12.6 |
| 20 | window form Q = arch - comb | comb truncated short of | C | kappa above RH value iff comb truncated short of reach | pontryagin_index D |
| 21 | pencil polynomial 1 - t x + n x^2 | Eichler-Selberg weight-k | C | pencil polynomial generates Eichler-Selberg weights; positive range is Ramanujan | weight_aspect (1) |
| 22 | Gross-weighted family sum | the level's explicit formula | N | Gross-weighted family sum is not the level's explicit formula | weight_aspect (2); §7.12.10 |
| 23 | pencil Pi_1 space (metric) | window form Q = arch - comb | N | no Gram correspondence between pencil space and window form | pontryagin_index F; gram_dual |
| 24 | pencil polynomial 1 - t x + n x^2 | roots on |p^(1/2-s)| = 1 | T | Euler factor roots lie on |p^(1/2-s)|=1; Lee-Yang, GraphRH | PhotonRenorm.heckePoly_ne_zero; LeeYangPrimes; GraphRH |
| 25 | level determinant | pencil polynomial 1 - t x + n x^2 | T | level determinant is a product of pencils (Bowen-Lanford) | BowenLanford; Corner.collective_plucker |
| 26 | zeros of the levels | collided pairs: an L zero next to | C | off-line zeros of finite levels are collided pairs above front | PHOTON_RESULTS.md; §7.12.5 |
| 27 | pencil polynomial 1 - t x + n x^2 | L(eta0) (conductor 3) | T | Ward factor E is Hecke polynomials at 2, 3; L_* = L(eta0)E | PhotonRenorm.E_eq_photon_div_ward; WardGrassmann |
| 28a | Weil archimedean weight | Riemann-Siegel phase velocity | T | Weil archimedean weight equals Riemann-Siegel phase velocity | ArchimedeanJoin |
| 28b | Weil archimedean weight | throat measure |Gamma(1/4+it/2)|^2 | T | Weil archimedean weight and throat measure, Fourier side positive | Throat |
| 29 | Weil archimedean weight | Mellin transform of the | T | level's X^s Gamma(s) is Mellin of dilated heat state | Archimedean.level_F_eq_mellin |
| 30 | photon tower's dual correction | L(eta0) (conductor 3) | T | photon target's Lambda_b is OpenAI's completed L, conductor 3 | PhotonTargetEta0.completed_eq |
| 31 | W_0 + W_eta + W_eta-bar | window form Q = arch - comb | P | W_0 + W_eta + W_eta-bar is Weil form of zeta_H | LIVE_PROOF §7.5 |
| 32a | eta row S(n) = <P_eta, B(n) P_eta> | the pole of zeta(s)zeta(s-1) | N | near-band deficit not paid by the pole | joint_weil |
| 32b | eta row S(n) = <P_eta, B(n) P_eta> | golden / pentagonal / quasicrystal | N | nor by golden pair, icosian line or census | pentagonal_rows |
| 33 | Jensen polynomials J^(d,n) | L(eta), cubic character | C | Jensen polynomials hyperbolic for Xi, Lambda_eta, both rows | total_positivity D, A-C |
| 34 | Hermite-Biehler domination of | RH | N | Hermite-Biehler domination iff zero statement; vacuous as stated | HermiteBiehler.lean correction |
| 35 | OpenAI's probe | theta* ~ 0.8749571 | C | probe with every length free tops out at theta* ~ 0.875 | full_lp.sage; GeneralRowNorm |
| 36 | golden / pentagonal / quasicrystal | OpenAI's probe | N | Q(zeta_5) gives theta gain 1/10, no amplification | FieldWall; FifthFrequency |
| 37 | golden / pentagonal / quasicrystal | Fricke / Atkin-Lehner | T | golden Hecke block: eigenvalues -phi, 1/phi, Fricke-odd at 107, 167, 191 | GoldenPhase; weight_aspect (3) |
| 38 | theta* ~ 0.8749571 | de Bruijn-Newman | T | 7/8 gives |Re rho - 1/2| <= 3/8, hence Lambda <= 9/128 | DeBruijnLadder |
| 39 | roots on |p^(1/2-s)| = 1 | de Bruijn-Newman | P | Lee-Yang, heat semigroup, symmetry: three sources of real-rootedness | thesis RHClose/SpectralDoor |
| 40 | golden / pentagonal / quasicrystal | 6*a_eta(n), n < N | N | quasicrystals have no stated link to Deuring window or Fricke dual | 2026-10-24_quasicrystal_strand.md |
| 41 | Mellin-Parseval | window form Q = arch - comb | N | Mellin-Parseval self-convolution is blind to off-line zeros | LIVE_PROOF §8, 2026-10-23 |
| 42 | argument principle on a | the level's explicit formula | T | argument principle: contour integral equals weighted zero sum (Mathlib only) | ArgumentPrinciple.lean |
| 43a | the level's explicit formula | conductor form of the level | T | zero sum: left edge is the conductor q/N0 = |D| | LevelExplicit.lean, LeftEdge.lean |
| 43b | the level's explicit formula | 1/L(eta): coefficients, | T | zero sum: right edge is von Mangoldt series, Lambda_eta on window | LevelExplicit.lean |
| 44 | window form Q = arch - comb | the level's explicit formula | T | finite-height window form equals its zero sum; nonnegative on the line | LevelExplicit.lean |
| 45 | KappaOne (ghosted form, <= 1 | per-level certificate: | T | kappa <= 1 of ghosted window form gives zeros on the line | PhotonLevelExplicit.lean; VisibleZeros.lean |
| 46 | the level's dual remainder | the level's explicit formula | T | ||R(w)|| < 1 makes Lambda_S nonzero on Re s <= Aleft | LeftEdge.lean |
| 47a | KappaOne (ghosted form, <= 1 | RH | T | tower with KappaOne at every level gives RH | KappaRH.lean |
| 47b | symmetric photon tower: | RH | T | PreTower data is the other input to riemannHypothesis_of_kappaOne | KappaRH.lean |
| 6 (open) | the level's dual remainder 1 + R(2-s) | remainder positive on every window, uniform in p (archimedean transfer W1) | OPEN | the connection not established; refuted in dual-remainder form at p = 5003 | LIVE_PROOF.md 7.14 closing paragraph; section 8, 2026-10-25 dual_remainder; compute/receipts/2026-10-25_dual_remainder |

## Count of edges by type

| type | edges | rows (by the type drawn) |
|---|---|---|
| T proved in Lean | 29 | 26 |
| C Sage measurement, receipt | 10 | 10 |
| P derivation / prose | 3 | 3 |
| N tested negative | 8 | 7 |
| S Lean with a sorry | 1 | 1 |
| OPEN (thick red, not a table row) | 1 | 0 |
| total | 63 | 58 |

The 47 table rows draw as 62 edges (rows 28, 32, 43, 47 are each two edges) plus the one open edge.

## Nodes marked as restatements (RH-equivalent in disguise)

- kappa = 1 on every window (row 19: Weil criterion in Pontryagin form).
- KappaOne at every level (row 47; assessment section 1: KappaOne holds iff the visible zeros are on the line and simple, so row 47's input restates the conclusion).
- Hermite-Biehler domination below Re s = 1 (row 34: iff the zero statement; vacuous as stated).
- The symmetric photon tower's existence fields (the PreTower / symmetricLevelTower_exists input to rows 4 and 47).
- Noted on the open edge: the strip-restricted form of the dual remainder is the pinning of the level's strip zeros to L(eta)'s zeros, a restatement.

## Nodes with a green border (sealed in this repository, LIVE_PROOF.md 0.1; 156 of 158 statements sealed)

- Solid green: forward level F_k (strip_tendsto); zeros of the levels (Hurwitz local form, brandt_rows_zeroFree_iff); pencil Pi_1 space (Brandt positivity: at most one negative eigenvalue for pencil, orbit and kernel Gram matrices); argument principle on a rectangle; conductor form (F_eq_conductor_form, the dual conductor).
- Dashed green (pieces sealed, whole not): the level's explicit formula (argument principle, left edge, Lambda facts sealed; the zero-sum identity belongs to waves 2 and 3, bundles LevelArith, ZerosIn, Aleft, LevelInv, not sealed as of 0.1); 1/L(eta) (the von Mangoldt pair); the dual remainder (Lambda_S nonzero left of Aleft); RH (the reduction to zeta != 0 on Re s > 1/2 is sealed, that leaf is the only sorry).

## Receipts of 2026-10-25 carried on the picture

- dh_control (TEST, positive): the window form's kappa reports off-line zeros exactly when the span's frequency reach resolves them (Epstein c = 1/2: kappa 2); Davenport-Heilbronn's pairs at 85.7 and 114.2 are beyond the standard spans, so kappa = 0 there is no information. Bears on rows 18-20.
- dual_remainder (NEG): at p = 5003 the level's own window form is indefinite (kappa 2-3, lambda_min -1.5e13), because of far-left zeros of Lambda_S; the dual-remainder form of the open edge is refuted as a statement uniform in p.

## The graph's one missing edge

The edge from the level's dual remainder to a remainder that is positive on every window, uniformly in p (row 6's "=>", the archimedean transfer W1), is the only connection the table calls not established, and it is the one that would turn the measured, per-level, finite statements into a statement about L(eta) and zeta. Its dual-remainder form was refuted at p = 5003 on 2026-10-25, because the far-left zeros of the finite level make the full window form indefinite, so what survives is the strip-restricted form. That form says the level's strip zeros sit on L(eta)'s zeros, which is the pinning of rows 14, 15 and 45 to 47, a restatement of KappaOne, so the missing edge is not an unproved lemma beside proved ones but an edge whose only surviving form is the conclusion.
