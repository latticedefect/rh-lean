# Mined: Kerr orbits -> (Hartnoll) modular billiard -> Chern-Ricci flow on elliptic curves -> "modular percolation" -> zeros
2026-11-02. Read-only mining of /Users/tomblackburn/Developer/new-physics/thesis_final (called TF below) plus rh-lean. Nothing was
built or run. Per Tom's scope note ("the lean in the thesis chapters is mostly useless, it's more the prose - we mapped the orbits
with Hartnoll") only prose and Sage headers were read; thesis Lean files were skipped.

Tom (2026-11-02): "yes but from the kerr orbits the chern ricci flow on elliptical curves and modular percolation".

## 0. Headline findings (read these first)

1. **"Modular percolation" does not occur anywhere in the corpus.** `grep -i percolat` over TF (minus Refs), the old archive, rh-lean
   intake, LIVE_PROOF, docs and the session transcripts returns only: (a) the thesis's own use of "percolation" for the
   *induction shape* of the width ladder (TF/16_riemann_hypothesis/proof.md:27145, 27190, 27204; `WidthInduction.lean`), and
   (b) OpenAI's critical-percolation/UnimodularPercolation material in the inventory (not Tom's). It is a new coinage (see section 3 for
   the candidate readings; none is Tom's own text).
2. **"Kerr orbits" in Tom's thesis usage are the 15 supersingular elliptic curves at p = 167** (one "orbit" per vertex of the 2-isogeny
   graph B_2(167)), and "the flipping of the black-hole orbits" is the prime closed walks of that graph (Ihara/Hartnoll-Yang primes).
   So the first two links of the chain are the *same object seen twice*: the Kerr orbits ARE the elliptic curves the Chern-Ricci flow
   runs on. The chain is not three objects.
3. **Chern-Ricci / TWY is the thesis's weakest-rated link and the thesis itself downgrades it** to an analogy (section 2). The part that
   survives is the discrete Ollivier-Ricci surgery, which sheds exactly the CM cells j = 0, 1728 (Hartnoll-Yang's two billiard corners).
4. Several adjacent steps are already tested in rh-lean LIVE_PROOF section 8 (kerr_235 NEG, ricci_levels NEG, ricci_sign MIXED,
   ricci_flip POS, golden_cx NEG) and in the thesis (BKL hypotheses H4-H7 clean negatives). Section 4.

## 1. The chain in Tom's own words (every hit, no filtering)

### Step A. Kerr orbits are the elliptic curves / the isogeny-graph orbits
- TF/experiments/sage/ch13_engagements/143_eichler_selberg_kerr_orbits.sage:2,5 - "THE TRACE FORMULA IS THE KERR ORBITS" /
  Tom: "we know what that is - it's the Kerr ellipses".
- same:7-14 - identity = "the orbit VOLUME"; elliptic = "CM class numbers = the CIRCULAR orbits (j=0, j=1728)"; hyperbolic = "the
  BOUND orbits (geodesics)"; parabolic = "the ESCAPE orbits (zeta's territory)".
- same:17 - "The 15 supersingular curves = the 15 Kerr orbits." Lines 163/165 label j=1728 "photon-ring orbit" and generic |Aut|=2
  "ergosphere orbit" (j=0, |Aut|=6, "ISCO orbit").
- same:214 - "ALL FOUR TERMS ARE THE KERR ORBITS." Closing question: does the escape (parabolic/photon) contribution stay balanced "across
  all primes - does the PHOTON PROPAGATOR across all cells maintain zeta's zeros on Re(s) = 1/2?"
- TF/THE_PICTURE_2026-09-06.md:24-29 - the Ihara zeta of the 2-isogeny graph is an Euler product over prime closed walks;
  Tom 2026-09-06: "energy and temperature is the flipping of the black-hole orbits." (repeated :219)
- TF/THE_PICTURE:41-42 - "The cell is extremal Kerr: Hawking temperature zero ... There is no bath anywhere in the framework."
- TF/DIPOLE_INVOLUTION_WEDGE_2026-09-11.md:256 - Tom: "RH is the resonance - picture one Kerr lattice point in FCC involuting; it
  perturbs the others, packs them close together, they embed. Those embedded points are the frustration points, and that's where the
  prime signatures come from." (:267 primes = primitive closed directed flip-orbits of B_2(167); :273-275 a test registered but not
  run in that file); :660 Tom: "if the Fano plane is the central Kerr involution and then hexagonal, can we prove".
- ISCO as number theory (not as a BK cutoff): TF/experiments/sage/ch13_engagements/RH_PICTURE_LOCKED_2026-05-31.md:46 "ISCO
  9^{3/2}=27=|det B_2(167)|"; TF/07_mass_spectrum/chapter.md:4543-4546 retrograde ISCO r = 9M = n_c^2 M, golden depth log_phi 9 = 4.566
  vs down quark 23/5 = 4.600 (0.8%); :4554 photon sphere r = 4M = sigma_1 M. :3887-3948 higher-d ISCO labels (2S+1)^2 = H(167)^2, H(263)^2
  ("calling 225M a physical ISCO radius is not yet derived", :3910). **Nothing in the corpus uses the ISCO as a Berry-Keating
  cutoff**; that is new this session.
- Kerr packing wave: intake/raw/thesis_rh/GOLDEN_KERR_PACKING_INTERFERENCE_2026-09-12.md:1-25 - walking the shell prime Q up to P is "the
  sequence of actions on the packed Kerr-cell modes ... the coherent sum is the interference pattern"; terminal shell Q = P is the
  geometric involution.

### Step B. Hartnoll (BKL billiard = modular domain) is the bridge from the orbits to the modular curve
- TF/DERIVATION_FROM_HARTNOLL_PRIMON_2026-09-07.md:70-71 (HY eq. (4)): near a spacelike singularity BKL is "a particle on the hyperbolic
  upper half-plane confined to half the fundamental domain of SL(2,Z)"; :76 states are odd Maass cusp forms; :95-100 odd completed
  L-function xi_k(s) = -xi_k(1-s), "zeros are an absorption spectrum in Connes' sense, on the spectrum of the dilatation operator
  (Berry-Keating)". **Hartnoll-Yang themselves already contain Berry-Keating:** the dilatation operator whose spectrum carries the zeros.
- TF/04_substrate/chapter.md:1130-1145 - "Hartnoll-Yang's BKL billiard is a domain, not a metaphor"; Turok's two special cosmologies =
  the two corners tau = i (j=1728), tau = rho (j=0) of Gamma(1)\H. :1160-1166: the framework is "the degree-168 cover, where those points
  unfold into cells" (X_0(167)); the three programmes sit on X(1), X(1), X_0(167). :1168 "No dynamics passes between the three."
- same:1244-1250 - p = 167 = 11 mod 12 gives nu_2 = nu_3 = 0, so "at this level the billiard's two conical singularities stop
  contributing to the spectrum" (receipt 11_qm_brandt_arithmetic/sage/82_deuring_equals_elliptic_count.sage).
- same:1372-1378 (the seam table): identity = area of the domain / index 168 = p+1; elliptic = the two corners / tr B_n = sum_s H_167(4n - s^2)
  (exact for the 12 non-square n <= 15, receipt 83 s6; at n=2: H(8)+2H(7)+2H(4) = 4); hyperbolic = periodic BKL orbits (closed
  geodesics) / closed non-backtracking walks, N_{B_6} = 144 (:1415 "supports a comparison with 2-adic geodesics, not a proof that 144
  is a periodic-orbit count of Hartnoll's distinct archimedean billiard"); parabolic = cusp, Eisenstein, zeta - **removed** by
  Hartnoll's Dirichlet wall, **kept** here as the photon (:1356 "What Hartnoll's wall removes is the photon, and that is where zeta lives").
- same:1458-1470 (vii) HY section 7.3: "Einstein's equation emerges as a renormalisation group flow away from the CQM" = this thesis's
  Ollivier-Ricci flow (Friedan: one-loop RG), arithmetic in the UV, geometry in the IR. **This is the Hartnoll -> Ricci-flow hinge.**
  Caveat kept at :1454-1457 and in THE_PICTURE:474, DIPOLE_INVOLUTION:116: "the arithmetic Ricci flow is not HY's RG".
- same:1788-1800 (xv): HY's Dirichlet condition on odd Maass forms and Tzanavaris-Boyle-Turok's K mu_t -> 0 coincide on the cells the
  flow sheds (receipt 96): sheet-swap-odd sector vanishes exactly on {0, 11, 12, 14}; the extrinsic-curvature density on the four
  dead edges (0,1),(2,11),(7,8),(9,12) runs to exactly 0 by step 1200.
- TF/12_cosmology_gravity/chapter.md:2622-2630 - isotropic universes sit at HY's corner rho (j=0); the Ricci flow "sheds exactly them";
  on all 76 prime levels below 400 it sheds only sheet-swap-invariant sets of CM cells.
- TF/12_cosmology_gravity/chapter.md:787-789 - "Hartnoll-Yang's odd Maass sector and this module's root-number-odd golden pair provide a
  parity comparison ... not a derivation of BKL dynamical chaos."
- BKL epochs/eras (Gauss map) DERIVATION_FROM_HARTNOLL_PRIMON:385-470: HY contain "no Kasner epochs, no eras, no continued
  fractions, no Gauss map, no Farey map and no golden ratio"; era map is the Gauss map; golden Kasner parameter u = phi = [1;1,1,...] has
  one epoch per era, Lyapunov exponent log|G'(1/phi)| = 2 log phi = the height rung (H1-H3 TRUE); H4 (cascade 1,2,4,8), H5 (integer
  depths), H6 (era statistics of the four rings), H7 (BKL needs unbounded oscillation, but max|lambda_cusp| < 2 sqrt 2 by Deligne)
  are **clean negatives**.

### Step C. Chern-Ricci flow on elliptic curves
- TF/experiments/sage/ch04_substrate/241_twy_exponential_decay.sage:5-18 and :263-274 (dictionary): TWY "elliptic fibre" = the three
  shed vertices {0,11,12}; "base Riemann surface" = the 12-vertex core (cuboctahedron); Chern-Ricci flow = Ollivier-Ricci flow
  dw/dt = -kappa w; fibre collapse = core-shed weights -> 0; rate eps = 0.644 vs spectral gap lambda_1 = 0.1202.
- TF/experiments/sage/ch14_number_theory/245_twy_elliptic_surface_bridge.sage:2-17, :155-160, :218-225 - S = X_0(167), genus 14 >= 2; the
  universal elliptic curve E -> X_0(167) as the elliptic surface; "the 15 supersingular curves mod 167 are special fibers of this
  surface"; "The discrete Ollivier-Ricci surgery (15 -> 12 + 3) is the combinatorial shadow of TWY's Chern-Ricci fiber collapse."
- TF/14_number_theory/draft_photon_conservation_argument.md:51-60 (section 2.2 "TWY gives exponential convergence to KE metric
  [theorem]"), TF/15_self_energy_synthesis/chapter.md:1294-1325 (section 15.10.7 table, with the explicit disclaimer "it does not
  identify the underlying spaces or verify the theorem's hypotheses"), TF/notes/Turok Correspondance/4_writeup_for_turok.md:2245,
  3_synthesis_connections.md:788 ("continuum analogue of the surgery, R^2 = 0.9997").
- TF/16_riemann_hypothesis/Classical RH from Wick Rotation and Ricci Flow on Supersingular Isogeny Graphs.md:566-575 - "suggestive
  geometric analogy ... though X_0(167) is a modular curve (complex dimension 1), not an elliptic surface in the strict TWY sense".
- Downgrades by the thesis itself: TF/14_number_theory/chapter.md:999 ("Genus 14 alone does not verify its hypotheses for a universal
  modular elliptic family, which has cusp and singular-fibre issues ... A numerical kernel match at one scale is not the required
  operator identity"); TF/04_substrate/chapter.md:10267-10272 and 10878-10882 ("no transfer theorem makes it a convergence theorem for
  these graph weights"); TF/16_riemann_hypothesis/POLYA_GAP_AFTER_INVOLUTION_2026-09-20.md:54 ("a fixed spectral filter, not a theorem
  about the nonlinear Ollivier or Chern-Ricci evolution"); L_AUTOMORPHIC_BRIDGE_2026-09-20.md:330 (the fixed-generator filter "is
  also distinct from ... the Chern-Ricci collapse of elliptic fibers on a complex surface").
- Thesis files that mention it in passing (not independent evidence): OPENAI_NAVIER_STOKES_THESIS_RELATION_2026-09-08.md:1497,
  15_self_energy_synthesis/paper/Yang-Mills Mass Gap ... .md:668-669, 15_self_energy_synthesis/lean/YMClosure/RicciFlowSurgery.lean:262,
  16_riemann_hypothesis/sage/{17,11,366,367}, notes/Turok Correspondance/{5_note_for_turok_pared.md:1788, 8_letter_to_send.md:3906}.

### Step D. "Modular percolation" (not found; nearest text)
- TF/16_riemann_hypothesis/proof.md:27143-27150 (Tom: "swing for it", 2026-09-02xx): "The complete assembly in the percolation-paper
  shape (family indexed by width; first member certified; step proved once)": `rh_of_base_and_step`, StepCondition at each rung
  x0 c^n. :27190 "The percolation shape is now a kernel theorem". **:27204 erratum: "The percolation shape is present; the percolation
  SLACK (a step provable from less than the next member) is not"; `StepCondition x1 x2 => StabilityAt x2` outright.** The "percolation
  paper" is the multi-scale induction pattern of the OpenAI percolation preprints (intake/raw/openai_bridge/CONTENTS.md:4884-4943; Lean
  in `openai-math/lean/OAI/Probability/UnimodularPercolation` and `ComparatorChallenges/{CayleyPercolation,CriticalPercolation}.lean`, each
  with 1 sorry per intake/raw/plans_2026-11-01/inventory/INVENTORY_SOURCES.md:32444, 32473).
- Edge deletion in the Ricci flow is the only literal percolation-like process in the thesis: "Deleting sufficiently small edges is a
  specified surgery operation" (TF/04_substrate/chapter.md:10870); 167: dead edges (0,1),(2,11),(7,8),(9,12), components
  12 + 1 + 1 + 1 (LIVE_PROOF.md:3698, ricci_levels). Edge weights are deterministic, not Bernoulli.
- TF/16_riemann_hypothesis/proof.md:27135 Tom 2026-09-02: "the p and q are related", "167 is the first-motion level".

### Step E. zeros
- Zeros enter through (i) Hartnoll's absorption spectrum on the dilatation operator (DERIVATION:99-100), (ii) the photon/parabolic term
  (143:230-237 closing question; 04_substrate/chapter.md:1356), (iii) the golden-pair positivity and Weil form in the thesis's RH
  chapters (outside this note).

## 2. Status of each step (theorem / computation / conjecture / analogy)

| Step | Status | Evidence |
|---|---|---|
| Eichler-Selberg has identity/elliptic/hyperbolic/parabolic terms | theorem (Eichler, Selberg) | classical |
| tr B_n(167) = sum_s H_167(4n - s^2), n non-square | theorem + computation (exact, 12 values) | 04_substrate/chapter.md:1379-1392, receipt 83 s6; seam table row "elliptic" |
| Naming those terms "Kerr orbits" (circular/bound/escape) | analogy / identification | 143 (header prose; no receipt output found for 143); no physical orbit computation |
| 15 supersingular curves = 15 cells; |Aut| = 4, 6 at j = 1728, 0 | theorem (Deuring, Eichler mass) + computation | Brandt167Isogeny sealed: `ssJ_zero`, `ssJ_eleven` (sealed in Vendor/Nov01) |
| BKL = billiard on half of SL(2,Z)\H, odd Maass forms, zeros as absorption spectrum of dilatation | theorem (Hartnoll-Yang 2025, arXiv:2502.02661; De Clerck-Hartnoll-Yang 2507.08788) | DERIVATION s.A.1-A.2 |
| Gamma_0(p), p = 11 mod 12 has no elliptic points | theorem; computation | 04_substrate:1244-1250, receipt 82 |
| Two corners = Turok's cosmologies = CM cells shed by the flow | theorem (corners/automorphisms) + computation (shed on 76 levels) + identification | :1145, 12_cosmology:2622 |
| Discrete Ollivier-Ricci flow sheds {0,11,12} at 167 (12+3 split) | computation (exact rationals; reproduced in rh-lean `ricci_levels`) | LIVE_PROOF.md:3698 |
| Every shed/pendant vertex is a class-number-one CM point, fixed by Frobenius | computation over 499 primes (`flip_pendants`), integer part in intake `ricci/PendantDisc.lean`; proof needs Deuring lifting (not in Mathlib) | LIVE_PROOF.md:3702 |
| TWY: Chern-Ricci flow on an elliptic **bundle** over genus >= 2 collapses fibres exponentially, limit = pullback of KE metric (Gauduchon start; and on minimal non-Kaehler surfaces Kod. dim 1, GH-convergence to orbifold KE) | theorem (Math. Ann. 362 (2015), arXiv:1302.6545; abstract at TF/Refs/_inbox/1302.6545v2.md:1-8) | applies to bundles over a *Riemann surface of genus >= 2*, NOT to the universal elliptic curve over X_0(167) (cusps and singular fibres); thesis concedes this (section 1, Step C) |
| Discrete Ricci surgery is "the shadow" of TWY | analogy only (R^2 = 0.9997 for a frozen-curvature control; rate ratio 5.35 under chosen clocks; no operator intertwiner) | receipts 241, 245; chapter 10267-10272 |
| Hartnoll-Yang's RG (section 7.3) = the Ricci flow | identification; thesis says "not HY's RG" in the same breath | chapter:1458, THE_PICTURE:474 |
| BKL epochs/eras on the framework (cascade 1,2,4,8; real surrogates; unbounded oscillation) | **refuted** (H4-H7) | DERIVATION:422-465 |
| "Modular percolation" -> zeros | **no text exists**; conjecture to be formulated (section 3) | - |

## 3. What "modular percolation" is in Tom's usage

Verbatim: it is not defined anywhere. Candidate readings, ordered by closeness to existing text. Labels: (T) = Tom's text exists,
(M) = my reading, not Tom's.

1. (T, partial) **The width ladder.** "Percolation" in the thesis = a family indexed by the width x0 c^n, first member certified, step proved
   once (proof.md:27143-27150). "Modular" would then read "level/Hecke-modular": the induction runs over the tower of levels
   (p, q related; "167 is the first-motion level", proof.md:27135). Graph: none. Parameter: the width/support x (a = log(x)/2 in
   `parity_gap`). Threshold: the first x where the photon-free form could go negative; ricci/golden_cx/widen_budget show the margin
   collapsing like 10^{-5(x-1.5)} (proof.md:27207) and `StepCondition => Stability` (no slack). Link to zeros: Stability at all x IS RH
   (`stability_iff_rh`). This reading is already built and already priced: the percolation shape exists, the slack does not.
2. (M) **Edge percolation on the 2-isogeny graph / Farey tree driven by the Ricci flow.** Graph: B_2(p) (3-regular, a quotient of the 3-regular
   tree T_3, itself the quotient by Gamma_0-type data of the Farey/modular tree for PSL(2,Z) = Z_2 * Z_3); parameter: edge weight / the
   fugacity u = q^{-s}; the flow deletes edges with w -> 0 (dead edges (0,1),(2,11),(7,8),(9,12) at 167), so the surviving graph is a
   deterministic "percolation cluster" (12-core + isolated shed CM cells). Threshold: on T_{q+1} Bernoulli bond percolation has p_c = 1/q
   (branching number q), i.e. p = q^{-s} critical at s = 1 (the photon/pole), whereas the Ihara/Ramanujan radius u = q^{-1/2} (s = 1/2)
   governs the *second* Hashimoto eigenvalues (Deligne). So percolation threshold <-> Perron/photon eigenvalue q of the Hashimoto
   operator; the critical line <-> the Ramanujan edge of the rest of its spectrum. This is my derivation of a possible dictionary,
   NOT a statement by Tom, and it puts the percolation threshold at the pole rather than at the zeros. No computation done.
3. (M) **Cusp/Ford-circle percolation**: the parabolic term (cusps = escape orbits; 2 cusps of X_0(167)) as Farey/Ford neighbours. The thesis's
   only Farey hit is Diophantine (ch14_number_theory/078_price_tag.sage:18,119), not modular. No text.
4. (M) A phonetic variant: OpenAI's `UnimodularPercolation` (unimodular random rooted graphs) is in the inventory. It concerns the mass-transport
   principle on unimodular graphs and Bernoulli percolation (critical no-infinite-cluster, p_c < p_u on nonamenable quasi-transitive
   graphs; INVENTORY_SOURCES.md:226 topic labels zeta3 Banach3). The Cayley graph of PSL(2,Z) = Z_2*Z_3 is nonamenable quasi-transitive, so
   p_c < p_u applies to it as a *theorem*; nothing connects it to zeros. Ask Tom which he meant.

Recommendation: confirm with Tom which of 1/2/4 he means before anything is stated as a Lean theorem.

## 4. Mapping onto our Lean, and what is already negative

| Chain object | Our Lean / receipts | Status |
|---|---|---|
| Phase-space cutoff (BK, l l' = 2pi, one Planck cell) | `BerryKeating.lean` `bk_area/bk_count/bk_density` (+ `BKBoundary`, `BKHeisenberg` in progress) | the thesis has no ISCO-cutoff; the one thesis contact is Bekenstein area = Planck cells = H(167) - 1 = 14 (143, identity row). New. |
| Throat / dilation H = (xp + px)/2 | sealed `Vendor/Nov01/Throat.lean`; `bk_skew`, `mellin_dilate`, `eigen_unitary_iff` | = Hartnoll's "dilatation operator" (DERIVATION:99-100) |
| Fricke fixed point u = 1 (Neumann even / Dirichlet odd), `fricke_*`, `logChart_fricke` in `BKBoundary.lean` | BKBoundary | = the S-fixed point tau = i (j = 1728) on the imaginary axis of Hartnoll's billiard; = HY's Dirichlet wall for the odd sector; thesis calls this "the Turok structure" |
| Weil form / photon | `Def_RH_Thesis_WeilForm`, `PhotonSplit`, `ConnectWeil`; photon = ample class in `Hodge.lean`, `CastelnuovoSeveri.lean` | photon = the Eisenstein/parabolic term that HY's wall removes; in Hodge, the ample class H |
| Hodge realisation | `hodge/Hodge.lean`, `e8_hodge/E8Hodge.lean` (U + E8(-1), H = e + f, Shioda), `weil_cs/CastelnuovoSeveri.lean` | the *only* place our Lean has an "elliptic surface": U = span(e, f) with f the isotropic fibre class; the Kodaira-dimension statements and TWY are not representable |
| Ricci flow / surgery, CM shed cells | `Vendor/Nov01/RicciBrandt/{RicciFlow,RicciClip,RicciFlowMassGap,RicciPhotonProjection,IharaRicciOperator}.lean`; `Brandt167Isogeny` (`ssJ_zero`=1728, `ssJ_eleven`=0), `CMFrobFixed`, `Brandt167Isogeny.veluQuotient2_j_count_vendored` | sealed discrete side; TWY continuous side absent |
| Throat Kerr Gamma-factor | `Def_RH_Thesis_Kerr` (gammaFactor, throat, rsTheta) - *this* "Kerr" is the archimedean Gamma(1/4 + i tau/2) polar form, not the thesis's Kerr cell/orbits | different Kerr; do not conflate |

Already tested (LIVE_PROOF.md section 8, this repo):
- `kerr_235` NEG (LIVE_PROOF.md:3696): prime-by-prime Kerr reading ({2,3,5} as one cell) is negative from x = 7.39; positivity is all-or-nothing in the primes
  below the level; scope corrected same day - does not test Tom's coherent Kerr packing wave (GOLDEN_KERR_PACKING_INTERFERENCE).
- `golden_cx` NEG (:3697): pure-dilation ladder c_x -> 0 (5.5e-8 -> 8.6e-11): relevant to any "percolation by dilation steps".
- `ricci_levels` NEG/MIXED (:3698): golden pair on the post-surgery core at 107, 167, 191, 251 but not 199, 23; CM shed is the pendant effect.
- `ricci_sign` MIXED (:3699): epsilon = -1: golden pair on core 10/10; epsilon = +1: trapped on shed CM vertices at 3 levels (p = 0.069).
- `ricci_flip` POS (:3700) and `flip_pendants` POS (:3702): every cut vertex of the flow is a class-number-one CM curve fixed by Frobenius;
  46/46 vs 15.6% base rate; 758/758 pendants over 499 primes. **This is the one solid computational result on step C and it is about
  Deuring/Hecke, not about TWY.**
- Also relevant closed doors: `parity_gap`/`widen_budget` (the widening step; :3707-3715) and the Gram route closed negative (LIVE_PROOF.md:2237-2255,
  1959 "K3 weight-aspect closed negative"), and thesis-side H4-H7 (BKL).
- Not tested anywhere: a modular/Farey-tree percolation statement, TWY on any family, the ISCO as cutoff.

## 5. Up to five concrete Lean statements, ranked by value to the proof path

Ranking criterion: connects the chain to the open core (the Weil form as a squared norm; the BK boundary), is a theorem not a numerical
match, and is provable on Mathlib plus sealed nodes. Pure trio, no new axioms in each.

1. **Hodge-class collapse (the formal shadow of Chern-Ricci).** On the E8Hodge/Hodge API: `HodgeHyp B H0`, f isotropic (`B f f = 0`),
   `B H0 f > 0`, c > 0. Put `H t = exp(-t) • H0 + (1 - exp(-t)) • (c • f)` (the cohomology class of the normalised flow dw/dt = -Ric - w,
   with K = pi^*K_S in the fibre-class ray; TWY section 2). Statement: `B (H t) (H t) = exp(-2t) B H0 H0 + 2 exp(-t)(1-exp(-t)) c B H0 f > 0`
   for all t, `-> 0` as t -> infinity, and `HodgeHyp B (H t)` for every t (so the flow stays in the Hodge cone and exits through the
   null ray f). Has: the abstract Hodge API in `hodge/Hodge.lean` and the U + E8(-1) model in `E8Hodge.lean`; Mathlib only. Value: the
   only formalisable content of "Chern-Ricci" in our setting; the null limit = the photon at the light cone. Mathlib lacks Hermitian
   metrics, the Chern connection, Ricci forms, Kaehler/Bott-Chern cohomology (grep: Kaehler only as RingTheory differentials) - the metric
   flow itself cannot be stated; this is the cohomology class ODE only. Flag: not TWY.
2. **S is the Fricke reflection on the imaginary axis and the dilation is the geodesic flow.** For v : R, with z_v := `UpperHalfPlane.mk (I*exp v)`:
   `ModularGroup.S • z_v = z_{-v}`, `UpperHalfPlane.dist z_v z_w = |v - w|`, and `diag(e^{x/2}, e^{-x/2}) • z_v = z_{v+x}`;
   hence in the log chart of `BKBoundary.lean` (`logChart_fricke`) the Fricke reflection u -> 1/u IS S restricted to the axis, with fixed point
   `ModularGroup.I` (`stabilizer_I`, Mathlib). Has: `ModularGroup.S`, `fd`, `I_mem_fd`, `stabilizer_I`, `stabilizer_rho`, UpperHalfPlane.dist and the SL(2,R)
   action in `Mathlib.Analysis.Complex.UpperHalfPlane.*` (verified present). Mathlib lacks: the hyperbolic Laplacian, Maass forms, the
   non-holomorphic Eisenstein series, the Selberg trace formula, geodesic-flow unitarity (the throat's `dilate_pairing_Ioi` plays this role).
   Value: ties the sealed throat/BK boundary to Hartnoll's modular domain, i.e. makes "Hartnoll maps the orbits to the dilation" a theorem.
3. **Gamma_0(p) has no elliptic points iff p = 11 mod 12.** For a prime p: no `g` in `CongruenceSubgroup.Gamma0 p` other than +-1 fixes a point of H iff
   `p % 12 = 11` (order-4 elements: tr 0, c = 0 mod p forces -a^2 = 1 mod p so -1 is a square, `ZMod.exists_sq_eq_neg_one_iff`; order 3/6 likewise with -3).
   With the sealed corners `ssJ_zero : ssJ 0 = 1728` and `ssJ_eleven : ssJ 11 = 0` (Brandt167Isogeny, `decide +kernel`) this proves the thesis's
   "two conical singularities stop contributing" at 167 as an exact statement. Has: `ModularGroup.stabilizer_I/rho`, `Gamma0`, `ZMod`
   quadratic reciprocity. Flag: Mathlib has no theorem that the stabiliser in Gamma_0(N) of an elliptic point is trivial (the counts nu_2, nu_3
   are not defined); phrase it per element. Value: medium - closes the elliptic-term-vanishes row of the seam table.
4. **Eichler elliptic term at n = 2 for p = 167.** `Matrix.trace (brandt167 2) = 4` (sealed Brandt data) and
   `4 = h(8) + 2 h(7) + 2 h(4)` where `h(D)` counts SL2(Z)-reduced primitive forms of discriminant -D weighted by 1/|Aut|, restricted to those with
   167 inert: a finite `decide`. Has: sealed `Brandt167Isogeny`/`BrandtMatrix167`, `Vendor/Nov01/Cert*.lean`. Mathlib lacks Hurwitz class numbers,
   reduced binary quadratic forms with weights, the Eichler trace formula and Deuring lifting - define `h` by hand; only a one-prime, one-n
   checked identity, not the formula. Value: low-medium (it is the "elliptic orbit" balance that 143 prints); would make the Kerr-orbit
   dictionary a certificate rather than prose.
5. **Percolation threshold of the non-backtracking walk on a finite (q+1)-regular graph = 1/q, with the Ihara/Ramanujan edge at q^{-1/2}.**
   `Ihara zeta`/Hashimoto operator of `B_2(167)` has the Perron eigenvalue q = 2 (photon) and all other eigenvalues of modulus <= sqrt q
   (sealed Ramanujan167 / IharaZeros); the expected-size branching criterion p q = 1 gives the threshold p_c = 1/q; so p = q^{-s} is critical at
   s = 1 and the rest of the spectrum sits at s = 1/2. Statement as a spectral lemma only (no probability): `hashimoto_perron = q` and
   `hashimoto_rest_le_sqrt_q`. Has: sealed `IharaZeros.lean`, `Ramanujan167.lean`, `RamanujanBound.lean`, `StepanovSystem`. Mathlib lacks: percolation,
   Bernoulli bond measures on graphs, Galton-Watson survival, the Cayley graph of PSL(2,Z) as a free product tree (it has `FreeProduct`, not its
   Cayley graph), Farey/Ford circles (grep: no hits), Gauss-map ergodic theory (continued fractions only as GenContFract). The OpenAI
   `UnimodularPercolation` modules are outside Mathlib (1 sorry in the comparator files). Value: lowest, and only after Tom confirms which "modular
   percolation" he means (section 3, reading 2 is mine).

What should NOT be formalised: the claim "TWY applies on X_0(167)" (the thesis itself withdraws it), any BKL-epoch statement for the framework
(H4-H7 refuted), the "Hartnoll RG = Ricci flow" identification, and the ISCO as BK cutoff before a derivation exists.

## 6. Open questions for Tom (one line each)
- Which object is "modular percolation": the width ladder (reading 1), a Bernoulli/Ricci-deleted percolation on the isogeny/Farey tree (2), or OpenAI's unimodular percolation (4)?
- "Chern-Ricci flow on elliptical curves": a flow on the curves (dimension 1: the Chern-Ricci flow on a Riemann surface is the ordinary normalised Ricci flow, which for a torus is trivial; TF/OPENAI_NAVIER_STOKES_THESIS_RELATION_2026-09-08.md:1497 says the flat torus is not squeezed by intrinsic Ricci flow) or on the universal elliptic *surface* (TWY's setting)?
- Is the ISCO meant as the Planck-cell cutoff l l' = 2 pi of `bk_area`? The thesis only ever has ISCO as 9M, 27 = |det B_2(167)|, and a mass depth.
