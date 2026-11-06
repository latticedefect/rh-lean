# B4_widen_stitch — triage verdicts (widening / stitched route; LIVE input `RH.Stitch.TransferStep.widen_core`)

Companion table: `dag/triage/B4_widen_stitch.tsv` (299 rows = 253 theorems + 46 defs/structures; columns `file theorem verdict match route role evidence`).
Method: every file read in full; sorry/axiom counted in code only, by `collectAxioms` over the compiled intake modules in `work_scan/build`
(`work_scan/agent_B4/ax_*.out`); duplicates from `dag/dupscan.tsv`, re-checked in Lean where a verdict says "Lean-checked"
(scratch in `work_scan/agent_B4/t*.lean` and `lean_run_code`). `PhotonFree.lean` (window_doors) and `Unfilled.lean` do not compile in the scan
(see their sections); they were judged by reading plus Lean checks of the statements.

## Summary

- Verdicts over the 253 theorems: NEW 110, COPY 70, IN_DAG 46, SPECIAL_CASE_OF 19, CANONICAL 8 (defs: NEW 33, COPY 8, IN_DAG 5).
- **Nothing in this batch proves, refutes, or reduces `widen_core` to something weaker.** Every `widen_core` item is an exact reformulation
  (iff / equality), a bound on a piece, a tool, or the refutation of a *proof strategy*. Details in the last section.
- Real code-level `sorry`s: 4 theorems, 0 axioms. `WidenCoreHammer.hole` and `hole_two` ARE the live open input (restated / its n=2 case).
  `Open.photonFree_lt_two` and `Open.band_concentration` are moot (the base case to x<=2 is sealed by `RH.Stitch.B2.photonFree_le_two`).
  Everything else is sorry-free with axioms `propext, Classical.choice, Quot.sound` only.
- Files to FILE: the hammer set `WidenTwo`, `WidenTwoQ`, `WidenTwoTail`, `WidenHammer`, `WidenEps`, `WidenKernelNoGo`, `StripCS`, `GalerkinStep`,
  `ResonanceStrip`; plus `WidenPrime` (Parts 1-3), `DoorWiden`, `Stitches` (minus copies), `CCFill`, `ArchSplit`; low-value, route-less:
  `Lucas`, `SquareWave`, `Hurwitz`, `FourthMoment` (4 theorems).
- Files to SKIP: `Main`, `Open` (stale copies/moot, superseded by filed `band/Band.lean` and `B2.photonFree_le_two`), `PhotonFree`
  (superseded by sealed hub/Window doors; also not compilable), `ArchFacts` (verbatim subset of `FourthMoment` + sealed), `sonnet_grind/Stitch`,
  `WidenDilate` (strict subset of `WidenHammer`), `WidenCoreHammer` (only restates the open input), `Unfilled` (comment only).
- New routes (RH-concluding or RH-equivalent, not in `dag/ROUTES.md`): `WidenPrime.rh_of_steps` / `rh_iff_steps`,
  `DoorWiden.rh_of_margin_induction`, `DoorWiden.rh_of_brandt_banach` (a special case of a sealed door), `Stitches.e8Lines_iff_leaf`,
  `e8Lines_iff_connes`, `leaf_iff_definite_double`, `leaf_iff_hodge`; glue to Leaf: `cascade_imp_leaf`, `natural_imp_leaf`, `even_imp_leaf`.
  None of them removes `widen_core`; the first four feed the live door.
- Surprises: (1) `Main.lean` and `Open.lean` are stale — `band/Band.lean` (unit 16) is filed, with the same lemmas kept private in the sealed
  Solutions, and `Band.photonFree_le_seventeen_tenths` / `B2.photonFree_le_two` are unconditional, so `BandHyp` is no longer needed.
  (2) DoorWiden's "unfinished converse" (every pole-free window is `H` of a window) is already sealed as `CC.exists_Qpre`; with it
  `PFLevel x <-> forall f, 0 <= W_x (H f)` is proved (`t6.lean`). (3) `ArchSplit.digamma_dup` and `archKernel_even_add_odd` are already
  sealed in `RH.LPMargin` (`digamma_duplication`, `arch_split`). (4) The `PhotonFree.lean` "payment" route is a trivial corollary of
  `leaf_iff_photonFree` + `leaf_iff_stability` (the payment hypotheses are superfluous). (5) For n=2 the live input is the single 1-D integral
  inequality `int_0^inf ghat^2 K2 >= 0` and the integrand is positive for tau>=24; the whole difficulty sits on [0,24).

---

## What this batch does to `widen_core`

Reference statement (sealed, `by sorry`): for `n >= 2`, `PFLevel n -> forall pole-free level-(n+1) g, 0 <= weilForm n g`.
Sealed `widen_core_iff`: that conclusion is *exactly* `PFLevel (n+1)`, so over all `n` it is RH-strength (and `WidenPrime.widenCore_of_rh`
re-derives, from sealed theorems only, that RH gives it for every n, even without the `PFLevel n` hypothesis).

**Exact reformulations (no strength lost, nothing closed)**
- `WidenPrime.weilForm_step`: `W_n = W_{n-1} - combTerm n` for every n and every g (finite-sum bookkeeping). Hence `widen_core(n) <-> WidenStep n`;
  at `n = p^k` it is `PrimeStep p k` (companion trace form, `combTerm_prime_pow`), at non-prime-powers it is `FreeStep n` (comb fixed:
  pure window widening). `rh_iff_steps`: `RH <-> (all PrimeStep) /\ (all FreeStep)`. `primeStep_iff_pfLevel`: `PrimeStep p k <-> PFLevel (p^k+1)`.
- `DoorWiden.weilForm_eq_of_level` (comb frozen: `W_x g = W_y g` for level-y g, x >= y; Lean-checked it re-gives sealed `weilForm_succ_eq`)
  and `pfLevel_iff_all_cuts`: the step compares one fixed form on a growing family of supports; integers and primes play no role in the statement.
- `WidenHammer.widen_iff_dilation`: `widen_core(n) <-> DilationStep n` (dilation by `lam = log(n+1)/log n`; "no loss, no gain").
- `DoorWiden` Part E + sealed `exists_Qpre`: `PFLevel x <-> forall level-x window f, 0 <= W_x (H f)`, `H = 1/4 - d^2/dw^2`
  (the photon constraint disappears; Lean-checked, `t6.lean`).
- **n = 2 rung** (`WidenTwo`, `WidenTwoQ`): Lean-checked (`t2.lean`) `PFLevel 3 <-> forall pole-free level-3 g, 0 <= int_0^inf ghat(t)^2 K2(t) dt`
  and `<-> forall level-3 windows h, 0 <= int_0^inf hhat(t)^2 (t^2+1/4)^2 K2(t) dt`, with `K2(t) = k(t) - sqrt2 log2 cos(t log 2)`.
  `WidenTwoTail.K2_tail`: `K2 >= 0.02` for `t >= 24`. Sealed `archKernel_zero_lt_sharp` gives `K2(0) < -5.356 < 0` (Lean-checked), so the
  n=2 obligation reduces to the head `[0,24)`. This is the only place where a finite, concrete instance (a single level, `PFLevel 3`) is isolated;
  the rung is *not* proved here (`WidenCoreHammer.hole_two` is its open form).

**Refuted proof strategies (not refutations of `widen_core`)**
- `WidenKernelNoGo.kernel_ineq_not_eventually_lam`: for every stretch `lam > 1` and `y >= 2` the pointwise kernel inequality
  `(k(t) - k(t/lam))/2 <= P_1(t) - P_lam,y(t)` fails eventually (generalises the sealed golden no-go, Lean-checked); `widen_step_kernel_fails` is the
  integer step. `WidenEps`: the no-go is an `eps = 0` knife edge (`eps > 0` is fine at large t) and the pointwise comparison fails at `t = 0`
  for every `eps >= 0` when `Lambda(n+1) > 0`. `WidenHammer.arch_drop`: dilation lowers the archimedean energy. Net: dilation + *pointwise* kernel
  domination is dead; the *averaged* `DilationStep n` is still exactly equivalent to widen_core.

**Tools for pieces of the step**
- `StripCS.autocorr_le_edge`: `|A_g(t)|` is at most the mass of `g^2` on the edge strip `[t-a, a]` — a bound for the activated comb term
  `combTerm n g` in `WidenStep`. `GalerkinStep` (Schur/Galerkin positivity) is a tool for `PFMat`, i.e. for the hypothesis of the sealed door
  `RH.ConnectWeil.riemannHypothesis_of_matrices` and `widenCore_of_galerkin`. `WidenPrime.PrimeCert` is the certificate shape for `PrimeStep`
  (`primeStep_of_cert`; `primeCert_two_of_rh`: certificates exist iff RH-strength).
- `DoorWiden.rh_of_margin_induction`: RH from a margin-carrying induction (`QPF`); "a named shape, not a reduction" (its hypotheses are true
  exactly when RH is). `rh_of_brandt_banach`/`widen_core_of_brandt_banach`: instances of the sealed Banach door; `brandt_banach_hyps_of_widen_core`
  shows that with an unconstrained `U` the hypotheses are equivalent to widen_core.

**Net effect on the live input:** unchanged. After filing, `dag/ROUTES.md` still lists exactly one open statement on the live path. The
useful filed output is: the exact decompositions above (`weilForm_step`, `rh_iff_steps`, `widen_iff_dilation`, `pfLevel_iff_all_cuts`,
`pfLevel_iff_hop`/`pf3_iff_Q`), the n=2 integral reduction + tail, and the no-go family that closes off the pointwise-kernel strategy.
`hole`/`hole_two` must NOT be filed (they are the sealed open statement and its n=2 case; `hole_two` follows from `widen_core 2` — Lean-checked).

---

## Per file

Routes use the names of `dag/ROUTES.md`. "LIVE" = the stitched route via `widen_core`.

### hammer/WidenTwo.lean — FILE whole
- Open sorries: none. Routes: LIVE, n=2 rung. New routes: none.
- 3 theorems (NEW): `primeComb_two`, `weilForm_two_fourier`, `widenCore_two_iff`; def `K2`. Together with sealed `widen_core_iff`: `PFLevel 3 <-> Fourier integral >= 0` (Lean-checked).

### hammer/WidenTwoQ.lean — FILE whole (K2 is a copy of `WidenTwo.K2`; import it)
- Open sorries: none. Routes: LIVE, n=2. `rung_two_Q` NEW; with `DoorWiden.isWindow_Hop`/`poleMoment_Hop` gives the iff `PFLevel 3 <-> Q-form` (Lean-checked).

### hammer/WidenTwoTail.lean — FILE whole (K2 copy)
- Open sorries: none. Routes: LIVE, n=2. `K2_tail` (K2 >= 0.02 for t >= 24) and its numeric helpers (`partial_24`, `k_24`, `sqrt2_log2_lt`), all NEW.

### hammer/WidenCoreHammer.lean — SKIP (restates the open input)
- Open sorries: 2 (`hole`, `hole_two`) — real `sorryAx`; they are `RH.Stitch.TransferStep.widen_core` and its `n = 2` case. Nothing new to file.
- `hole` = IN_DAG `widen_core`; `hole_two` = SPECIAL_CASE_OF `widen_core 2` (Lean-checked). Block: the live route (they ARE the live input).

### hammer/WidenDilate.lean — SKIP: superseded by hammer/WidenHammer.lean
- Its 3 theorems (`weilForm_dilate`, `weilForm_step_eq`, `arch_drop`) are the first 3 of `WidenHammer`, statement-identical (dupscan).

### hammer/WidenHammer.lean — FILE whole (CANONICAL for the dilation family)
- Open sorries: none. Routes: LIVE. `widen_iff_dilation` NEW (exact reformulation), `DilationStep` def, three CANONICAL lemmas.

### hammer/WidenEps.lean — FILE whole
- Open sorries: none. Routes: LIVE (obstruction analysis of the dilation route). 3 NEW theorems; imports sealed `ArchLogSharp` / `DigammaQuarter` bounds.

### hammer/WidenKernelNoGo.lean — FILE whole
- Open sorries: none. Routes: LIVE (refutes a proof strategy). `kernel_ineq_not_eventually_lam` NEW and strictly stronger than sealed
  `GoldenNotEventually.kernel_ineq_not_eventually` (Lean-checked); `widen_step_kernel_fails` is its instance (SPECIAL_CASE_OF).

### hammer/StripCS.lean — FILE whole (CANONICAL)
- Open sorries: none. Routes: LIVE (bound for the activated comb term). `autocorr_le_edge` NEW.

### hammer/GalerkinStep.lean — FILE whole
- Open sorries: none. Routes: tool for `RH.ConnectWeil.riemannHypothesis_of_matrices`/`widenCore_of_galerkin` (PFMat); not attached. 2 NEW theorems
  (Mathlib has `discrim_le_zero`, converse direction only). `window_doors/PhotonFree.quad_nonneg_of_cs` is a special case (Lean-checked).

### hammer/ResonanceStrip.lean — FILE whole (route: none)
- Open sorries: none. 6 NEW theorems about modular-surface resonances (`0 < Re(rho/2) < 1/2`; `Lambda(2s) != 0` for `Re s >= 1/2`, `s != 1/2`;
  Casimir of a zero has positive real part). Serves no door; an obstruction note for the surface-spectrum squeeze (`RH.LPMargin.phi`).

### widen_prime/WidenPrime.lean — FILE except Part 0 (copies of companion/Companion.lean, B6), `isWindow_hasCompactSupport`, `WidenCore` def, `widenCore_iff_pfLevel`
- Open sorries: none. Routes: LIVE (exact step decomposition).
- Part 0 (26 theorems + defs `Hn, Pair, Fp, Tdiag, trC, ip`) is a verbatim copy of `intake/raw/plans_2026-11-03/companion/Companion.lean` (CANONICAL, batch
  B6); Parts 1-3 depend on it, so file Companion first. `WidenCore` is defeq (rfl) to sealed `RH.ConnectWeil.WidenCore`; `widenCore_iff_pfLevel` is sealed
  `widen_core_iff` (Lean-checked). `isWindow_hasCompactSupport` is IN_DAG.
- NEW: `primeComb_succ`, `weilForm_step`, `combTerm_eq_zero`, `weilForm_step_not_primePow`, `combTerm_prime_pow`, `weilForm_step_trace`,
  `widenCore_iff_widenStep`, `widenCore_iff_primeStep`, `hcore_iff_primeStep`, `widenCore_iff_freeStep`, `primeStep_iff_pfLevel`, `rh_of_steps`, `rh_iff_steps`,
  `primeStep_of_cert`, `primeCert_mono`, `primeCert_two_of_rh`, `ramanujanCert_expand`, `ramanujan_of_cert`; SPECIAL_CASE_OF: `widenCore_of_rh`.
- **New routes:**
  - `rh_of_steps` : `(hP : forall p k, p.Prime -> k != 0 -> PrimeStep p k) (hF : forall n, 2 <= n -> not IsPrimePow n -> FreeStep n) |- RiemannHypothesis`
    (`PrimeStep p k := forall g, IsWindow (p^k+1) g -> poleMoment g = 0 -> log p/p^k * <g, Tr F_p^k g> <= weilForm (p^k-1) g`;
    `FreeStep n := forall g, IsWindow (n+1) g -> poleMoment g = 0 -> 0 <= weilForm (n-1) g`). Equivalent in strength to the live input (it is widen_core without the
    `PFLevel n` hypothesis, split by prime power); proof is one application of sealed `riemannHypothesis_of_widen_core`.
  - `rh_iff_steps` : `RiemannHypothesis <-> (hP-type statement) /\ (hF-type statement)` — a new equivalence with RH (not among the 14 in ROUTES section 3).

### door_widen/DoorWiden.lean — FILE except `isWindow_mono'`, `hasCompactSupport_of_window` (IN_DAG), `poleMoment_Hop` (use sealed `CC.poleMoment_Q`), and the unused Green's-function block (`ibp_pole`, `hasDerivAt_deriv_of_smooth`, `window_zero_of_ge`, `prim`, `prim_*`; superseded by sealed `exists_Qpre`)
- Open sorries: none. Routes: LIVE (Parts A, B, E), sealed door `RH.Thesis.BanachWiden.riemannHypothesis_of_banach_approx` (Part F), none (Part C ground-state).
- `autocorr_eq_zero_of_gt` is CANONICAL (copies: `FillM3M7` (B1), `sonnet_grind/Stitch`); keep `deriv_even_odd`, `deriv_odd_even` (used by `isWindow_Hop`).
- NEW of value: `weilForm_eq_of_level`, `pfLevel_iff_all_cuts`, `weilFormL`/`PFL` family (`pfL_between`, `pfL_mono`, ...), `isWindow_Hop`,
  `weilForm_Hop_nonneg_of_pfLevel`, `pfLevel_of_qpf`, `banach_hyps_of_widen_core`, `brandt_banach_hyps_of_widen_core`; Part C (`groundState_*`) has no route.
- SPECIAL_CASE_OF: `widen_core_of_brandt_banach` (Banach `Q := -B(U,U)`), `rh_of_brandt_banach`.
- **New routes:**
  - `rh_of_margin_induction` : `(m : N -> R) (hm : forall n, 0 <= m n) (hbase : QPF (m 2) 2) (hstep : forall n >= 2, QPF (m n) n -> QPF (m (n+1)) (n+1)) |- RiemannHypothesis`
    (`QPF m x := forall pole-free level-x g, m * int g^2 <= weilForm x g`). Ends in the live door; true exactly when RH is.
  - `rh_of_brandt_banach` : `(L : N -> CascadeLevel) (U : forall n k, (R -> R) -> (L k).V) (horth : photon-orthogonality of U n k g) (hbanach : contraction of -B_k(U,U) to weilForm n) |- RiemannHypothesis`
    (special case of the sealed Banach door, so not a new door).

### stitches/Stitches.lean — FILE except `SpecZCohomology*`, `specZ_to_hodge` (IN_DAG, Vendor.Nov02.HodgeRealisation), `cs_of_quad`, `weilTriangle_of_pf`, `companionUnitary_of_pf_ramanujan` and the Companion defs they need (copies of FillM3M7, B1)
- Open sorries: none. Routes: glue between sealed doors (Hodge/Cascade/Natural, the five `RH.Window.*` doors, E8 ladder, Ihara closure).
- SPECIAL_CASE_OF (one-line compositions of sealed theorems, keep for wiring): `cascade_imp_hodge`, `cascade_imp_leaf`, `natural_imp_leaf`, `even_imp_leaf`, `leaf_iff_hodge`.
- NEW: window-door lattice `definite_to_photon`, `photon_to_krein`, `golden_to_krein`, `definite_to_square_plus`; `companion_root_norm_of_le`,
  `le_of_companion_root_norm`; `cascade_imp_e8Lines`; `euler_eq_lefschetz_sub_arch` (trivial, no route).
- **New routes / equivalences (all sorry-free):**
  - `leaf_iff_definite_double : Hub.Leaf <-> exists V : R -> (R -> R) -> R, forall x > 1, forall g, IsWindow x g -> weilForm x g = ||V x g||^2` (all five window doors are tight).
  - `e8Lines_iff_leaf : E8Lines <-> Hub.Leaf` (`E8Lines := forall s, 0 < Re s < 8 -> s != 2 -> mellin(P8reg) s = 0 -> Re s = 1 or Re s = 7`), and `e8Lines_iff_connes : E8Lines <-> ConnesPositive`.
  - `cascade_imp_leaf (C : CascadeBridge)`, `natural_imp_leaf (R : NaturalHodgeRealisation)`, `even_imp_leaf (E : EvenNaturalRealisation)`: Leaf versions of sealed doors.
  - `leaf_iff_hodge : Hub.Leaf <-> Nonempty HodgeRealisation` (leaf version of a sealed equivalence).

### attack_thermal/ArchSplit.lean — FILE except `digamma_conj` (IN_DAG), `digamma_dup`, `archKernel_even_add_odd` (follow from sealed `LPMargin.digamma_duplication` / `arch_split`, Lean-checked) and the local defs `archKernel` / `archKernelOdd` (rfl to `RH.Thesis.archKernel` / `RH.LPMargin.archOdd`; rebase onto them)
- Open sorries: none. Routes: none (Wick/elliptic reading of the arch kernel). Coordination: `horn_v2/HornWick.lean` Part A (B6) is a verbatim copy; file from this standalone module.
- NEW: `archKernel_split` (name clashes with an unrelated sealed `RH.ArchEnclosure.archKernel_split`), `ellipticKernel_two`, `archKernel_eq_cont_sub_order_two`,
  `archKernelOdd_split`, `archKernelOdd_sub_even`, `archKernel_lt_cont`. CANONICAL (copied in HornWick): `digamma_reflect`, `re_cot_quarter`, `re_log_two`.

### ccfill/CCFill.lean — FILE whole
- Open sorries: none (it only reduces the open statements). Routes: the open statements `RH.Thesis.CC.Skel.sonin_trace_identity` (N1) and `eps_form_bound` (N2), i.e. the
  Connes-Consani base-case route `photonFree_le_two_of_dominates`. That route is NOT live: the base case is sealed by `RH.Stitch.B2.photonFree_le_two`.
- Lean-checked: `N1_of_M3_M5` has exactly the sealed N1 statement (and the converse split holds); `N2_of_U : SonTrUpper -> (sealed eps_form_bound)`. 6 NEW theorems + 7 Prop defs.

### sonnet_grind/Stitch.lean — SKIP: superseded by hammer/StripCS.lean and DoorWiden
- Open sorries: none. `window_hasCompactSupport` IN_DAG; `autocorr_eq_zero_of_log_lt` copy of `DoorWiden.autocorr_eq_zero_of_gt`; `autocorr_abs_le` NEW but
  the same bound for even windows as `StripCS.autocorr_le_edge` (equal strip masses by evenness — not checked in Lean). File `autocorr_abs_le` alone only if StripCS is not filed.

### sonnet_grind/ArchFacts.lean — SKIP: superseded by FourthMoment.lean (verbatim subset) and the DAG
- Its 3 theorems: two IN_DAG, `archKernel_abs_le_linear` follows from vendored `RH.ConnectWeil.archKernel_abs_le` (Lean-checked).

### sonnet_grind/FourthMoment.lean — FILE except `archKernel_eq_archWeight_sub`, `archKernel_continuous` (IN_DAG), `archKernel_abs_le_linear` (SPECIAL_CASE_OF vendored lemma)
- Open sorries: none. Routes: none (negative result on the CC bathtub base-case route; base case sealed otherwise). File: `integral_const_Ioc'`, `piece`, `params`, `fourth_moment_no_gain` (low priority).

### sonnet_grind/SquareWave.lean — FILE whole (route: none; low priority)
- Open sorries: none. 12 NEW lemmas ending in `squareWaveConverges` (thesis scaffold `LeibnizChebyshev`); nothing in the DAG uses it.

### sonnet_grind/Hurwitz.lean — FILE whole as a definition + `decide +kernel` certificate file (route: none; low priority)
- Open sorries: none (the word appears only in the docstring). 0 theorems: `hurwitzClassNumber`, `kroneckerLHS/RHS` defs and 19 `example`s by `decide +kernel`.

### sonnet_grind/Unfilled.lean — SKIP: comment-only
- No declarations (the scan error is the unclosed docstring). It records holes analysed and not filled: `Certificate.nearBlock_nonneg` refuted numerically (receipt 165),
  `PaymentFG.sign_ineq` false per Littlewood (not refutable at the pin), `PaymentTeeth.anchor_data`/`envelope_anchor`, `envelope_tooth_step`, `deBruijn_budget_*`, `OnoSaad`/`HeckeOperator`
  defs. Worth a line each in `LIVE_PROOF.md` section 8 if not already there.

### window_doors/Lucas.lean — FILE except `lucas_eq_trace_frobenius_form` (identical statement to `lucas_eq_dickson`)
- Open sorries: none. Route: none (golden-matrix arithmetic). Mathlib has no Lucas sequence. Low priority.

### window_doors/PhotonFree.lean — SKIP: superseded (and not compilable)
- Not compiled: imports `RiemannHypothesis.TheSwing`, `PairGramExpansion` outside the repo; `PairGram.weilFormBilinear` does not exist in the DAG.
- `leaf_of_thesisRH` = IN_DAG `RH.Window.leaf_of_thesisRH`; `stability_of_photonFree_and_payment` and `zeta_ne_zero_of_photonFree_and_payment` are special cases of
  sealed `leaf_iff_stability`/`leaf_iff_photonFree`/`PhotonFree.zeta_ne_zero_of_photonFree` with superfluous extra hypotheses (Lean-checked); `quad_nonneg_of_cs` = `schur_two` (Lean-checked).
- Route "photon-free + payment => zeta != 0": hypotheses `(e) (he) (he1) (hfree) (hpay) (hepos)`; NOT a new route.

### connes_consani/Main.lean — SKIP: superseded by band/Band.lean (filed, unit 16)
- Open sorries: none. 66 theorems: 30 IN_DAG, 36 COPY of `band/Band.lean` declarations (renamed `κ_le -> kappa_le`, `κ2_le -> kappa2_le`, `φs_le -> phis_le`). Dependency closure
  (computed from the compiled module): everything feeding the sealed `photonFree_upto_1_4` / `photonFree_le_seven_fifths` is kept private inside
  `Solutions/S_RH_Thesis_CC_photonFree_upto_1_4.lean`; the rest (`photonFree_le_1_7_of_band`, `arch_nonneg_Q_of_band`, `numeric_cert2`, `cell_lower2`, `tail_lower2`, `archKernel_ge_of_le`, `BandHyp`/`θ2`)
  is the `BandHyp`-conditional branch, superseded by unconditional sealed `Band.photonFree_le_seventeen_tenths`.

### connes_consani/Open.lean — SKIP: moot
- Open sorries: 2. `photonFree_lt_two` : SPECIAL_CASE_OF sealed `RH.Stitch.B2.photonFree_le_two` (Lean-checked) — so the sorry is not an open problem. `band_concentration : BandHyp`
  (float-computed prolate eigenvalue bounds) is unproved and unrefuted but no longer needed. Block: nothing live.
