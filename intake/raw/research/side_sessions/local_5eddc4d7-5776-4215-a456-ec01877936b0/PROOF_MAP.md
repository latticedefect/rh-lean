# PROOF MAP — the live proof, read this first after every compaction

Fork `openai-math`, branch `thesis-bridge`, `lean/OAI/Bridge`. Written 2026-10-22 from the commits since 10-20
(`git log --since=2026-10-20 --reverse`). Tip when written: `30a63be1b`.

**Status: DRAFT — waiting for Tom's corrections.** Where Tom corrects it, his word replaces mine here.

## How to reload after a compaction
1. Read this file.
2. `git log --since=<yesterday> --reverse` on thesis-bridge; anything newer than the tip above updates this map.
3. Then the inventory (`INVENTORY_BRIDGE_2026-10-21.md`) for file-level detail. Do not answer from the compacted summary.
4. Do not pull in July thesis material (`lean_rh_final` CloseTarget / stability route / ANNOUNCEMENT / THE_CLOSE) as part of this
   proof. On 10-22 I ported CloseTarget and built on it; Tom: "I don't think we were using that". Dropped from the proof; at Tom's request ("put everything as committed") the files are now
   committed for reference only (`ba2d10248`: `OAI/Thesis/`, `OAI/Bridge/PaymentPhoton.lean`).

## The spine (OpenAI's chain, boundary θ as a parameter)
`ForceHalf`: `UniformCommonProbeAt θ c` ⟹ `β ≤ θ` (`beta_le_of_probe_at`); at θ = ½, ζ ≠ 0 on Re s > ½
(`rh_of_probe_half`) ⟹ RH. OpenAI's own Prop is the θ = 41999/48000 instance (`uniformCommonProbe_iff`).
OpenAI's unconditional result: β ≤ 41999/48000 (`TailOpenAI.beta_le`, through `detector_certified_bands`).
The in-place edit 7/8 → 41999/48000 (commit 08ed419de) is verified on standard axioms.

Everything feeds this spine. Two routes in.

## Route A — OpenAI's own probe J = F.probe η, through the photon
- Low side: J = slot sum of photon + cusp integrals / N, for every orthonormal photon family
  (`ProbeBraid.probe_braid`, `ContractProbe.sourceProbe_photon_cusp`).
- High side: J = (photon principal rows + free rows u ≠ 1) / sourceNorm, all K = D.N slots, all large Z
  (`PrincipalPhoton.principalRowIntegral_eq_photon`: principal row = `photonTargetEta0.L` = L(η₀) = ζ·L(χ₋₃) times Euler
  factors; `ContractHigh.sourceProbe_high_photon_eventually`).
- Low = high on the contract probe (`JoinUp.probe_joined` for K = 0; `ContractHigh.sourceProbe_joined_eventually`).
- Into the spine at every θ: `ContractSpine.primitiveContractAt_of_photon`, `PhotonSplitAt`, `rh_of_photonSplit_half`.
- **Open at ½** (the four clauses of `PhotonSplitAt (1/2) c`):
  1. Euler correction H on Re s > ½ with ‖H − 1‖ ≤ ½. OpenAI's `sourceCorrection` cannot do it
     (`ForceHalf.marked_plus_D_eq`: the cube coordinate R enters linearly, ‖R‖ = ‖A‖ at Re x = ½).
  2. Low bound J = O(x^{½+c+ω}).
  3. Photon principal rows / N − signal = O(x^{β+c−σ}).
  4. Free rows / N = O(x^{β+c−σ}).
- Related: `PhotonPrincipalSplit` (per Poisson block the photon = aliasing class of u = 1; no window-free family gives
  photon = principal), `CrossBlockPhoton` (across blocks: density + j ≠ 0 sextic rows, `sexticRows_signal`),
  `GramPhotonSplit.low_exponent_of_split` (the b/12 goes away when κ ≥ b/6).

## Route B — the photon tower
- Levels: CM(−108) photon levels `PhotonLevel photonTargetEta0`, Ward at 2 and 3, target L(η₀) = ζ·L(χ₋₃)
  (`PhotonTargetEta0`, `PhotonLevel.R_sub_L_eq`: R − L = window tail Δ + far tails, over X^s Γ(s)).
- Front: every level zero is pinned to a zero of L(η₀) within ‖1/Γ‖·ε_k (`PhotonFrontAny.photon_zero_pinned_eta0`);
  OpenAI's region carried onto the tower (`ConnectPhoton.photonLevels_zeroFree_openai`).
- Signal tower on Re = 3 (`LevelTower.levelTower`), rectangle shift to Re = ½ + ω (`PhotonWallBox.riemannHypothesis_of_boxes`),
  `RHTie.riemannHypothesis_of_photonWall`, `PhotonLevelSignal.riemannHypothesis_of_photonLevels` → spine at ½.
- The input: the window tail per box. `TailEventually` (each fixed box, eventually in k; box heights φⁿ suffice,
  `tailEventually_of_golden`) ⟹ RH (`riemannHypothesis_of_tailEventually`).
- Above 41999/48000 the input is supplied by OpenAI (β bound + `polynomial_reciprocal_bound` + the pole turned into a zero):
  `TailOpenAI.tail_above_openai`, so RH ⟸ strip only (`riemannHypothesis_of_strip`), given `LevelContinuation`.
- The pole: s = 1 is the photon; regularized G̃ = (s − 1)/(regL + (s − 1)D_k); `PoleCheck`; `RenormalizedTower` now
  carries `Rreg` and is inhabited.
- **Open**: the strip ½ < Re s ≤ 41999/48000 (`hstrip` of `riemannHypothesis_of_strip`); `LevelContinuation` (R_k − L
  analytic on Re > 0, → 0 locally uniformly; classical, not proved); no `PhotonLevel` instance built in Lean.

## Route C — the Ward-renormalized Grassmann product (10-22, `WardGrassmann.lean`, committed)
- R_n(s) = ∏_{p<n}(1 − p^{−s}) · e^{K_{log n}(s)}, K_L(s) = ∫₀^L (e^{(1−s)u} − e^{−u})/u du (Ward counterterm: the photon's
  PNT term). Proved: K_L entire; Frullani K_∞ = −log(s−1); R_n → 1/((s−1)ζ(s)) on Re s > 1;
  `riemannHypothesis_of_wardConvergence` (standard axioms): locally uniform convergence of R_n on Re s > ½ ⟹ RH.
- **Open input:** `WardConvergence`. RH-equivalent (RH ⟹ it by the explicit formula, not formalized). Numerics
  (`grassmann_ward/`): Ward-renormalized window norms converge to ∫|1/ζ|² to P = 10⁷ at σ = .75/.6/.55, decreasing at ½.
- Un-renormalized (photon left in) the product blows up (10¹⁶⁸): the photon must be Ward-subtracted, as in route B.

## Supporting pieces (proved)
- Hurwitz: zeros leave only via the line or to infinity (`Hurwitz.riemannHypothesis_of_zeroFree_limit`).
- Hidden zeros: a zero is hidden until log N ≳ γ²/(β − ½) (`TowerProbe.hidden_zero_le`).
- Symmetric levels: visible zeros on the line ⟹ RH (`SymmetricLevels.riemannHypothesis_of_symmetricLevels`).
- Lee–Yang per prime site, induction over primes (`LeeYangPrimes`), on each level's data via Deligne
  (`level_euler_sites_nonzero`, `GraphRH`). Finite stages only; does not reach the strip by itself.
- Why the photon: dual-cancelling CM vectors are orthogonal to it (`DualCancel`, `PhotonSector.cm_dual_cancel_orthogonal_photon`).
- QED Wilson kernel = Hecke pencil at 2 (thesis D4_TEMPORAL_TRANSFER_AND_IHARA, 10-05): transfer metric Tᵀ M T = 2M,
  det M = (8 − λ²)/4; metric ≥ 0 ⟹ site zero-free on Re > ½; photon λ = 3 is the indefinite direction
  (`WilsonPencil`, committed 10-22). Per prime only. Thesis "Grassmann" = fermionic determinant (Ch11), not a
  Grassmannian manifold.
- Ch11 level determinant (`BowenLanford`, committed 10-22): det((1+2t²)I − tB) = ∏ Wilson pencils; photon × cusp at
  t = 2^{−s}, cusp zero-free on Re > ½; tr Bᵏ = Σ_{d|k} d π_d. Test: all 2-isogeny objects are 2πi/log 2-periodic;
  ζ and regL η₀ are not (`zeta_not_periodic`, `not_tower_of_periodic`), so it does not carry across rational primes.
- Archimedean: dilation flow diagonal on Mellin, |e^{x(½−s)}| = 1 iff Re s = ½; levels' X^sΓ(s) = Mellin of the dilated
  heat state (`Archimedean`); throat ⟨ξ|U_x|ξ⟩ = 1/√cosh x (`Throat`).

## Context, not the live route
- 10-20 morning: OpenAI's exponent walls and motive (gap note
  `thesis_final/16_riemann_hypothesis/OPENAI_QUASI_RH_GAP_2026-10-19.md` §4): why their architecture stops at 41999/48000
  (walls 31/36, b/12 never reaches ½, the 2/3 Euler wall = the ch9 motive). Files: Ceiling, TeethFit, TeethContour,
  FieldWall, SplitWall (committed `7f7ec6c55`, conditional). Loss forms in some are stale (§4u).
- July thesis (`lean_rh_final`): separate route, not used here.
