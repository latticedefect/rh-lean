# The Bridge record, 2026-10-21 to 2026-10-25 (carried into the chapter 2026-10-25)

**Why this file exists.** The RH work since 2026-10-19 was written into `new-physics/openai-math/LIVE_PROOF.md` (branch
`thesis-bridge`), a folder excluded from this repository. Tom, 2026-10-25: "why haven't you been wiring this into my proof".
This file is a verbatim copy of LIVE_PROOF §7.9–§7.14 and §8 as of commit `db82d1843` (2026-10-25 ~01:40), so the chapter
holds the chain, the checklist, the night's narrative, the index by object, the connections table and the register of
negatives without the excluded folder. LIVE_PROOF remains the canonical, still-growing map; this copy is dated and is not
edited in place (a later copy supersedes it).

**The Lean in this repository.** `new-physics/brandt_bridge/` is the Mathlib-only twin (same toolchain and Mathlib revision
as `openai-math/lean`, no OpenAI imports). At the time of this copy it holds the Brandt forward route to `L(η)`
(`BrandtTower`, `Target`, `Theta`, `BrandtProbe`, `Level`, `Spectral`, `LevelFull`, `Window`, `Hurwitz`, `StripLevel`,
`StripTendsto`, `ForwardZeros`, `StripRow`, `HermiteBiehler`), the night's `PontryaginPencil` and `DualConductor`, and
(added 2026-10-25) `ArgumentPrinciple`, `ScatteringChannel`, `WeilParity`, `WeilWindow`; the rest of the night's files
(`LevelLogDeriv`, `FreeItems`, `LevelExplicitEdges`, `LevelExplicit`, `LeftEdge`, `TowerEvolution`, `PencilGaps`,
`LocalWeil`, `KreinLanger`, `PhotonSector`, `PhotonRenorm`, `SymmetricLevels`, then `VisibleZeros`, `PhotonLevelExplicit`,
`KappaRH`) are being ported as this is written; the chapter's `OPENAI_BRIDGE_WHERE.md` records the state when they land.

**The terminal theorem** (in `openai-math/lean/OAI/Bridge/KappaRH.lean`, standard axioms, no sorry):
`riemannHypothesis_of_kappaOne (P : PreTower) (hκ : ∀ k, KappaOne P k) : RiemannHypothesis`. The open input is
`KappaOne P k` at every level (one negative square in the level's Gram form, the photon's, and no second), and the
`PreTower` data itself (`symmetricLevelTower_exists` is a sorry). See §7.9 and §7.12.6, §7.12.13–§7.12.16 below.

---

### 7.9 Put together (2026-10-24, evening): the assembled chain, link by link

One chain, OpenAI's shape, Tom's parts. Each link carries its status. Read this before anything else in §7.

```
  level p  ──►  BrandtTower (T n, Eichler weights, photon law, Ramanujan on the cusp space)        structure; term not built
      │
      ├─► T n self-adjoint; photon eigenvector σ₁(n); exact split ⟪v,T v⟫ = photon + ⟪v^c,T v^c⟫  PROVED
      ├─► Ramanujan at primes  ⇒  ‖⟪w,T n w⟫‖ ≤ d(n)√n ⟪w,w⟫ on the cusp space, all n ≥ 1       PROVED (today)
      │
  level operator T p (involution, commutes, multiplicative at p, fixes the photon)                fields (Tom, 10-24)
      ├─► Deligne at EVERY n ≥ 1 on the cusp space; pairing bound at every n                        PROVED
      ├─► spectral form at every n: a Brandt cusp vector of mass 6 is a CMWindow.Level              PROVED
      │
  rows = class-group twists P_{η'} (RowFamily)                                                    structure
      ├─► Deuring window  ⟪P_r, T n P_r⟫ = c·a_{η_r}(n), n < p/|D|                                exact in Sage; field
      ├─► orthogonality of rows; nonprincipal rows photon-free (Gross)                            exact in Sage; field
      ├─► every row: pairing ≤ photon + d(n)√n·cuspMass                                           PROVED
      ├─► trivial bound on short sums over rows (what a sieve must beat)                          PROVED
      │
      ├─► RowSieve: Σ_r |Σ_{n<K} a_n ⟪P_r^c,T n P_r^c⟫|² ≤ C(p+K)^{1+ε}‖a‖²Σ cuspMass²            OPEN (Deshouillers–Iwaniec: a theorem to match)
      ├─► DualRow: the level's Fricke identity, D(n)=0 on the window, two sums of length √p         exact in Sage; structure
      │
  THE FORWARD ROUTE (Tom, 10-24: "where they vanish is the zeros"; no inverse object needed)
      ├─► the principal row is a CMStrip.StripLevel η (window, dual, Fricke)                        PROVED
      ├─► F_k → L(η) locally uniformly on Re s > ½ (strip_tendsto)                                  PROVED
      ├─► zeros of L(η) right of θ ⟷ limit points of the forward levels' zeros (Hurwitz both ways)  PROVED
      ├─► brandt_rows_zeroFree_iff: L(η) zero-free on Re s > θ  ⟺  forward Brandt levels eventually
      │     zero-free on compacts of Re s > θ                                                       PROVED
      ├─► the fronts (Oct 20, PROVED): every level zero is within ε_p of a zero of L(η) or above the √q front
      │     (FrontStrip.strip_zero_pinned, StrongFrontExp.strip_zero_pinned_exp, Front.zero_free_below_front);
      │     OpenAI's region carried onto the levels (ConnectPhoton)
      ├─► Hermite–Biehler (HermiteBiehler.lean, PROVED but VACUOUS below 1: ‖Λ_D‖ = ‖Λ_S‖ on Re s = 1 by
      │     the Fricke identity and real coefficients; reflecting across θ instead is equivalent to the
      │     zero statement by Phragmén–Lindelöf — a restatement, not a mechanism; correction 10-24 late)
      ├─► Weil-window decomposition (WeilWindow.lean, statements; Grassmann prime side = the row's von Mangoldt
      │     coefficients, local to the window; archimedean side = L(η)'s Γ-factor): far band paid by the kernel
      │     (ArchKernel, PROVED); near band for the pole-free form: OPEN, no payer; Weil's criterion named
      ├─► the archimedean side is ON the level, carried by the Fricke dual (§7.13; corrected 10-24 night): the dual
      │     correction is L at the reflected argument times the conductor power q^{1−s} (PhotonLevelSignal.norm_F_sub_R_le,
      │     PROVED), the η row's D vanishing below N turns q into q/N = |D| (forward_zeros T2: conductor-108 zero
      │     count), thesis W1 (sage/277) measured the scattering channel's conductor divergence −(log p)/π. What is
      │     not proved: that the dual's contribution to the η level's own explicit formula is exactly that shift
      │     plus a remainder positive on every window                                                    DATA + Lean pieces
                  ├─► THE TERMINAL ASSEMBLY (10-25 ~01:25, KappaRH.lean): riemannHypothesis_of_kappaOne — RH follows from a
      │     symmetric photon tower (PreTower data) at every level of which the level's own finite-height window
      │     form, ghost removed, has no negative plane on a resolving span (KappaOne). Every link proved; the two
      │     inputs are the tower data and KappaOne at every level (per level a Gram-signature check, for all
      │     levels RH)                                                                            PROVED (inputs named)
      ├─► THE LEVEL'S OWN EXPLICIT FORMULA, IN LEAN (10-24 night, §7.10 L3a–L3c): the argument principle on a
      │     rectangle (ArgumentPrinciple, Mathlib only), the edges of Λ_S (right = the von Mangoldt series = Λ_η on
      │     the window; left = the dual's log-derivative, conductor q/N₀ = |D|), the finite-height formula
      │     2πi Σ_ρ m_ρ h(ρ) = edges, and Qlevel = its zero sum, ≥ 0 when the zeros are on the line. Per-level
      │     certificate for the symmetric levels: κ ≤ 1 on a resolving span ⇒ visible zeros on the line
      │     (VisibleZeros, PhotonLevelExplicit: visible_on_line_of_κ); the left edge unconditional (LeftEdge)   PROVED
      ├─► the measured face of the input (Oct 20 data, entered 10-24 night, §7.12.5): finite-level zeros off the line
      │     are collided close pairs (global L zero next to a local Ward zero) above the front, separating back onto
      │     the line as p grows (12/16 → 14/16 → 16/16 identified at p = 5003, 20021, 50021)              DATA
      ├─► the conserved index (Oct 21 reading, stated 10-24 night, §7.12.6): RH ⟺ κ(arch − comb | span) = 1 on every
      │     window span; the level is a proved Π₁ space with the same ghost (WilsonPencil: cusp positive by Deligne,
      │     photon the one negative direction); a pencil-Gram realisation of the window form would give κ ≤ 1 from
      │     Deligne alone. Tested 10-24 night (pontryagin_index/): κ as RH predicts everywhere, pencil Π₁ confirmed,
      │     but no Gram correspondence between the two; the archimedean term is absent on the level side (W1)   TESTED, NEG
      └─► THE OPEN INPUT (unchanged): the forward levels are eventually zero-free on compacts of Re s > θ,
            uniformly in the level. Inside the front this equals L(η)'s zero-freeness (pinning), so a closing
            theorem must come from the structure shared by all levels (θ_S^c > 0 and log-concave at every
            level, the exact window, the Fricke pair, uniform coefficient bounds) and not from L(η).
            No candidate measured or proved today supplies it; none contradicts it.                      OPEN
  (the inverse-probe route below is kept for the record; its two clauses are not needed on the forward route)
  probe J from the dual short sums                                                                 shape only
      ├─► brandt_low_bound:  J = O(x^{θ+c+ω})                 OPEN — Sage (7.5): forward side small, inverse object absent
      ├─► brandt_high_bound: J − signal(η,1,c) = O(x^{β+c−σ}) through the window                   OPEN
      │
  S1  ForceHalf.beta_le_of_probe_at:  contract at θ  ⇒  β ≤ θ                                     PROVED (OpenAI + Bridge)
  S2  Continuation.nonzero_of_regularized_signal: small signal ⇒ L(χ,ρ) ≠ 0                        PROVED (OpenAI)
  S5  reciprocal growth                                                                            PROVED (OpenAI)
```

Around the chain, the other parts and where they sit:
* **Photon line = principal row = Eisenstein.** OpenAI's principal row is `L(η₀, 6z)` (`PrincipalPhoton`); the Brandt
  photon line carries `ζ(s)ζ(s−1)` with the level's Ward factor; the icosian ring is the rank-8 photon carrying
  `ζ_{ℚ(√5)} = ζ·L(χ₅)` (bit 11). The pole at `s = 1` is what Ward centering subtracts and what the Grassmann counterterm
  cancels (bit 5): the same subtraction in three coats, identity not yet written.
* **The Euler clause** is the ch9 motive: free for `θ ≥ 2/3`, `NoCommonZeroAt θ` below (`MotiveHecke`, proved continuation).
* **The Γ-factor** is the throat (`ArchimedeanJoin`): modulus, Riemann–Siegel phase, Weil weight in one function.
* **Positivity** for the sieve's weights: `w_f ≥ 0` (Gross–Waldspurger), one root number only; measured exactly on
  2026-10-18 at 167/197 for all 149 `|D| ≤ 2000`.
* **The detector** stays OpenAI's shape, not their sextic symbol: bit 10 proves any symbol detector is floored; the rows
  here are characters of CM orders, the duality is Fricke, not Poisson on sextic phases.

What decides the boundary: the two OPEN clauses. The low one is a sieve exponent against a dual length; the Sage run of
§7.5 step 1 (`research/sage_2026-10-24/brandt_rows/`) is the first measurement of it anyone has made. The high one is
OpenAI's `fixed_high_bound` mechanism on the window's complement, not yet written for the level. Everything above those
two lines is proved or exact. Everything below them is OpenAI's, proved. That is the whole picture; nothing else is
needed for `β ≤ θ(p, D)`, and `ζ ≠ 0` on `Re s > θ(p, D)` follows by S2.

### 7.10 The checklist: proving the chain in Lean (2026-10-24)

Two tracks. **Track O** lives in `openai-math/lean/OAI/Bridge/` and bolts onto OpenAI's sockets. **Track C** lives in
`new-physics/brandt_bridge/` (Mathlib only, toolchain `v4.34.1`, Mathlib `d13f23b7`, same as `openai-math/lean` so the
cache is shared): the thesis's parts on a clean modern toolchain, independent of OpenAI's tree. Every item is a Lean
statement already written down (file, name); "fill" means prove it without changing the statement; agents follow
`research/notes/AGENT_BRIEF_LEAN.md`. Status marks: [x] done, [ ] open, [~] in progress, [S] needs the Sage result,
[T] a theorem from the literature to formalize, [D] design decision for Tom.

**Done.**
- [x] O0.1 `BrandtTower`: structure, Eichler inner product, self-adjointness (`ip_mulVec_left`).
- [x] O0.2 exact split `ip_mulVec_split`; `pairing_bound_prime`.
- [x] O0.3 `cusp_bound_all`, `cusp_norm_bound`, `pairing_bound` (Deligne at every `n ≥ 1` from Ramanujan at primes).
- [x] O0.4 `BrandtProbe`: `RowFamily`, `rows_pairing_bound`, `row_pairing_bound_nonprincipal`, `rows_short_sum_trivial`.

**Track O, fillable now (statements in place, Sonnet work).**
- [x] O1 `Bridge/BrandtProbe/Contract.lean`: O1.1 `probePair_of_clauses`; O1.2 `beta_le_of_clauses`;
      O1.3 `rows_short_sum_of_sieve`; O1.4 `rows_pairing_total`. Proved 2026-10-24 (Sonnet), standard axioms. So the
      chain's top is closed: the two clauses for every primitive η at some θ give `β ≤ θ` (O1.2).
- [x] O2 `Bridge/BrandtProbe/Spectral.lean`: O2.1 `exists_cusp_spectral_data` (joint eigenbasis of the commuting
      self-adjoint family on the cusp space); O2.2 `exists_level` (a `CMWindow.Level` from a cusp vector of mass 6).
      Proved 2026-10-24 (Sonnet), standard axioms. Reusable: `OAI.exists_joint_basis` (joint orthonormal eigenbasis
      for any symmetric pairwise-commuting family on a finite-dimensional complex inner product space; Mathlib's
      `directSum_isInternal_of_pairwise_commute` restricted to the nonzero joint eigenspaces), `eigen_all` (a joint
      eigenvector at the primes is an eigenvector of every `T n`, by `T_rec` and `T_mul`). With O2.2 every
      `CMWindow`/`CMStrip` theorem applies to Brandt rows, in particular `strip_tendsto`.
- [x] O3 `Bridge/BrandtProbe/Window.lean`: O3.1 `inverse_window` (Dirichlet inversion is local below `N`);
      O3.2 `inverse_window_bound_poly` (polynomial bound on a Dirichlet inverse, exponent `k + 2 + t` with
      `C/m < 2^t`). Proved 2026-10-24 (Sonnet), standard axioms. The first O3.2 statement (`n^{k+2}`, constant free)
      was false; the Sonnet pass gave the counterexample `a = δ₁ + Cδ₂`, `a'(2^j) = (−C)^j`, and the statement was
      replaced by the true one.
- [x] O4 `Bridge/BrandtProbe/Dual.lean`: O4.1 `row_coeff_bound`; O4.2 `row_mellin_eq_completed` (the split Mellin
      integral per row, from `ThetaAux.mellin_theta_split`). Proved 2026-10-24 (Sonnet), standard axioms.

**Track O, after the Sage result (`research/sage_2026-10-24/brandt_rows/RESULTS.md`).**
- [x] O5.1–O5.4 `Bridge/BrandtProbe/ForwardZeros.lean` (proved 2026-10-24 night, Sonnet, standard axioms; L(η) is entire
      for nonprincipal η, `LFunction_entire_nonprincipal`, so no side conditions at 1, 2): limits of forward-level zeros
      are zeros of `L(η)`; every zero of `L(η)` in `Re s > ½` is lit by level zeros; `L(η)` zero-free on `Re s > θ` iff
      the forward levels are eventually zero-free on compacts of `Re s > θ` (θ ≥ ½). With these, the chain's open input
      is exactly the finite-level forward statement, in Lean.
- [D] O5 **reframed (Tom, 2026-10-24 night): no inverse object is needed.** With the dual vanishing on the window the
      level's completed function is the forward smoothed sum up to `e^{−c√p}`, so the target is a zero-free region for
      the forward `𝒮_p` within the front, uniform in `p` (`hzf`), from positivity (`w_f ≥ 0`, one root number, `θ_S^c`
      decaying at both ends). Sage test running (`forward_zeros/`). The earlier reading follows for the record:
      **The Sage of §7.5 says the character-twist rows alone give no inverse object**
      (the inverse sum is the signal itself); `J` needs a Möbius-weighted dual variable, the Brandt analogue of OpenAI's
      free rows `u`, i.e. the Grassmann/Ward weighting (bit 5) over a second row family. Design decision for Tom: which
      second family (the Hecke orbit of the CM vector under `T n` for `n` in a window? the class-group translates at a
      second order `O_c'`? the Grassmann product over primes `ℓ ≤ P` applied to the row vectors, `∏(1 − T ℓ ℓ^{−s})`,
      which is the operator `1/𝔅_P` and on the photon line the Ward product?). Until then `brandt_low_bound` stays a
      named input and O6 cannot be decomposed.
- [x] **Level fields added (Tom, 2026-10-24 night)** to `BrandtTower` in both trees: `level_prime`, `T_level_sq`,
      `T_level_comm`, `T_level_mul`, `photon_level`; `DualRow.dual_bound` added. Everything rebuilt.
- [x] O0.5–O0.8 `Bridge/BrandtProbe/LevelFull.lean` (proved 2026-10-24 night, Sonnet, standard axioms): the involution
      preserves the Eichler norm; Deligne at every `n ≥ 1` (`cusp_bound_full`); the photon eigenvalue at every `n` in
      `[0, σ₁(n)]`; `pairing_bound_full`; `exists_cusp_spectral_data_full`, `exists_level_full`. Reusable:
      `exists_level_decomp` (`n = p^k m`), `Op_mapsTo_K_pos`, `eigen_all_full`.
- [x] O2.3, O5.5 `Bridge/BrandtProbe/StripRow.lean` (proved 2026-10-24 night, Sonnet; **standard axioms end to end** once
      O0.8 landed): `normFiberCoeff_zero`; the principal row of a row family for nonprincipal
      η is a `CMStrip.StripLevel η` (`exists_stripLevel_principal`); **over a family of Brandt levels, `L(η)` is zero-free
      on `Re s > θ` iff the forward Brandt levels are eventually zero-free on compacts of `Re s > θ`**
      (`brandt_rows_zeroFree_iff`): the chain's open input, on the thesis's own object, in Lean.
- [S] O6 `brandt_high_bound`: window (O3) + tail of the Gaussian kernel beyond `N` + `strip_tendsto` (O2.2) + OpenAI's
      `fixed_high_bound` mechanism through `β`. Decompose once O5 fixes `J`.
- [x] O7 **closed negative** (`brandt_lp`, §7.12.12: θ = 1 under Deshouillers–Iwaniec; the dimension wall `(1+s)/2`; the window and the dual exclude each other; `brandt_low_bound`'s sorry is RH-strength). Original: [T] O7 `RowSieve`: the spectral large sieve for weight-2 level-`p` forms in Brandt normalization
      (Deshouillers–Iwaniec). Not in Mathlib. Two routes: (a) formalize the theorem (large); (b) a per-level exact
      certificate (the sieve constant at fixed `p` is the top eigenvalue of a finite Gram matrix: Sage certificate +
      `norm_num`/interval arithmetic in Lean, as the thesis did for Ramanujan at 167). [D] which route.
- [D] O8 a `BrandtTower` term: the supersingular module at `p` (FLT's `SSLevelDatum`, Lean 4.33 in
      `thesis_final/16_riemann_hypothesis/lean_flt_base/`), or the explicit matrices at one level from Sage with
      `decide`-checked Hecke relations (`B167` has only `T₂`; all `T n` up to the window are needed).

**Track C (clean toolchain).**
- [x] C1 `brandt_bridge/BrandtBridge/BrandtTower.lean`: verbatim port (`import Mathlib`); built 2026-10-24 (8,926 jobs),
      every theorem on standard axioms, no sorry. The Brandt chain's tower now stands without OpenAI's tree.
- [x] C2 (2026-10-24, Sonnet, no sorry, standard axioms: `Target.lean`, `Theta.lean` = the whole `ThetaAux` section
      with `mellin_theta_split`, `BrandtProbe.lean` with the row family, sieve, dual, clauses, O1.3–4 and O4) port
      `BrandtProbe` with an abstract target: replace OpenAI's `Character`/`signal`/`beta` by a structure
      `Target` (a Dirichlet series with coefficients, its `LSeries`, a zero supremum) so the row family, sieve and
      clauses are stated against Mathlib's `LSeries`/`riemannZeta`/`DirichletCharacter.LFunction`.
- [x] C3 **reframed to the forward route, done** (2026-10-24 night, two Sonnets; `lake build` 8,936 jobs, no sorry,
      standard axioms). C3b's abstract target needs five fields only: Mathlib's `WeakFEPair`, `IsStrongFEPair` (replaces
      nonprincipality), `theta_eq` (`6⁻¹·pair.f τ = Σ a n e^{−πnτ}`), `L`, `L_eq` (`L = π^s Γ(s)⁻¹ Λ(s)/6` on `Re s > 0`).
      For a Brandt level that is not an OpenAI η someone must supply the strong pair with that `f`. Original wording: C3a **done** (Hurwitz ported; generic `ne_zero_of_locally_zeroFree_limit` for any `L` with `L 2 ≠ 0`;
      `riemannHypothesis_of_zeta_ne_zero` reproved from Mathlib's `riemannZeta_one_sub`, no OpenAI dependency); C3b the strip-level layer against an abstract `StripTarget` built on Mathlib's
      `StrongFEPair` (the only η-facts `strip_tendsto` uses are the coefficient sequence, the L-function, the theta pair
      and nonprincipality), with `strip_tendsto` as the goal. The S1/S2 port is not needed on the forward route.
      **Scope note:** the strip levels need η of order ≥ 3, so the Brandt forward route proves zero-freeness for the cubic
      `L(η)`, not for ζ; ζ's forward route is the photon-renormalized levels (`photonLevels_strip_zeroFree_iff`), same
      shape of open input.
- [x] C4 (2026-10-24 night, Sonnet, no sorry): `Level.lean` (OpenAI's `CMWindow.Level` fields), `Spectral.lean`,
      `LevelFull.lean`, `Window.lean` ported; `lake build` 8,933 jobs, standard axioms.
- [x] O5.6 `Bridge/BrandtProbe/HermiteBiehler.lean` (standard axioms) **but vacuous below 1** (correction 2026-10-24 late:
      `‖Λ_D‖ = ‖Λ_S‖` on `Re s = 1`; reflection across θ is equivalent to the zero statement). Not a mechanism.
- [x] O5.7 Sage `hb_region/` done: HB is data, not a mechanism (ratio = 1 on the level's line; reflected pair ⟺ zero
      location). The inside-front ratio is `(p/108)^{1−σ}` times the `L(η)` ratio. **The real open item: a theorem about all levels at once, from their shared
      structure, excluding zeros right of θ inside the front without using L(η).** No candidate yet.
- [x] C6 (2026-10-24 night, Sonnet, no sorry; `lake build` 8,939 jobs): `ForwardZeros`, `StripRow` and `HermiteBiehler` on
      the clean toolchain against `StripTarget` (extra hypotheses: `T.L 2 ≠ 0`, principal row photon-free; `T.a 0 = 0`
      proved from the strong pair). **The clean forward route is complete modulo the same open input:** Brandt tower →
      rows → strip level → `strip_tendsto` → Hurwitz → `brandt_rows_zeroFree_iff`, and `L_ne_zero_of_HB`, all Mathlib only.
- [ ] C5 `JacobiTower.jacobi_throat` and `ArchimedeanJoin` ported (Mathlib has the digamma and Γ facts used).

**Track K (the conserved index, 2026-10-24 night; §7.12.6).**
- [x] K1 Sage `pontryagin_index/` (2026-10-24, done): κ as RH predicts on every span (ζ 1, η 0, ζ_H 1), 60-digit confirmed;
      pencil inertia `(H − 1, 0, 1)` at four levels; **the pencil-Gram comparison (F) shows no correspondence** (§7.12.6).
- [ ] K2 Lean, **not justified by K1 as it stands**; only if a different level vector (K3) reproduces the form: `Q_ζ` on a window span as the pencil-Gram matrix of level vectors,
      stated as the single named input; `κ ≤ 1` from `WilsonPencil` + Sylvester (finite linear algebra, provable);
      `RiemannHypothesis` from `κ = 1 on all windows` (Weil's criterion in Pontryagin form; the direction "κ ≤ 1 ⇒ no
      off-line pair" needs the rank-2 indefinite lemma, elementary).
- [~] K3 the weight-aspect form **closed negative** (Sage `weight_aspect/`, §7.12.10: the pencil is the Eichler–Selberg
      weight kernel exactly, weight 1 is not in it, no combination over k ≥ 2 gives `arch108`, golden levels no better than
      controls) **but reopened in the dual-side form** (correction, §7.12.10): the η level's own function has L(η)'s zero
      density (conductor `p/N = 108`), the dual's vanishing window supplying `−log N`. Running: `level_explicit/` (the
      level's own explicit formula with `comb_D`; the Gram with the dual component). K2 reopens if (E) shows a correspondence.

**Track L (the dual side in Lean, 2026-10-24 ~21:50; Tom: "integrate and test in Lean").**
- [x] L1 `BrandtProbe/DualConductor.lean` (Sonnet, ~3 min; no sorry, standard axioms, compiled by the parent):
      `theta_dual_fricke`, `completed_swap`/`completed_swap_gen`, `completed_dual_eq_LSeries` (Re s < −½), `F_eq_dual_LSeries`,
      `LSeries_dual_factor`, **`F_eq_conductor_form`** (the factor `((q/N₀)/4π²)^{1−s}`: the conductor is `q/N₀`),
      `gamma_pair_shift`, `window_le_N₀`. The open item named in the docstring only: the properties of `1 + R(2−s)`.
- [x] L2 `ScatteringChannel.lean` (Sonnet, ~2 min; no sorry, standard axioms): W1's `δ_p^±` as definition, `Dscat_ge`,
      **`delta_residual_le`** (`|δ_p^± + log p/π| ≤ 3 log p/(π√p)`, p ≥ 4), `delta_tendsto`, sum and difference channels.
- [ ] L3 the explicit formula for a non-self-dual Fricke pair as a Lean statement over the level's zeros (residue theorem on
      `Λ_S`, `Λ_S'/Λ_S` on both half-planes via `completed_swap`), `comb_D = log N₀·ĥ(0)/2π + comb_D^{rem}`; then the named
      input `comb_D^{rem} = Γ-correction + comb_η(1−s)` (measured to 1e−9; not a theorem). Fix or scope the `0 ≤ β`
      hypothesis of `TowerProbe.visible_zero_le` (the level has zeros at Re s ≈ −8).
- [ ] **L3 proper (Tom, 2026-10-24 ~23:50: "so build L3 the residue theorem in Lean"), launched in three parts.**
            **L3a done** (`Bridge/ArgumentPrinciple.lean`, Opus, 40 min of a 90-min budget; 524 lines, `import Mathlib` only; nine
      theorems, no sorry, standard axioms, compiled by the parent; commit `1baec33b0`). **The argument principle on a
      rectangle is in Lean.** `rectIntegral f z w` is Mathlib's four-edge boundary expression (so Mathlib's Cauchy theorems
      apply unchanged); `rectIntegral_inv_sub` (`∮ (s−ρ)⁻¹ = 2πi`, edge by edge with FTC for `log`, the two half-plane jumps
      giving πi each); `rectIntegral_mul_inv_sub` (`∮ h/(s−ρ) = 2πi·h(ρ)`, Cauchy off `{ρ}` applied to `dslope h ρ`);
      `finite_zeros_of_isCompact`, `finite_zeros_rect`; `exists_factor_of_finite_divisor` (the factorisation
      `f = ∏(s−u)^{order}·g`, `g` analytic zero-free, from Mathlib's `MeromorphicOn.extract_zeros_poles` plus the identity
      theorem); `rectIntegral_mul_logDeriv_of_factor` (`∮ h·logDeriv f = 2πi Σ_{ρᵢ ∈ R°} mᵢ h(ρᵢ)`, zeros outside R contributing
      0); **`rectIntegral_mul_logDeriv_entire`** and `two_pi_I_inv_mul_rectIntegral_mul_logDeriv_entire` (f entire, `∃ s, f s ≠ 0`,
      `f ≠ 0` on the boundary, h differentiable on the rectangle ⇒ the boundary integral is `2πi Σ_ρ analyticOrderNatAt f ρ ·
      h ρ` over the finite zero set in the rectangle). What Mathlib had: Cauchy–Goursat on rectangles, `dslope`, `logDeriv_*`,
      `MeromorphicOn.divisor` and `extract_zeros_poles`; what it lacked: any residue theorem or argument principle on a
      rectangle and `∮ (s−ρ)⁻¹` on a rectangle. Reusable: `rectIntegral_add/sum/const_mul/congr`.
            **L3b done** (`BrandtProbe/LevelExplicitEdges.lean`, Sonnet, 14 min; no sorry, standard axioms, compiled by the parent):
      `Lam_differentiable`, `Lam_analyticOnNhd`, `Lam_ne_zero_of_large_re` (for `Re s ≥ 7/2`, via `CMWindow.Level.LSeries_ne_zero`),
      `Lam_not_identically_zero`; **`logDeriv_Lam_right`** (`Re s > 9/2`: `log(√q/2π) + logDeriv Γ s − LSeries(vonMangoldtOf
      levelArith levelInv) s`); **`logDeriv_Lam_left_swap`** (for every `s`, no hypotheses: `logDeriv Λ_S s = −logDeriv Λ_D (2−s)`)
      and **`logDeriv_Lam_left`** (`Re s < −½`: `log(√q/2π) − log((q/N₀)/4π²) − logDeriv Γ(2−s) − logDeriv(1+R)(2−s)`, the `ψ(s)`
      terms cancelling; cross-checked against `completed_dual_eq_LSeries`); **`zeros_finite_in_rect`** (no hypotheses on the
      box; accumulation point + identity theorem); **`exists_rect_boundary_zero_free`** (a `T ∈ [T₀, T₀+1]` with `Λ_S ≠ 0` on
      `Im s = ±T`); `hEdge` and its integrability on zero-free horizontal segments. No size bound. **L3c done** (`BrandtProbe/LevelExplicit.lean`, Sonnet, 5 min; 14 theorems, no sorry, standard axioms, compiled by the
      parent; commit `6ba77d4c5`). **The finite-height explicit formula for the level is a Lean theorem:**
      `level_explicit_formula` (`2πi Σ_{ρ ∈ zerosIn} m_ρ h(ρ) = rectIntegral (h · logDeriv Λ_S)` over `[a, b] × [−T, T]`,
      boundary zero-free, h differentiable), `rectIntegral_Lam_edges` (the four edges with Lean-checked signs: bottom `+`,
      top `−`, right `+i∫`, left `−i∫`), **`level_explicit_formula_edges`** (`9/2 < b`: right edge `i∫ h(b+iy)[log(√q/2π) +
      logDeriv Γ − LSeries Λ_a] dy`, left edge `−i∫ h(a+iy)(−logDeriv Λ_D(2−(a+iy))) dy`, plus `hEdge(−T) − hEdge(T)`),
      `level_explicit_formula_edges_conductor` (left edge in the conductor form), the `_simple` forms; **the level's
      finite-height window form** `hPair Φ Ψ s := conj(Φ(conj((s−1)/i)))·Ψ((s−1)/i)` centred on `Re s = 1`,
      `Qlevel := (2πi)⁻¹ rectIntegral (hPair · logDeriv Λ_S)`, **`Qlevel_eq_zero_sum`** (`= Σ_{ρ} m_ρ conj(Φ(conj γ_ρ))Ψ(γ_ρ)`,
      the finite-level `Σ conj(φ̂(γ))ψ̂(γ)`), **`Qlevel_self_re_nonneg`** (zeros on the line ⇒ `Qlevel(Φ,Φ) ≥ 0`), `Qlevel_edges`.
      One explicit assumption kept, `hleft` (`Λ_S ≠ 0` on `Re s = a`; the right edge is automatic). `Λ_S` is not forced into
      `LevelZeroSum` (its zeros pair `s ↔ 2 − s`). **L3e** (Sonnet running, `LeftEdge.lean`): `‖R(w)‖ < 1` for `Re w` large ⇒
      `Λ_S ≠ 0` on `Re s ≤ A`, discharging `hleft`; the formula then needs only the zero-free horizontal `T` that
      `exists_rect_boundary_zero_free` supplies. **L3d** (Sonnet running, `PhotonLevelExplicit.lean`): the same for the
      symmetric photon levels `Ξ_k` centred at ½ (`sym`/`real_coeffs` give the `1 − s̄` pairing), built as a `LevelZeroSum` on a
      span, and **`visible_on_line_of_κ`**: κ ≤ 1 of the level's finite-height window form on a resolving span ⇒ every zero
            below the height is on the line — the per-level certificate, with its hypotheses named.
      **L3e done** (`BrandtProbe/LeftEdge.lean`, Sonnet, 4 min; 13 theorems, no sorry, standard axioms; commit `3448c999e`):
      `exists_first_D` (a first nonzero dual index exists, else Λ_S ≡ 0), `norm_R_le` (`‖R(w)‖ ≤ C·(N₀/(N₀+1))^{Re w − 3}`),
      `R_tendsto_zero`, `exists_R_lt_one`, **`Lam_ne_zero_of_small_re`** (`Λ_S ≠ 0` on `Re s ≤ Aleft L`, `Aleft ≤ −1`, from
      `Λ_S(s) = −(√q/2π)^{2−s}Γ(2−s) D(N₀) N₀^{−(2−s)}(1 + R(2−s))`), `hleft_of_le`, **`level_explicit_formula_edges_unconditional`**
      and **`exists_level_explicit_formula`**: for `a ≤ Aleft`, `b > 9/2`, every `T₀ ≥ 0` has a `T ∈ [T₀, T₀+1]` with the
      finite-height explicit formula for every differentiable `h`. **The level's explicit formula has no remaining
      assumption.**
      **L3d done** (`Bridge/PhotonLevelExplicit.lean`, Sonnet, 4.5 min; 12 theorems, no sorry, standard axioms; commit
      `c710d6e54`): `evAt`, `hPairHalf` centred at ½ with **`hPairHalf_partner`** (`= conj(evAt Φ (1−s̄))·evAt Ψ s`, exactly
      `LevelZeroSum.explicit`'s term), `QΞ`, `zerosΞ`, **`QΞ_eq_zero_sum`**, `QΞ_self_re_nonneg`; `comb`, `evLin`, `QΞV_eq_zero_sum`;
      **`levelZeroSumΞ … P hres : LevelZeroSum (T.Ξ k) T₀ (Fin m → ℂ)`** with `Q u v := QΞ(comb u, comb v) − conj(P u)·P v`,
      `vis := zerosΞ`, `tail := 0`, `ε := 0`; **`visible_on_line_of_κ`**, hypotheses exactly: `Ξ_k` entire and not identically
      zero, `a ≤ b`, `0 ≤ T₀`, `Ξ_k ≠ 0` on the rectangle's boundary, the span's `Φᵢ` entire, simple zeros in the rectangle,
      every zero with `|Im| < T₀` inside the strip `[a, b]` (`hstrip`), a ghost functional `P` with `{ev_ρ} ∪ {P}` linearly
      independent (`hres`), and `hκ`: the ghosted form `QΞ − P*P` has no negative plane; conclusion: every zero with `|Im| < T₀`
      has `Re = ½`. Two findings that changed the statement: (i) `LevelZeroSum` cannot encode "no pole" (its `resolves` field
      needs an independent pole functional), so the ghost `P` is explicit data and `hκ` is on the ghosted form — this is
      meaningful: PSD of `QΞ` on the span (RH for the visible zeros) gives the ghosted form exactly one negative square and
      no negative plane, while an off-line pair plus `P` gives a negative plane; (ii) the tower's `analytic` field already
      makes `Ξ_k` pole-free (route (ii), `hent`); the Sage `Ξ_p = ½[Λ_R(s) + Λ_R(1−s)]` has simple poles at 0 and 1, for which
      `s(s−1)Ξ` would add a rank-2 indefinite piece `h(0) + h(1)`, not formalised. **Per-level checkability (from
      `PHOTON_RESULTS.md`)**: `hbd`, `hsimple`, `hstrip` are checkable up to the front (`a = −½, b = 3/2, T₀ = 20` is the 16/16
      box at 50021); `hres` is a rank condition needing `m ≥ #zeros + 1`; `hκ` is a Gram-signature test on `QΞ − P*P`.
      **Build:** `OAI/Bridge/All.lean` (aggregator of every Bridge module, 970 imports; the first version put the module
      docstring before the imports and failed to parse, corrected) builds together with OpenAI's trunk: `lake build
      OAI.Bridge.All` (result in `scripts/build_all_aggregator_2026-10-24_night.log` after the correction).
- [x] L4 port L1–L2 to `brandt_bridge/` (Mathlib only). *(see below)*
- [x] L5 **the Π₁ structure in Lean (Tom, ~22:20: "so try it in Lean"; Sonnet, 2.5 min; no sorry, standard axioms, compiled by
      the parent; commit `2db91a448`).** `Bridge/PontryaginPencil.lean`: `pen ℓ u v = 4ℓ·ip u v − ip(Tℓu, Tℓv)` sesquilinear
      Hermitian (`pen_conj`, `pen_self_re`); `pen_cusp_nonneg` (from `cusp_norm_bound`, `d(ℓ) = 2`, `ip_self_re_eq`);
      `T_photon` (`Tℓ·𝟙 = (ℓ+1)𝟙`, needs `ℓ` prime); `pen_photon` (`(pen ℓ 𝟙 𝟙).re = −(ℓ−1)²·mass`), `pen_photon_neg`;
      `NegPlane`/`NegPlaneG`/`NoNegPlane`; **`pen_noNegPlane`** (the witness `(ip 𝟙 v, −ip 𝟙 u)` lands the plane in the cusp
      hyperplane); **`gram_noNegPlane`** (over any ℂ-module, with the necessary `f 0 0 = 0`: the agent found the statement
      false without it, `f ≡ −1`, `vec = 0`), `gram_noNegPlane_brandt`, `pen_gram_noNegPlane`; `matForm`,
      **`le_one_negEigen_of_noNegPlane`**, **`card_negEigen_le_one`** (a Hermitian matrix whose form has no negative plane has
      at most one negative eigenvalue; from `mulVec_eigenvectorBasis` and orthonormality). Original brief:
      the pencil form `pen ℓ u v = 4ℓ·ip u v − ip(Tℓu, Tℓv)` on the Brandt module; `pen_cusp_nonneg` (from `cusp_norm_bound`,
      Deligne), `pen_photon_neg` (`−(ℓ−1)²·mass`), **`pen_noNegPlane`** (no 2-dimensional subspace is negative definite: the
      module with the pencil form is a Pontryagin space with one negative square), and **`gram_noNegPlane`** (the Gram form
      of any finite family of vectors inherits it, so any pencil-Gram matrix has at most one negative eigenvalue). What is
      not claimed, stated in the docstring: that the window form of L(η) is such a Gram. The natural recipes are measured
      false (`pontryagin_index` F, `gram_dual`), and the bare existential "∃ vectors with this Gram" is equivalent to
      positive-semidefiniteness by Cholesky (any PSD matrix is a Gram matrix in any inner-product space of enough
            dimension; the Brandt module at level p has H ≈ p/12 ≥ the span dimension), so it would be a restatement of
      `WindowPositive`, not an input. The content, if any, is in a specific recipe; none has survived.
- [~] L6 **the pencil into the gaps (Tom, ~22:30: "shove it into our gaps and see").** Lean half done (Sonnet, ~5 min; no sorry,
      standard axioms, compiled by the parent): `Bridge/PencilGaps.lean`. **What the pencil/Eichler structure reaches, as
      theorems:** `windowPositive_of_eichlerGram` and `_pol` (the window form as an Eichler Gram, diagonal or polarised, ⇒
      `WindowPositive`), composed to `L_ne_zero_of_windows_of_eichlerGram` (a tower of levels `B N`, Gram at each level,
      `WeilCriterionOf` kept as hypothesis); `even/oddSectorPositive_of_eichlerGram` and `_pol`, composed to
      `riemannHypothesis_of_eichlerGram_sectors` (`WeilCriterion`, `ArchIntegrable` kept); `poleFreeForm_noNegPlane_of_pencilGram`
      and `pencilGram_card_negEigen_le_one` (any pencil-Gram matrix is Hermitian with ≤ 1 negative eigenvalue: κ ≤ 1 from
      Deligne, Gram as hypothesis); `cusp_hecke_contraction` (`‖(2√ℓ)⁻¹ Tℓ w‖ ≤ ‖w‖` on the cusp space), `brandtTower` as a
      `HilbertPolya.Tower` with `brandt_coefficient_bound`. **The honest finding, proved in Lean (`*_iff_exists_eichlerGram`,
      `exists_vec_ip_self`):** the diagonal Gram hypothesis is *equivalent* to the positivity it concludes (any nonnegative
      real is an Eichler square of a vector), so the diagonal theorems carry no information beyond `WindowPositive` /
      `EvenSectorPositive`; the polarised Gram (`weilOf (conv g h) = ip (v g) (v h)` for all pairs) is the non-vacuous form
      and nothing in the repo supplies such a `v` (the measured recipes fail, `gram_dual`). `LemmaA` is not instantiated: its
      bounded-vector clause holds for any vectors and its unitary bound is Eichler self-adjointness, so the contraction is
      not an input of it; its second clause (the limit equals OpenAI's signal) is about the zeros of L(η). The docstring
      table over all 28 open inputs: the pencil reaches `WindowPositive`, `EvenSectorPositive`, `OddSectorPositive` (as above)
      and `LemmaA` partially; the other 22 are growth, zero location, analytic continuation or Weil's theorem for the limit,
      which no finite-level positivity reaches. Opus gap sweep (`research/notes/2026-10-24_pencil_into_gaps.md`) running. Original brief: Sonnet: `Bridge/PencilGaps.lean`,
      for each open input the strongest true implication from the Eichler/pencil structure with the Gram hypothesis explicit
      (`windowPositive_of_eichlerGram` → `L_ne_zero_of_windows`; `even/oddSectorPositive_of_eichlerGram` →
      `riemannHypothesis_of_sectors`; `poleFreeForm_noNegPlane_of_pencilGram`; `cusp_hecke_contraction` toward `LemmaA`), and
      a docstring table over all 28 open inputs. Opus: `research/notes/2026-10-24_pencil_into_gaps.md`, per input what the
      Π₁ structure plus the dual-conductor identity gives, whether the remainder is a restatement, and the finite-level
      check that would decide it; ranked targets; specifically whether `κ(Q_level | windows below the front) ≤ 1` is
            `TowerZeros.visible_on_line` and provable from Π₁ + the explicit formula once L3 is in Lean.
- [ ] L7 **"look for a v" (Tom, ~22:45; Opus running, `research/sage_2026-10-24/find_v/`).** The polarised Gram `Q(g,h) =
      [v_g, v_h]` is a **Krein–Langer realisation**: `v_g = ĝ(A)e₀` for a generator `A` with `[e₀, e^{itA}e₀] = K(t)`, the
      pole-free Weil kernel on the window (stationary form of `Q`). Hilbert-space realisation ⟺ K positive-definite on the
      window (Weil); Π₁ realisation ⟺ K has one negative square (Krein–Langer; measured for ζ, `pontryagin_index`). The
      Brandt module with the pencil form is Π₁ (`PontryaginPencil`), its Fricke W is pencil-isometric and commutes with the
      Hecke flow, and the thesis already built the one-parameter group `U(t) = e^{−iS₂t}` of the Eichler-symmetrised Brandt
      Hamiltonian (`RHClose/BrandtUnitary.lean`, 2026-09-05, Tom: "I had hand delivered an operator that works"; `Ch 05`:
      `H = 3I − B₂` the hopping Laplacian). The test: (A) the matrix coefficient `⟨P_η, e^{itH_ℓ}P_η⟩` and log-weighted
      Hecke generators against `K_η` on the window (expected Plancherel-shaped, H-283); (B) the generator the window
      demands, fitted on the Hecke-orbit span `V_N` as a spectral measure with atoms initialised at L(η)'s zeros, and the
      decisive question **whether `A_fit` commutes with the Hecke operators / lies in the Hecke algebra on `V_N`**; (C) the
            Π₁ version for `K_{Z₀}` with the pencil metric (one negative atom = the photon?); (D) how W acts on `A_fit`.
- [x] L8 **Krein–Langer in Lean (Tom, ~22:55: "put it in Lean please"; Sonnet, 27 min; 45 declarations, no sorry, standard
      axioms, compiled by the parent in 22 s).** Proved: `ham ℓ`, `ham_selfAdjoint_ip`, `ham_photon`, `ham_cusp_bounds` (the
      mass gap at every level and prime, directly from the `ramanujan` field); `T_comm_prime` (every `T ℓ`, ℓ prime ∤ p,
      commutes with every `T n`, n > 0, by `Nat.recOnPosPrimePosCoprime` from `T_mul`, `T_rec`); `hamTower : HilbertPolya.Tower`,
      `flow ℓ t` its evolution, `flow_add`, `flow_zero`, `flow_comm_T`, `flow_comm_W` (via `Commute.exp_left`),
      `flow_coefficient_bound`; the transported `flowV` on `Fin H → ℂ`: `ip`-isometric, a group, commuting with `T n` and
      `W`, pencil-isometric at every ℓ′ > 0, and **`flowV_photon`: `e^{itH_ℓ}` fixes the photon** (the stationary phase);
      `W_sq`, `W_ip_isometry`, `W_pen_isometry`; **`kernelMat_stationary`** (semigroup law only), **`kernel_card_negEigen_le_one`**
      (any pencil-isometric family's kernel matrix has ≤ 1 negative eigenvalue; no group law needed, it is the pencil Gram
      of `U(tᵢ)e₀`), `kernel_posSemidef` (Eichler), and the four `brandtFlow_*` instantiations for the actual Brandt flow;
      `EichlerRealisation`, `PencilRealisation`, `windowPositive_of_eichlerRealisation`, `pencilRealisation_card_negEigen_le_one`,
      `eichlerRealisation_posSemidef`. Notes: `T 0` is unconstrained by the structure, so commutation statements carry
      `n > 0`; `NormedSpace.exp_add_of_commute` fails typeclass search on `E →L[ℂ] E`, worked around with
      `exp_add_of_commute_of_mem_ball`. The thesis's `BrandtUnitary` facts at 167 now hold at every level. Original brief: `Bridge/KreinLanger.lean`: the
      Hamiltonian `ham ℓ = (ℓ+1)·1 − T ℓ` (`ip`-self-adjoint; photon stationary `ham ℓ 𝟙 = 0`; cusp spectrum in
      `[(√ℓ−1)², (√ℓ+1)²]`, the mass gap at every level and prime, porting `BrandtUnitary`'s 167 facts); the flow `e^{it·ham}`
      as `HilbertPolya.Tower.evolution`, commuting with every `T n` and with `W = T p`; `W` `ip`-unitary and pencil-isometric;
      **`kernel_card_negEigen_le_one`**: the kernel matrix `[U(tᵢ)e₀, U(tⱼ)e₀]` of a pencil-isometric group is Hermitian with
      ≤ 1 negative eigenvalue (stationarity + `pencilGram_card_negEigen_le_one`), and `kernel_posSemidef` for the Eichler
      metric; `EichlerRealisation`/`PencilRealisation` of a window form and the theorems realisation ⇒ `WindowPositive`,
      realisation ⇒ κ ≤ 1 on every finite family of test functions. Not claimed: the converse (Krein–Langer's hard
            theorem) and the existence of a Hecke-built generator (under test, L7).
- [x] L6 (analysis half) **the gap sweep landed** (`research/notes/2026-10-24_pencil_into_gaps.md`, 412 lines). Findings: the
      pencil is Deligne at one prime read as a sign, so it bites only on "κ negative squares" statements; **Sylvester
      embedding: any Hermitian m×m matrix with ≤ 1 negative and ≤ H−1 positive eigenvalues is a `pen ℓ` Gram of Brandt
      vectors, so "X is a pencil Gram" ⟺ κ(X) ≤ 1 and every bare transfer restates its input** (sharpens L5's Cholesky
      remark); the pencil is local and blind to weight 1, so every analytic gap (OpenAI contract and splits, Ward, Tail*,
      PhotonWall, LemmaA, the LocallyZeroFree fields) keeps its input unchanged. **Where it works exactly, at one prime:**
      the pencil Gram of the ℓ-power Hecke orbit is the local Weil form with weight `4ℓ − λ² = 4ℓ sin²θ`, the photon as the
      pole; pole-paid positivity and κ = 0 on the Fricke-odd sector hold locally; all provable now (L9). **Data facts:**
      `TowerZeros.visible_on_line` is vacuous at every accessible level (visible height ≤ 1.39/1.62/1.76 at N = 46/185/463
      against the η level's lowest zero at height 2.821; the 5003 level has a zero at `0.500584 + 2.82093i`, just right of
      the line; the far-left zeros break its `strip` field); `SymmetricLevels.visible_on_line` **passes below the front**
      at 5003 and 20021 (off-line zeros only at 11.25 vs front 5.2, 15.70 vs 10.5). For the symmetric levels, `κ(Q_level |
      narrow windows) ≤ 1` is `visible_on_line` once L3 is in Lean (span separating the visible zeros, zeros above H small
      on it); for the non-self-dual η level it is not (off-line zeros at every finite p even under GRH). **Ranked targets:**
      (1) `SymmetricLevelTower.visible_on_line`, per level a finite statement: `offline_pair_negPlane` (finite Sylvester:
      an off-line pair forces a second negative square) then `visible_on_line_of_noNegPlane` against a named
      `LevelZeroSum` (L10); (2) the Weil sectors / `WindowPositive`: `pen_add_photon_nonneg`, `pen_frickeOdd_nonneg`,
      `pen_orbit_eq`, then the one untested parity-respecting recipe `FrickeParityGram` (L9; expected false for the W1
      reason); (3) the forward-route input via L3: `logDeriv_F_conductor` from `F_eq_conductor_form`, then L3 proper and the
      named remainder identity, which is **not RH-strength** (a statement about the dual coefficients beyond N₀ that holds
      in the limit from `strip_tendsto` and L(η)'s functional equation; F-type). Free items: `TailTheta` (dischargeable),
      `ArchIntegrable` (true for test functions), `LevelContinuation` (already closed for `photonLevels`). Cautions: the Lean
      `photonLevels` are lattice thetas, not `BrandtTower` terms, so `pen_*` does not apply to them as built; the cached
      5003/20021 photon data are the CM(−108) Brandt rows, not the Lean `photonLevels`.
- [x] L9 `Bridge/LocalWeil.lean` (Sonnet, 23 min; 10 theorems, no sorry, standard axioms, compiled by the parent; commit
      `6f1660d61`). **The local Weil correspondence, exact at every level p and prime ℓ ∤ p:** `pen_add_photon_nonneg`
      (pole-paid positivity: `0 ≤ pen(u,u) + (ℓ−1)²‖ip(𝟙,u)‖²/mass`, cross terms photon/cusp vanish), `pen_frickeOdd_nonneg`
      (`T p u = −u ⇒ ip(𝟙,u) = 0 ⇒ pen(u,u) ≥ 0`: the Fricke-odd sector has no ghost), `pen_photonFree_nonneg`, `pen_row_nonneg`
      and `pen_row_hecke_nonneg` (nonprincipal rows of a `RowFamily` and their Hecke images), the Hecke relation
      **`T_pow_mul_T_pow`** (`T(ℓ^j)T(ℓ^k) = Σ_{i≤min} ℓ^i T(ℓ^{j+k−2i})`, by induction from `T_rec`; `T_sq_eq`, all `T(ℓ^j)`
      commute), **`pen_orbit_eq`** (the pencil Gram of the ℓ-power Hecke orbit is the explicit local Weil form
      `Σ_i ℓ^i (3ℓ·ip(v, T(ℓ^{j+k−2i})v) − ip(v, T(ℓ²)T(ℓ^{j+k−2i})v))`; the sweep's constant `3ℓ` and index set verified,
      no correction needed), `orbitGram_posSemidef_of_photonFree` (the cusp space is T-stable: `ip_photon_orbit`), and
      `orbitGram_card_negEigen_le_one` for any v. **The recipe as a definition:** `OddWindowPositive`, `orbitVec`,
      `FrickeParityGram a' k F ℓ N` (a Fricke-odd row, a positive scalar, an orbit length with `ℓ^j < N`, coefficient maps
      left existential, and `weilOf (etaCoeff η) a' k (conv g h) = c·pen(orbitVec g, orbitVec h)` for odd window test
      functions), and **`oddSectorPositive_windows_of_frickeParityGram`** (the recipe ⇒ the odd-sector window form is ≥ 0,
      via `orbitVec_frickeOdd` and `pen_frickeOdd_nonneg`). Whether the recipe holds at 5003/20021 is a numerical question
      (transcendental arch integrals), not a `decide`; it has not been run.
- [x] L10 `Bridge/VisibleZeros.lean` (Sonnet, 22 min; 5 theorems, no sorry, standard axioms, compiled by the parent; commit
      `4de86cded`). **`offline_pair_negPlane`**: an off-line zero pair in a one-ghost form forces a second negative square
      (dual vectors for finitely many independent functionals on any ℂ-module, `exists_dual_vectors`, via
      `Submodule.exists_le_ker_of_lt_top`; the plane `x e₀ + y(e_a − e_b)` has `Q = −|x|² − 2|y|²`); `no_offline_of_noNegPlane`.
      **`LevelZeroSum`** (the shape of L3's output on a span), corrected by the agent in three places: the Weil term is
      `conj(ev(1 − s̄) u)·ev(s) v` (the first-draft `conj(ev s u) ev s v` is positive for every zero and cannot produce the
      rank-2 piece), a field `vis_complete` (every zero below H is listed; zeros simple), and **`tail_psd` replaced by a
      relative bound `tail ≤ ε·(Σ normSq(ev) + normSq(pole))`, `ε < 1`** — `tail_psd` made the theorem false (counterexample
      in the docstring: a positive-definite tail of size 10 swamps the off-line pair). **`visible_on_line_of_noNegPlane`**
      (`hpartner : Ξ s = 0 → Ξ(1 − s̄) = 0`, `Z : LevelZeroSum`, κ ≤ 1 ⇒ every zero below H has `Re s = ½`) and its tower form
      `visible_on_line_of_noNegPlane_tower` with `hpartner` from `zero_quadruple`, not using `T.visible_on_line`. **What L3
      must now deliver for a symmetric level on a span:** the explicit formula in that pairing form, simple visible zeros,
      completeness below H, and the tail bound with ε < 1 (a norm bound against the visible part, which is where the
      front enters).
- [x] L11 `Bridge/FreeItems.lean` (Sonnet, 31 min incl. a 26-min `lake build` of imports; no sorry, standard axioms, compiled
      by the parent). **Two open inputs of the wiring report discharged:** `archIntegrable_of_isTest : IsTest f → ArchIntegrable f`
      (the digamma bound was already in the tree, `Ostmann.sharp_digamma_strip`, giving `|archWeight r| ≤ (59 + |γ|) +
      log(|r|/2 + 2)`; the cosine transform of a test function is a Schwartz Fourier transform, decaying like `(1+|r|)⁻³`) and
      `archIntegrable_conv : IsTest g → ArchIntegrable (conv g g)`, exactly the `harch` hypothesis of `WeilParity`'s
      `weilPositive_of_sectors` / `riemannHypothesis_of_sectors`; `tailTheta_of_firstTail (FirstTail eps S) (67/100 ≤ θ) :
      TailTheta θ S` and `exists_sourceExclusions_tailTheta (2/3 < θ) (SourceExclusions S') : ∃ S ⊇ S', SourceExclusions S ∧
      TailTheta θ S`, discharging the `hS`, `hT` hypotheses of `ProbeOnly.contract_of_probe_bounds` (`TailTheta θ S` is not
      true of every S: it needs the primes of norm < 4 inside S; the chain's sets have them). And `logDeriv_F_conductor`
      exactly as stated (via `logDeriv_congr_nhds`, `logDeriv_const_mul`, `logDeriv_fun_mul`), the conductor term
            `−log((q/N₀)/4π²)` of the η level's own explicit formula. **Follow-up done: `Bridge/Discharged.lean`** (Sonnet, 2.5 min;
      10 theorems, no sorry, standard axioms, compiled by the parent; commit `001c1b3d8`): `weilPositive_of_sectors'
      (EvenSectorPositive) (OddSectorPositive) : WeilPositive`; `riemannHypothesis_of_sectors' (WeilCriterion) (Even) (Odd) :
      RiemannHypothesis`; `riemannHypothesis_of_eichlerGram_sectors'` (WeilCriterion + the two polarised Eichler Grams);
      `contract_of_probe_bounds' (2/3 < θ ≤ 1) (SourceExclusions S') (hp : ∀ S hS, S' ⊆ S → ProbeBoundsAt θ c S hS) :
      UniformCommonProbeAt θ c`, `zeta_ne_zero_of_probe_bounds'` (θ ≤ 41999/48000), **`beta_le_of_probe_bounds' : β ≤ θ`**, the
      `_exists'` forms, and the `FirstTail` forms at 67/100 ≤ θ. **The chain's open inputs after the discharge, as Lean states
      them:** RH side `WeilCriterion`, `EvenSectorPositive`, `OddSectorPositive` (or the two Gram identities); ζ side
      `ProbeBoundsAt θ c S hS` for all `SourceExclusions` sets containing a fixed `S'`. `ArchIntegrable` and `TailTheta` no
      longer appear on any chain.
- [x] L3 (prime side; Sonnet, 9 min; 12 theorems, no sorry, standard axioms, compiled by the parent; commit `df0607c93`):
      `BrandtProbe/LevelLogDeriv.lean`. `levelArith` (the level's coefficients as an `ArithmeticFunction`, `levelArith 1 = 6`
      derived), `levelInv` its Dirichlet inverse (Mathlib `dirichletInverse`), `LSeriesSummable_levelInverse` (any inverse
      converges absolutely for `Re s > 9/2`, via `inverse_window_bound_of_le`), `LSeries_mul_inverse`,
      `logDeriv_LSeries_eq_neg_vonMangoldtOf` (generic), **`logDeriv_F_eq_vonMangoldt`** (`logDeriv L.F s = −LSeries
      (vonMangoldtOf a a') s`, `Re s > 5/2` with the inverse's summability, unconditional for `Re s > 9/2`),
      `vonMangoldt_level_sub_eta_window` (`(Λ_a − Λ_η) n = 0` for `n < N`), **`logDeriv_F_eq_vonMangoldt_window`**
      (`logDeriv L.F s = −Σ_{n<N} Λ_η(n) n^{−s} − LSeries(Λ_a·1_{n≥N}) s`) and the difference form (sign: `logDeriv F + LSeries Λ_η
      = −LSeries (Λ_a − Λ_η)`; the brief had a plus, corrected by the agent); on the dual side the structural
      `logDeriv_LSeries_dual : logDeriv (LSeries D) w = −log N₀ + logDeriv (1 + R) w` (`Re w > 5/2`), the von Mangoldt form
      not stated because `1 + R` lives on the frequencies `log(n/N₀)` where `ArithmeticFunction` has no convolution. **So
      both prime sides of the level's own explicit formula are now Lean: right half-plane = the level's von Mangoldt
      series = `Λ_η` on the window; left half-plane = `−log((q/N₀)/4π²) − logDeriv Γ(2−s) − logDeriv Γ(s) − logDeriv(1+R)(2−s)`
      (`FreeItems`).** What remains for L3 proper: the residue theorem on `Λ_S` over a rectangle (not in Mathlib) joining
      them to the `LevelZeroSum` of L10, and the tail bound against the visible part.
- [x] L4 (Sonnet, 3 min): `brandt_bridge/BrandtBridge/{PontryaginPencil,DualConductor}.lean` ported against the clean
      `StripTarget`, every theorem, no sorry, standard axioms; root imports added by the parent; `lake build` 8,941 jobs
      (`new-physics` commit `5abe19458`). The clean forward route now carries the Π₁ structure and the dual conductor.
- [ ] wiring report re-run under zsh in the background (`lean/scripts/wiring_report_run_2026-10-24_night.log`) to confirm the
      status of every RH / ζ ≠ 0 / β ≤ θ theorem after tonight's seven new Bridge files.
- [x] L12 **the terminal assembly (Tom, 2026-10-25 ~01:20: "so update live proof and prove RH"; Sonnet, 2.5 min; 9
      declarations, no sorry, standard axioms, compiled by the parent; commit `89ab47f47`; in `All.lean`).** Done as specified,
      with one deviation: `QΞ`, `zerosΞ`, `visible_on_line_of_κ` take a `SymmetricLevelTower` (which already has
      `visible_on_line`), so the file restates them for a bare function `f` (`QΞf`, `zerosΞf`, `visible_on_line_of_κf`, equal to
      the originals by `rfl` when `T.Ξ k = f`); `PreTower` has every tower field but `visible_on_line`, plus `entire` (the
      `analytic` field gives differentiability only on `U`) and `nonzero`, and `PreTower.partner`; `0 ≤ H k` is not needed (a
      negative height makes the statement vacuous). **`riemannHypothesis_of_kappaOne (P : PreTower) (hκ : ∀ k, KappaOne P k) :
      RiemannHypothesis := riemannHypothesis_of_symmetricLevels (toTower_of_kappa P hκ)`.** No concrete `PreTower` exists in the
      tree (`symmetricLevelTower_exists` is the sorry; `photonLevels` are `PhotonLevel`s), so none was faked. Original brief: `Bridge/KappaRH.lean`:
      `PreTower` (a `SymmetricLevelTower` without its `visible_on_line` field, plus entire/nonzero), `KappaOne P k` (the exact
      hypotheses of `visible_on_line_of_κ` at height `H k`: boundary zero-free, simple zeros, zeros inside the strip, a
      resolving span with ghost functional, **no negative plane of the ghosted finite-height window form**),
      `visible_on_line_of_kappaOne`, `toTower_of_kappa`, and **`riemannHypothesis_of_kappaOne (P) (∀ k, KappaOne P k) : RiemannHypothesis`**
      through `SymmetricLevels.riemannHypothesis_of_symmetricLevels`. The statement in words: **RH follows from "at every
      level the level's own finite-height window form, ghost removed, has at most one negative square on a resolving span."**
      Not a new spine: it removes the `visible_on_line` field from the existing symmetric-level chain and replaces it by the
      finite κ condition that tonight's L3/L10 proved sufficient. Its two inputs are the `PreTower` data (the symmetrised
      renormalised photon levels; `symmetricLevelTower_exists` is the tree's sorry for it) and `KappaOne` at every level: per
      level a Gram-signature check, for all levels RH. **I cannot prove RH; this file states exactly what would.**
- [–] L7 the Sage search for `v` **stopped on Tom's word** (~23:00: "you're fucking around with Sage and pencils, we've done
      that, put it in Lean and test"); its Krein–Langer framing is carried by L8 in Lean.
- [ ] K2′ **the corrected Gram candidate (2026-10-24 ~22:05; Tom: "nothing to stitch and close").** `pontryagin_index` F used
      the Hecke orbit of `P_η` at frequency `log n`; `level_explicit` E added the dual orbit at `log n ≥ log N`, outside every
      window, so it was identically zero. `level_explicit` B shows the dual side enters the explicit formula at the
      frequencies `log(m/N₀)`, m > N₀, which ARE inside a window of support `(log N)/2` for `N₀ ≤ m ≤ N₀ e^{R}`. Test running
      (`research/sage_2026-10-24/gram_dual/`, cached data only): `v_g = Σ_{n<N} A_g(log n) n^{−1/2} B(n)P_η + σ Σ_{N₀≤m} A_g(log(m/N₀))
      (m/N₀)^{−1/2} B(m) W P_η`, its Eichler and pencil Grams against `Q_η` (and the photon version against `Q_{Z₀}`), with the
      wrong-frequency control. **Result (2026-10-24 20:00 EDT; `research/sage_2026-10-24/gram_dual/tables.md`, `RESULTS.md`; 31 s single-threaded on cached
data): negative, the Gram route is closed for the dual as well.** At p = 5003 and 20021, both spans, Eichler and pencil
(q = 2, 3) metrics: the distance of the bilinear Gram with the dual orbit at `log(m/N₀)` to `Q_η` is 0.88–1.00 (best fit at
σ ≈ 0.001, i.e. the dual part is fitted away), to `Arch_108` 0.98–1.00, while the direct part alone matches `−Comb_η` at
0.28–0.30 (Eichler) / 0.47–0.56 (pencil) exactly as `pontryagin_index` F did; the dual part is 100–900 times the norm of the
direct part and indefinite (inertias (3,0,3), (8,0,8), (10,0,6)); the frequency `log(m/N)` instead of `log(m/N₀)`, the
`P_η̄` variant and the `W P_η` variant agree; the wrong-frequency control reproduces `pontryagin_index` F (A = 0) and the
random-phase control is no worse than the true phases. The photon version against `Q_{Z₀}` behaves the same. The literal
(non-bilinear) Gram with a dual part is not computable from the cache (needs `G(m m')` for `m, m' ≥ 186`). So the
Fricke-dual orbit is the archimedean carrier in the level's *explicit formula* (as a log-derivative, §7.12.10) but not in
Gram form: no vectors in the Brandt module with the Eichler or pencil metric reproduce the window form's archimedean
term. K2 stays closed; the pencil Π₁ space and the window form's Π₁ structure share index and ghost and nothing else
measurable. **Agent's final report adds (RESULTS.md):** `W P_η = phase·P_η̄` exactly (phase 1 at 5003, ω at 20021) and
`⟪P_η, B(m)WP_η⟫ = D(m)` to 1.4e−14; the `A_ii` weights are supported on `|t| < log N`, not `(log N)/2`, so the brief's dual
range was a truncation (the full range `m < N₀N` was also run, cache-cut); one positive signal: in the bilinear forms the
dual orbit does carry a near-mirror direction (lowest eigenvector of the best-fit photon form has mirror cosine
0.98–0.99 against 0.84–0.88 for the control; for `P₀` 0.95–0.98 with the right sign) but with 3–10 negative directions and
`d` vs `Q_{Z₀}` 0.42–0.96; the true (non-bilinear) Gram with a dual part is computable from the cache only for Eichler at
5003 with `m ≤ 86` (0.822 / 0.870), and no pencil Gram with a dual part is computable without regenerating the Brandt
θ-data beyond NMAX; `pontryagin_index` F's literal distances span 0.43–1.00 (the 0.95–1.00 quoted above was the P₀/Peta
literal rows only). Two departures of the candidate from the explicit formula, flagged by the agent and being rerun:
the formula weights the dual by the log-derivative coefficients `c̃_D` with `(m/N₀)^{−3/2}` at centre ½, while the
candidate carried `D(m)` itself with `(m/N₀)^{−1/2}`. **Rerun with the log-derivative weights (`gram_dual/RESULTS.md` §F,
36 s): still negative.** Direct part now exactly `½Comb_η` (c_S = Λ_η on the window to 1.2e−15). P_η's exact `c̃_D` is not
computable from the cache (the expansion by number of factors `m/m₀` does not converge: order sums reach 10⁷²); the
one-factor term, two orders, and a binned all-orders sum were run. Where computable, `d(Q_η)` = 0.983–1.000 at σ = ±1 and
0.858–0.994 at the best σ, at most 0.041 below the direct part alone; `d(Arch_108) ≥ 0.957`; mirror cosine of the
best-fit lowest eigenvector 0.04–0.24. For `P₀` against `Q_{Z₀}` (exact): best d 0.435–0.836, the dual moving it ≤ 0.03,
3–10 negative directions. For the photon (exact): best d 0.770 / 0.380 / 0.931 / 0.879 (thesis 5003 / thesis 20021 /
cosine 5003 / cosine 20021) at large σ (−30 to −1000); the thesis-20021 fit is the only case anywhere with a single
negative direction, (5, 0, 1), mirror cosine 0.995, `d(−Pole) = 0.162`, and still `d = 0.38` from `Q_{Z₀}`. Verdict
unchanged: the dual orbit, with either weighting, is not the archimedean carrier in Gram form.

**Not on the list, on purpose:** the ½ chain's leaves, `WindowBound`, the tower-existence sorries (RH restated; §7.3).

### 7.11 If RH were true: how the pieces fit (Tom's question, 2026-10-24 late)

Assume RH, for ζ and for the cubic `L(η)`. Then every open input written today is true at once, and the pieces read as one
object seen from different sides. The object is the family of Brandt levels with its CM rows: at level `p` the Hecke
matrices on the supersingular cells, the Eichler metric, the photon line, the η-twisted CM vector, its Fricke dual, and
the Γ-factor of the Mellin side.

* **The photon line carries ζ.** Per prime the Eisenstein factor of the Brandt pencil is the local factor of `ζ(s)ζ(s−1)`
  (exact); over all primes the photon line of the Hecke operator series is `ζ(s)ζ(s−1)` on `Re s > 2` (proved); the Ward
  counterterm, equivalently the photon renormalization of the levels, turns the pole at 1 into a zero (proved) and the
  renormalized tower lands on `L(η₀) = ζ·L(χ₋₃)` (proved). Under RH the Ward-renormalized Grassmann product converges to
  `1/ζ` locally uniformly on `Re s > ½` (Corner: this is equivalent to RH), and the photon levels are eventually zero-free
  on every compact of the strip (`photonLevels_strip_zeroFree_iff`). The icosian ring is the same photon line over `ℚ(√5)`.
* **The cusp side carries the Hecke family.** Deligne (proved from Ramanujan at the primes, for every index, in the tower)
  puts every local cusp factor's zeros on the local circle; Gross–Waldspurger positivity makes the CM vector's spectral
  weights nonnegative with one root number (measured exactly at 167/197). Under RH for the weight-2 family, the full
  determinant over all primes `∏_f L(f,s)^{−1}` is zero-free right of the weight-2 line; this is GRH for the level's forms,
  a statement the Brandt chain does not need.
* **The CM row is `L(η)` on the window.** Deuring's window is exact (`G_η(n) = 6a_η(n)` for every `n < p/|D|`); the dual
  vanishes there; so the level's completed function is the forward smoothed sum up to `e^{−c√p}`, and `F_p → L(η)` locally
  uniformly on `Re s > ½` (proved). Under RH for `L(η)`: inside the front the level's zeros sit at `½ + iγ_η` (measured to
  1e−7), the forward levels are eventually zero-free on every compact right of ½ (`brandt_rows_zeroFree_iff`, proved as an
  equivalence), the reflected pair `|Λ_S(1 − s̄)|/|Λ_S(s)|` is dominated right of ½ inside the front (measured: the
  Phragmén–Lindelöf equivalence), and the non-self-dual Fricke pair is Hermite–Biehler across the level's own line
  (measured exactly: ratio 1 on `Re s = 1`, zeros left of it).
* **The Weil form on the window is nonnegative.** Under RH for `L(η)`, Weil's criterion gives `W_η(g ⋆ g̃) ≥ 0` for every
  test `g`; for `g` supported in `|u| < log N` the prime comb is the Brandt row's von Mangoldt coefficients exactly
  (`brandt_primeTerm_window`, proved), the archimedean side is `L(η)`'s Γ-factor whose weight is the Riemann–Siegel phase
  velocity (proved for ζ's factor), the far band is paid by the kernel beyond `τ₀` (proved), and the near band, which has
  no pole to pay it for a nonprincipal η, is positive because RH says so (measured: receipts 142, 210). The Lee–Yang
  partition has no odd part (`h ≡ 0`, proved) and the parity sectors are both positive (the two named inputs of
  `WeilParity`); the Grassmann/Möbius side is the Dirichlet inverse `a'` that enters the comb.
* **The archimedean place is one Γ-factor.** Its modulus is the throat measure, its phase the Riemann–Siegel θ, its
  log-derivative the Weil weight (proved); the dilation flow is unitary exactly on `Re s = ½` (proved); the Jacobi tower of
  the throat converges to the throat coefficient (open, classical). Under RH the smooth zero density `θ′/π` accounts for all
  zeros up to the bounded `S(T)`.
* **The collective of levels factors.** `∫ C_j(1 + 2ix) j^{y−1} dj = |Λ_b(½ + y + ix)|²` (proved); under RH no moment with
  `0 < y < ½` vanishes (equivalent to RH, proved as an equivalence).

**What RH would make true, and what it would not supply.** Every statement above that is marked "equivalent" or "measured"
becomes a theorem if RH holds; that is why they are all consistent with every measurement at three levels and why no
measurement today contradicted anything. What RH does *not* supply is a derivation of any one of them from the structure
that is uniform in the level: positivity and log-concavity of `θ_S^c` (holds at every level), the exact window, the exact
Fricke pair, Deligne at every index, the uniform coefficient bounds, the Eichler self-adjointness. The thesis's ledger
records the two theorems that block the naive routes: a finite spectrum cannot converge to Ξ, and the level tower's cusp
side is zero-free by construction with ζ sitting in the photon channel at every level. So, if RH is true, the proof is a
theorem about the *family* of levels at once, of this shape: a level-uniform inequality (a sieve, a positivity, a
Hermite–Biehler domination across `½`) for the forward object inside the front, proved from the uniform structure, and
transported to `L(η)` by the pinning and Hurwitz theorems that are already in place. Which inequality, and from which
uniform structure, is the open mathematics. Nothing in the tree decides it; nothing in the tree contradicts it.

**The stitch (Tom, 2026-10-24 late: "new math comes from stitching them together if they are all true at the same signal").**
The pieces now see the same signal exactly: the row's von Mangoldt coefficients are `L(η)`'s on the window
(`brandt_primeTerm_window`), the level is the forward sum up to `e^{−c√p}`, the cross pairings vanish. The free stitches are
the proved equivalences. A stitch that is not free must use two simultaneous truths to force a third, uniformly in the level.
Two candidates: (1) **the joint Weil window form over the row family** — the trivial row has the pole, the η rows have none,
the rows are coupled by character orthogonality: does the trivial row's pole pay the η rows' near-band deficit in the
joint form? Not a restatement, since the η form alone has no payer. **Measured (`research/sage_2026-10-24/joint_weil/
RESULTS.md`, N = 46, 185, 463, two bases, two band splits): no.** Exact inputs: the rows' von Mangoldt coefficients equal
`Λ_η` (η rows) and `Λ_{ζ_K}` plus the two local factors (trivial row) for every `n ≤ N`, first mismatch at `N + 1`; both
rows have conductor 108 and `Γ_ℂ` (Dokchitser residuals 1.6e−17, 3.6e−17; the η row is the weight-1 newform
`108.1.d.a = η(6z)η(18z)`); kernel `k₁₀₈(τ) = 2 Re ψ(½ + iτ) + log(108/4π²)`, root 0.678; explicit formula checked to
7e−12. (Correction to the brief: the sum of the three row forms is the Weil form of `ζ_H·P·R`, `H = ℚ(ω, ∛2)`,
`ζ_H = ζ_K·L(η)²`, one simple pole; it is not 3× the CM-cell-diagonal form, which is indefinite against it.) Results: every
full form is PSD (as RH says); the trivial row's pole grows like `√N` (9.7, 17.4, 25.5 on the span) but is **nearly orthogonal
to the η near-band deficit** (−0.010, −0.19, −0.18): adding the pole moves `λ_min` of the η near block from −0.0205 to
−0.0204, −0.387 to −0.351, −0.359 to −0.340. The joint near block is paid only at N = 46 on the 6-function span in the
collapsed split (and there the roles are reversed: the pole pays the trivial row's own comb near τ = 0 and the η rows cover
the trivial row's remaining deficit); at N = 185, 463 it is **unpayable by any multiple of the pole** (negative on directions
orthogonal to `M₀`), deficit −0.18, −0.45 (thesis span), −0.20, −0.69 (cosine span), growing with N; the far band's minimum
on the lowest directions is 3.5e−6, 3.7e−9, 9.8e−12 and supplies nothing there. **Reading: the full form stays positive only
through the far band; this is the thesis's ζ wall (proof.md 9010, "NO band split with separately-nonneg pieces can close
∀g") at degree 6.** Stitch (1) is closed as a negative, recorded. **Lean correction from the same run:** `WindowPositive`
applied `weilOf` to `conv g g`, whose support is twice `g`'s, so the comb reached `n < N²`; the statement now takes `g`
supported in `|u| < (log N)/2` (`brandt_primeTerm_window` and `L_ne_zero_of_windows` unaffected, re-proved). (2) Hermite–Biehler across
the level's line (exact, `|L(η, 2−s)| ≲ (p/4π²)^{σ−1}|L(η,s)|` inside the front) combined with the pinning of the zeros to
`½ + iγ`: by itself weaker than convexity; the question is whether it constrains the growth of the front in `p`.

### 7.12 The night of 2026-10-24, written in full (Tom: "update the live proof please don't compress")

This section is the uncompressed record of what was found between the evening synthesis (§7.5, §7.9) and the end of the
night, in the order it happened, with every number and every file. §8 carries the same items in register form; this is
the narrative, kept long on purpose so that a session starting cold does not have to rebuild it from transcripts again.

**7.12.1 Why the map was wrong, and the fix.** Tom: "how is this not in the live proof"; "you don't have the context."
Every version of this file up to commit `5534cc273` was generated from the Lean theorems that concluded RH or ζ ≠ 0 and
from their import graphs. That procedure records what succeeded. It does not record a route that was tried and refuted,
a numerical test and its number, a certificate that holds only on unproved inputs, or a correction made the next day.
Thirteen Bridge modules had never been named in the map because no RH-concluding theorem imported them. The Oct 19 gap
note (`thesis_final/16_riemann_hypothesis/OPENAI_QUASI_RH_GAP_2026-10-19.md`, 726 lines, §§1–4u) had been called "stale"
in §0 although it is the primary record of the Oct 19–20 Bridge work. The consequence, visible in the transcripts, is
that later sessions re-proposed routes already ruled out (the 31/36 lowering, the pentagonal amplification, the
Mellin–Parseval self-convolution, the HB domination of this evening). The fix is structural: §8 is the dated register
of negatives, tests, conditional certificates and corrections; §6 rule 6 requires every such item to be entered the day
it happens with a pointer to its record; §0 says to read §8 before proposing a route. The recovery of what had already
been lost was done by an Opus agent over the three Oct 19–24 session transcripts (`e2f0d14e` 20.9 MB, `73ff28ee` 41.7 MB,
`dd43365a` 27.1 MB): 230 dated items, 452 of Tom's messages verbatim, 34 items that existed only in transcripts, written
to `research/notes/2026-10-24_transcript_register_oct19-24.md` (769 lines). The present author's memory file
(`carry-the-work-one-tree`) now carries the rule as well.

**7.12.2 The thirteen modules, read in full.** `CMStripLevel` (460 lines) is the `StripLevel` structure itself: the theta
function `θ_a(t) = Σ a(n) e^{−2πnt/√q}`, the split Mellin completed function `Λ(s) = ∫_1^∞ θ_S t^{s−1} − ∫_1^∞ θ_D t^{1−s}`,
its entireness from the exponential decay of both thetas, the Fricke field `θ_S(1/y) = −y² θ_D(y)`, the normalised
evolution `F(s) = Λ(s)/((√q/2π)^s Γ(s))/c`, `F` analytic on `Re s > 0`, and `F = c⁻¹ · LSeries` for `Re s > 5/2`. It is
imported by `CMStrip` and `BrandtProbe`, so the whole forward route of §7.9 stands on it. Its scope note matters: for the
trivial character `D = S` on the window, the dual term carries `p^{1−σ}` and blows up on `σ < 1`, so the trivial-row
levels do not reach ζ; that is why ζ's forward route is the photon-renormalised tower. `DualCancel` (192) is finite
abelian-group algebra on the class group: a CM vector whose dual correlation `B(g) = Σ_x c̄(x) c(−(x+g))` is odd has
`Σ_x c(x) χ(x) = 0` for every real character χ, including the trivial one, so its main coefficient has no weight on ζ_K
or any real-character L-function; complex characters with `ψ² ≠ 1` cancel exactly (`B ≡ 0`, `S = |G| Σ ψ(g) R(g)`),
which is the cubic ring-class case measured exactly at p = 5003, 20021, 50021. Imported by `PhotonSector`. This is the
theorem behind the split between the L(η) route and the ζ route: ζ cannot come from a dual-cancelled CM vector and must
come from the photon. `PhotonTargetEta0` (578), `PhotonLevelBound` (224), `PhotonFrontAny` (171) are the ζ tower's front:
the `ℤ[ω]` lattice theta at `Q = 3` with `b(n) = r(n)/6` is a `PhotonTarget` whose L-function is OpenAI's
`L(η₀) = ζ·L(χ₋₃)` (`photonTarget_eta0_L`, via `Λ_b(s) = (1/6)(2/√3)^{−s} Λ_{η₀}(s)` from OpenAI's `h_feq`); the exact
identity `R(s) − L_b(s) = (Δ(s)/6 − λ^{−s}E(s) − λ^{s−2}E(2−s))/(X^s Γ(s))` gives the strong front
`‖R − L_b‖ ≤ ‖1/Γ‖·(window tail/6 + 2(q/Q)·K·e^{−√(q/Q)/X})` and `photon_zero_pinned`; `PhotonFrontAny` removes the scale
hypothesis `1 ≤ scale Q` (false for `Q = 3`, `scale 3 ≈ 0.28`) and pins every zero of a renormalised photon level to a zero
of OpenAI's `LFunction η₀`. Imported by `PrincipalPhoton`, `PhotonLevelCM`, `PhotonLevelSignal`, `ConnectPhoton`.
`LowContour` (360): OpenAI's local factor times `(1 − R)` is `residualClosed` in closed form; `coordR_bound_sharp` shows
their `R` bound `‖R‖ ≤ Q^{−211/200}` fails below `z.re = 27/80` at `x.re = 101/200` for any unimodular phase;
`residualClosed_low_bound` meets OpenAI's per-prime bound down to `z.re ≥ 7/40`; `unramifiedProduct_eq_mul` splits
OpenAI's product into residual times motive product on their region, and `unramifiedProduct_continues_low_z` continues it
to `Re z > 7/40` given the named Prop `MotiveContinuation` (Hecke's theorem for `L(λ̄η⁶, 6x + 6z − 4)`, not formalised).
Imported by `DescentBGlobal`, `HalfEuler`. `LowPhotonCauchy` (85): OpenAI's low Cauchy–Schwarz step with
`GramPhotonSplit.norm_inner_le_split` in place of Cauchy–Schwarz, `lowSeparatedIntegrand_photon_cauchy`, sorry-free (an
earlier line of this file said "1 sorry"; it had counted the word "sorry-free" in the docstring). Imported by
`LowPhotonBound`, `ProbeBraid`, `LowPhotonTime`. `DeBruijnLadder` (65): OpenAI's `zeta_nonzero` plus the functional
equation puts every nontrivial zero in `|Re ρ − ½| ≤ 3/8`, the input of the thesis's `LambdaWeld.lambda_le_of_zeros_near_line`
in the Lean 4.28 tree, and the ladder `θ ↦ (θ − ½)²/2` (7/8 ↦ 9/128, 5/6 ↦ 1/18, 3/4 ↦ 1/32, ½ ↦ 0). Imported by `HalfFill`.
`HalfLinesBeta` (49), `HalfLinesEuler` (404), `HalfLinesRows` (286), `HalfLinesSelected` (539): OpenAI's own bounds renamed
`_line` and re-proved on `Re x ≥ ½` with the margin carried by the tail `FirstTail`; `betaLine = max β (51/100)` for the
energy certificate, imported by the ~60 `HalfLinesEnergy` modules; the other three imported by `TupleBound`,
`SourceTransport`, `WGrowth`. No new mathematics; they scaffold the ½ chain whose 19 leaves were refuted (7.12.4).
`Constant232` (75, no header): OpenAI's `unramifiedClosed_open_region_bound` restated at `41999/48000` with constant
`232·Q^{−17/10}`; imported by nothing. **None of the thirteen contains the √5 / pentagonal / projection work.** In the
Bridge that strand is `FifthFrequency`, `Chirality`, `Boundary0874`, `GoldenEndpoint`, `GoldenPhase`, `FieldWall`, and the
golden ladder `TailEventually.TailGolden` / `PhotonLevelsRH.riemannHypothesis_of_photonLevels_golden` (box heights `φⁿ`
suffice by nesting: a bookkeeping use of φ).

**7.12.3 FieldWall, exactly.** The file imports only real arithmetic, `linarith` and `norm_num`. Its theorem
`theta_gain_wall`: hold OpenAI's low-side constraints fixed, the low bound `1 − z₀·h + b/12 + P + Pm ≤ σ₀`, the `M − 1`
penalty `(l_x + l_y − 1)/2 ≤ P`, the row-norm loss `(1 + 3ℓ − 2(l_x + l_y))/8 ≤ Pm`, with `l_y = l_x + b`,
`h = 1 + ℓ − l_x`; then for every `0 ≤ z₀ ≤ 1/6`, `σ₀ ≥ 1 − 5z₀/6`. ℚ(ζ₅) enters only through `z₀`: OpenAI's gain
`z₀ = 1/6` is the pole of `ζ_F(6z)` from the weight `q_a^{−6z}` of the sextic index, the 6 being the number of roots of
unity in ℚ(√−3); over a field with `n` roots of unity the same weight gives `z₀ = 1/n`; ℚ(ζ₅) has ten, so `golden_only`
is the wall at `z₀ = 1/10`: **11/12**. The table: ℚ(√−3) 6 roots 1/6 → 31/36; ℚ(ζ₈) 8 roots 1/8 → 43/48; ℚ(ζ₅) 10 roots
1/10 → 11/12; ℚ(ζ₁₂₀) (√2, √3, √5 together) 120 roots 1/120 → 143/144. So on OpenAI's probe the golden field alone is
strictly worse than the hexagonal one and combining fields drives the wall toward 1; the hexagonal field wins because
six is the smallest number of roots of unity carrying a cubic character. Its own caveat: the Gram cost `b/12`, the
penalty and the row-norm loss are sextic-derived and held fixed. **Then the register showed the file is stale** (7.12.4):
its penalty `(M − 1)/2` was retracted on 10-21 for `(M + ℓ − 1)/2`, so all four numbers are under-estimates. The ordering
by `z₀ = 1/n` survives (`theta_gain_wall` is monotone in `z₀`). Together with `FifthFrequency.gauss_fifth_frequency`
(the pentagonal step as amplification slope fails on `gcd(5, 6) = 1`) this is two independent kills of the pentagonal
idea *in OpenAI's shape*: as theta gain it loses on `1/10 < 1/6`, as amplification it loses on the residual sextic phase.
If the quasicrystal enters at all it must enter as a different object, not as residue symbols over ℚ(ζ₅).

**7.12.4 What the transcript register recovered (`research/notes/2026-10-24_transcript_register_oct19-24.md`).**
(i) **The 31/36 wall was retracted on 2026-10-21** and this file still carried it in three places until tonight. The
long-row penalty with active marks is `(M + ℓ − 1)/2`, not `(M − 1)/2`: `GeneralRowNorm.long_dual_breaks_row_norm` (once
`M + ℓ > 1` a dyad meeting every hypothesis has exponent at least `M + (M + ℓ − 1)`), and `thirtyone_design_penalty`
(the 31/36 design sits at 37/36). The low-side wall is **13/15**. The exact LP of OpenAI's full Part II system
(`full_lp.sage`, PPL, ℚ certificate) tops out at θ* ≈ 0.8749571 with every length free (gain 4.3·10⁻⁵ over 7/8),
≈ 0.8749755 with the slot kept at 1/6; so the landed 41999/48000 spends OpenAI's 49/440640 slack and is all that method
will ever give. `Ceiling`, `TeethFit`, `TeethContour`, `FieldWall` still carry the stale penalty and/or the marked loss
`(1 + ℓ − 2M)/8`; their walls 3/4, 29/40, 2455/3328, 31/36, 43/48, 11/12, 143/144 are under-estimates; the fix was
proposed 10-21 00:32 and never made; only `PhotonGainTest` imports them. (ii) **The ½ chain is dead as built**: the
generated chain `riemannHypothesis_half_motive` went 31 → 19 → 18 leaves; 17 are refuted in Lean (`HalfEulerWalls` with
explicit witnesses, e.g. `Q = 10⁴, A = −1, η = 0` gives `‖U − 1‖ ≥ 1/4` against a bound of ≈ 0.024; `MarginWalls` for the
nine source margins and two Gram powers) and the 18th is false by exact arithmetic; the cause is that the generator kept
OpenAI's fixed geometry (`17/48`, `499/4000`, `5747/12000`, `d = 13/16`) tuned to 41999/48000 ("I built the wrong
object"; the correct build is a per-θ re-solved geometry). Separately `principalSlot_add_one_eq`: `(1 − R)` cancels but
`B·R` survives, `|slot + 1| ≈ Q^{3 − 5 Re s}`, so OpenAI's slot replacement stops decaying below `Re s = 3/5`. (iii) Three
thesis axioms prove `False` (`GraphRH.deligne_bound`, `GramPoints.gramPoint_exists_unique`, `LeeYang.lee_yang_circle_theorem`),
so `riemann_hypothesis_via_gram` is vacuous; the exceptional Gram block is not a photon Gram (indefinite kernel). (iv) Never
run: the Davenport–Heilbronn controls proposed 10-20 16:34 and 10-22 22:30 (a function with off-line zeros to test whether
the light-up instrument detects them). (v) The register says the close-pair refinement of 10-20 20:36 has no verdict; it
does (7.12.5).

**7.12.5 The data Tom was pointing at: the collided pairs (`research/side_sessions/local_5eddc4d7…/prolate_gate127/PHOTON_RESULTS.md`
l.100–119, 2026-10-20).** The per-level certificate of the symmetric photon level `Ξ_p` counts sign changes on the line
against zeros in the box `[−½, 3/2] × [0.3, 20]` by the argument principle: p = 5003: 12 on the line, 16 in the box, 4
unaccounted; p = 20021: 14/16, 2 unaccounted; **p = 50021: 16/16, every zero identified** as a Ward zero of the local
factor E at 3 (1.14, 4.54, 6.85, 10.25, 12.56, 15.96, 18.33; predicted 1.16, 4.56, 6.88, 10.27, 12.60, 15.99, 18.32), of E at
2 (2.22, 6.75, 11.28, 15.81; predicted 2.27, 6.80, 11.33, 15.86), of L(χ₋₃) (8.03, 11.23, 15.67, 18.23) or of ζ (14.09).
The unaccounted zeros at the lower levels sit exactly at close pairs where a zero of E nearly coincides with a zero of L:
11.23/11.28 (0.05 apart) and 15.67/15.81 (0.14 apart). The refinement (line step 0.004 plus local argument-principle
boxes): at p = 5003 on t ∈ [11.0, 11.5] there are 2 zeros in the box and 0 on the line, so the pair L(χ₋₃) 11.25 / E₂
11.33 **has collided and sits off the line**, above that level's front at 5.2; at p = 20021 that pair is back on the line
(11.248, 11.332) while on t ∈ [15.5, 16.1] there are 3 zeros in the box and 1 on the line (16.008, E₃), so the pair
L(χ₋₃) 15.70 / E₂ 15.86 is off the line, above the front at 10.5; at p = 50021 both pairs are on the line. Reading: the
off-line zeros of finite levels are collided close pairs, a global L zero next to a local Ward zero, above the level's
front; as p grows the error shrinks and the pair separates back onto the line. By Hurwitz (`hurwitz_ne_zero_local`) a
level zero inside `Re s > ½` can leave the open half-plane only through the line or to infinite height; these pairs take
the first exit. This is the exact content of Tom's "zeros moving to ½" and of the Oct 21 observation that the levels
"can't fake a failure of the wall": collisions happen above the front where `hidden_zero_le` hides them, so the measured
flat wall is a faithful test of L(η₀) itself. What it is not: a mechanism. An off-line zero of L(η₀) would keep a level
zero next to it at every late level (pinning), so "every off-line level zero eventually exits" is equivalent to L(η₀)
zero-free right of ½.

**7.12.6 The one formulation in the record that is not a restatement: the conserved index κ = 1.** Found in the Oct 21
transcript (73ff28ee, 04:33–04:47Z); discussed, never built, never tested. Tom's words that night: "Its the photon.. it
perfectly colour balanced"; "yes like 2d navier stokes"; "You can't fold a prime number... but if you squeeze it's always
on the 1/2"; "yep down to its fiber". The formulation, written out. Weil's explicit formula for an L-function with
completed function Λ, for an even test function g with Fourier transform h: `Σ_ρ h(γ_ρ) = [pole terms] + arch(g) − comb(g)`,
where `comb(g) = 2 Σ_n Λ_L(n) n^{−1/2} A_g(log n)` and `arch(g) = (1/π) ∫ ĝ² k_L` with `k_L` the Γ-factor kernel. Define
the pole-free form `Q_L(g) := arch(g) − comb(g)`. For `g = φ ⋆ φ̃`, `h = |φ̂|²`, so under GRH for L the right-hand side is
`Σ_{γ real} |φ̂(γ)|² − [pole squares]`: a sum of positive squares minus, for ζ, the one square `|φ̂(i/2)|² + |φ̂(−i/2)|²`
of the pole (the pole is the zero at `γ = ±i/2` of the centred variable, entering with the opposite sign). Hence, as a
Hermitian form on any finite span of window test functions, `Q_ζ` has **at most one negative eigenvalue** (exactly one
once the span is rich enough), and the pole-free rows `Q_η`, `Q_η̄` have **none**. Conversely an off-line zero pair
`γ, γ̄` contributes `φ̂(γ)φ̂(γ̄)* + c.c.`, an indefinite rank-2 piece, which on a suitable span raises the count. So:
**RH ⟺ for every finite span of window test functions, `κ(Q_ζ | span) = 1`**, where κ is the number of negative
eigenvalues; and GRH for L(η) ⟺ `κ(Q_η | span) = 0`. This is Weil's criterion in Pontryagin-space form (the thesis's
"one ghost, pole-paid"; Pontryagin's theorem: a self-adjoint operator on Π_κ has at most κ pairs of non-real eigenvalues,
and the pole takes the one slot). Tom's reading: κ is an integer, so as the window grows it can change only where the form
on the span degenerates, "a zero-energy resonance"; the statement to prove is that κ = 1 is conserved, the way the
vanishing vortex-stretching term conserves enstrophy in 2D Navier–Stokes. The thesis measured the smallest positive
eigenvalue of such forms falling from 8·10⁻⁸ to 3·10⁻²⁴ as windows widened, never crossing; that fall is expected (test
functions whose transform nearly vanishes at every zero up to the window height exist), so the margins are not evidence
either way. **Why this is different from the four restatements of this evening** (window bound, level zero-freeness, HB
domination, pole payment). Those each restate the zero statement for the limit. κ is a property of a finite matrix, and
the Bridge already has a *finite-level, proved* Pontryagin space with the same ghost: `WilsonPencil` shows the Hecke
pencil metric on the Brandt module at a prime `q` is positive on the cusp space (Ramanujan, Deligne: `λ² ≤ 4q`) and
negative on the photon alone (`λ = q + 1 > 2√q`), inertia `(H − 1, 0, 1)`, with "photon = indefinite direction" proved,
not measured. A Gram matrix of vectors in a Pontryagin space Π₁ has at most one negative square (Sylvester). **Therefore:
if the pole-free Weil form `Q_ζ` restricted to a window span were the pencil-Gram matrix of vectors `v_g` in the
level's Brandt module, `κ(Q_ζ | span) ≤ 1` would follow at every window from Deligne, with no reference to the zeros.**
That would be a mechanism carrying a proved per-level fact (local RH at each prime, GraphRH) to a global invariant that
is RH, which is exactly the passage the Oct 20 hard look named as missing. The obstacle is known and is Tom's own W1
(bit 12, proof.md 25870): the level aspect carries the prime comb (the Brandt row supplies `Λ_η(n)` exactly on the window
by `Window.inverse_window` locality) but not the archimedean term; so `v_g` would need a weight/archimedean component,
which is where `Throat` (the measure `1/√cosh`, positive definite, spectral side `(2π)^{−3/2}|Γ(¼ + it/2)|²`) and
`JacobiTower` (`b_n = √(n(n − ½))`, exact to n ≤ 59) sit. The honest risk: the near-band negativity of the archimedean
kernel (the thesis's wall: `k(τ) < 0` on `(0, τ₀)`, `τ₀ = 6.2898`) must come out as the ghost's contribution in the Gram
picture, and nothing yet says it does. **The test launched tonight** (`research/sage_2026-10-24/pontryagin_index/`, Opus,
running): (A) the full spectrum and inertia of `Q_ζ` (pole removed) on the thesis (6-dim) and cosine (16-dim) spans at
N = 46, 185, 463, with the most negative eigenvector's overlap with the mirror mode; expected κ = 1; (B) the same for `Q_η`,
`Q_η̄`, `Q_η + Q_η̄`, expected 0; (C) `Q_ζ + Q_η + Q_η̄` (the ζ_H form, pole removed), expected 1; (D) stability of κ under
truncating the comb at the window (what the level supplies) versus n ≤ 20000, and κ along a growing nested basis; (E) the
pencil-metric inertia on `BrandtModule(p)` at q = 2, 3 for p = 167, 5003, 20021, expected `(H − 1, 0, 1)`; (F) the direct
Gram comparison: `v_g := Σ_{n<N} A_g(log n) n^{−1/2} B(n) P` with `P` the photon and with `P_η`, their pencil Gram against
`Q_ζ`, `Q_η` (relative Frobenius distance after scalar fit; inertia agreement). If (A)–(C) come out as expected the
Pontryagin form is consistent on real windows; if (F) shows any correspondence, the next step is a Lean statement
`Q_ζ = Gram_pencil(v)` on windows as the single named input, replacing the forward route's open input with one that a
finite-level theorem could discharge. If (F) shows nothing, this candidate joins §8 and the forward route's open input
stands as in §7.9.

**Result (landed 2026-10-24 ~18:45; `research/sage_2026-10-24/pontryagin_index/RESULTS.md`, `tables.md`; the two
`.npz` matrix caches over 2 MB are not committed, the scripts regenerate them in the runtimes listed there).**
(A) κ = 1 for `Q_ζ` and for `Q_{Z₀}` (the trivial Brandt row's form, `ζ_K·P·R` with the pole removed) at N = 46, 185, 463
on both spans; `λ₁(Q_{Z₀}) = −8.04, −16.85, −24.26` (thesis span), `−8.25, −17.09, −24.48` (cosine span); `λ₂` resolved
positive, smallest `+2.86·10⁻⁶`, confirmed at 60 digits. The negative eigenvector **is the mirror mode `cosh(w/2)`**
restricted to the window (cosine with its span projection 0.994–0.998 for `Z₀`, ≥ 0.9998 for ζ, ≈ 0.99 for ζ_H), and
`λ₁(Q_ζ)` equals minus the largest pole Rayleigh quotient to 0.1–0.2 %: on these short windows the ζ form is essentially
zero and the one negative square is exactly the pole. (B) κ = 0 for `Q_η`, `Q_η̄` (equal exactly) and their sum everywhere;
at 60 digits `Q_η` is positive definite on the cosine span at all three N, smallest eigenvalue `+2.08·10⁻¹⁵` at N = 463 where
float64 had left it at the noise floor. (C) κ = 1 for ζ_H at every level with `λ₂ ≥ 1.04`. (D, standard windows) truncating
the comb at `n < N` or extending it to 20000 changes nothing (differences 0 to 7·10⁻¹⁵: the test functions never reach
`n ≥ N`); on the nested cosine basis κ(m) = 1 (ζ, Z₀, ζ_H) or 0 (η) for every m = 1..16, never exceeding its RH value.
(D, doubled windows, support `|w| < log N` so the comb reaches `n < N²`) with the complete comb κ stays 1/1/0/1; with the
comb the level supplies (`n < N`) κ is 2–8, growing about one per two added cosines for ζ (1 1 2 2 … 8 8); a comb to 20000
that falls short of N² gives κ = 2–6. **So κ = 1 holds as the window grows exactly when the comb keeps up with the
window**: the level's window `N = p/|D|` is the right size for test functions of support `(log N)/2`, as `WeilWindow`
has it, and not for the doubled support. (E) the pencil metric `4q − T_q²` in the Eichler product has inertia
`(H − 1, 0, 1)` at every p and q = 2, 3, with H = 15, 418, 1669, 4169 at p = 167, 5003, 20021, 50021; the doubled 2×2 form
`(2H − 1, 0, 1)`; exact Sturm agrees at 167 and 5003 (at 20021 the exact attempt overflowed PARI's stack after 21 min 47 s
and a second attempt was stopped at 23 min; numeric only there and at 50021, margins 0.0436 and 0.0056). **(F) negative.**
The literal recipe `v_g = Σ_{n<N} A_g(log n) n^{−1/2} B(n) P`: the inertias agree only for structural reasons (the `P₀`
orbit carries the photon, giving `(M − 1, 0, 1)` like `Q_{Z₀}`; the `P_η` orbit lies in the cusp space, giving positive
definite like `Q_η`), the matrices are far apart (relative Frobenius distance after best scalar fit `d = 0.95–1.00` for
`P₀` vs `Q_{Z₀}`, `0.77–0.95` for `P_η` vs `Q_η`), and with `P` the all-ones vector the Gram is exactly rank one and is
not the pole (`cos(s, M₀) = 0.02–0.82`). The bilinear version (comb with `Λ(n)` replaced by `Pen(P, B(n)P)`) lands
nearest `−Comb_{Z₀}` (`d = 0.15–0.43`) but is indefinite with 2–9 negative directions. **Verdict: the level's Π₁ space and
the window form have the same index, one, and the same ghost (photon ↔ pole, both the single negative direction), but no
measured correspondence between them; the archimedean term is absent on the level side, which is W1 in numbers.** Track
K2 (a Lean Gram statement) is therefore not justified by K1; K3 (the archimedean component of the level vectors) is the
only part of the track that remains open, and it is the same obstacle the Weil-window and joint-form routes met. Caveats
from the run: windows fixed by low zeros (L ≤ 6.1, doubled ≤ 12.3); one or two ζ eigenvalues at N = 185, 463 stay below
the 60-digit floor (≈ 10⁻³⁸) and come out positive at the finer quadrature.

**7.12.7 The pentagonal rows in the joint Weil form (run finished; `research/sage_2026-10-24/pentagonal_rows/RESULTS.md`,
`tables.md`).** Inputs, all checked before use: (a) the golden pair `f₆`, the degree-2 orbit of `Newforms(167, 2)` with
`a₂` a root of `x² + x − 1`, `a₁₆₇ = −1`, used as `L(f, s + ½)` with `Γ_ℂ(s + ½)`, conductor 167, kernel
`2 Re ψ(1 + iτ) + log(167/4π²)` positive everywhere (`k(0) = +0.288`); Dokchitser residuals 2.9·10⁻¹⁷ and 2.6·10⁻¹⁷ with
`ε = −1` (0.63 and 1.28 with `ε = +1`); each embedding has one central zero, `L′(f, 1) = 0.8196…, 1.1167…` matching receipt
141, and 43 zeros in (0, 40]. (b) `ζ_{ℚ(√5)} = ζ·L(χ₅)`, conductor 5, `Γ_ℝ(s)²`, one pole, residual 5.4·10⁻²⁰. (c) the golden
census of receipt 141 (`thesis_final/11_qm_brandt_arithmetic/sage/141_independent_twisted_gas_census`; the
16_riemann_hypothesis receipt 141 is a different script): D = −15, −43, −120, −163, one per rung class φ, φ⁻¹, √5, 2; their
class groups are 2-torsion, so every character is a genus character and the rows are products of Dirichlet L-functions, 8
rows, 4 with poles; genus identities checked against reduced forms for n ≤ 1500; residuals ≤ 2.8·10⁻¹⁷. The explicit
formula with a Gaussian at σ = 0.25, 0.5, 1 against zeros to height 40 agrees for all 13 objects to 1.8·10⁻¹⁵; the base
numbers reproduce `joint_weil` exactly. Brandt pairings: at p = 5003 three of the four census D are split (no supersingular
CM points), only D = −120 is inert; computed at 5003 (D = −120), 5039 (the first prime above 5003 with all four inert),
20021 and 50021 (D = −15, −43); the window identity holds as `S_χ(n) = 2h·a_χ(n)` exactly up to the first integer ≥ p/|D|,
cross pairings vanish on the same window. **Results (split B at τ₀ = 6.2898, joint near-block minimum).** Thesis span,
N = 46 / 185 / 463: base +5.2·10⁻³ / −0.183 / −0.450; + (a) +0.0182 / +3.39 / +2.85; + (b) +5.3·10⁻⁴ / −0.294 / −0.496 (no
pole multiple pays it); + (c) +0.0485 / +8.96 / +11.31; all three +0.0606 / +11.55 / +15.53. Cosine span: base −4.3·10⁻⁸ /
−0.203 / −0.688; + (a) 0 / 0 / −4.1·10⁻⁵; + (b) −3·10⁻⁴ / −0.396 / −0.974; + (c) 0 / −1.9·10⁻⁷ (would need 1.08× the poles
present) / −3.0·10⁻⁵; all three 0 / −1.7·10⁻⁷ (1.05×) / −1.8·10⁻⁵. The N = 463 cosine residuals are negative on directions
orthogonal to `M₀`, so no multiple of the pole can pay them; they are stable when both quadratures are doubled; those
directions carry only 2.4·10⁻⁴ to 5.9·10⁻⁶ of their mass below τ₀, so against their near-band content they are O(1)
negative. In the thesis's hpay split (A) the cosine span is unpayable in every configuration at every N with 5–6 negative
directions. **The poles**: every pole is the same rank-one matrix `2M₀M₀ᵀ`; total pole available on the thesis span is 9.7 /
17.4 / 25.5 for the base, twice that with (b), 5× with (c), 6× with all three (up to 153 at N = 463); **the η deficit alone
is `2NearB_η = −0.0205 / −0.387 / −0.359` and with any number of poles it is still −0.0204 / −0.351 / −0.340: no pole
multiple pays it, at any N, on either span.** Pole-free blocks (η rows plus added rows, thesis span): with (a) +0.138 and
+0.031 at N = 185, 463; with (c) +6.6·10⁻³ and +1.9·10⁻³; all three +0.020 / +2.85 / +1.38; on η's most negative direction
the golden pair contributes +3.78 and +3.35 with no pole, (b) contributes −0.14 and −0.10 because its comb outweighs its
pole there. Caveats from the run: windows are short (L ≤ 6.14) and zeros below height 40 decide every number; "paid on
the thesis span" is a statement about 6 low-frequency functions; much of (a)'s contribution is its shifted Γ-kernel, not
Brandt arithmetic; (c)'s coefficients equal the Brandt CM rows only for n < p/|D|. **Verdict for the slice**: the
pentagonal objects enter the Weil form as more rows with their own positive blocks, not as a payer of the cubic rows'
near band; the icosian photon line makes things worse; Tom's "all true at the same signal" holds in the weak sense that
every row's Weil form is consistent with its own GRH on these spans, and fails in the strong sense that no row pays
another's deficit through a pole.

**7.12.8 The quasicrystal reading** is in bit 13 and `research/notes/2026-10-24_quasicrystal_strand.md`: two quasicrystals
in the thesis (the geometric E₈ → H₄ fold with the exact icosian unit `M_φ`, receipts 65, 214, 215; the arithmetic comma
set whose RH-equivalence is the open constant `C(S) = exp(o(k))`), never joined, neither linked to the Deuring window or
the Fricke dual, no Dyson or Meyer statement, the pentagonal-frustration prediction falsified in proof.md H-261, the 167
jitterbug retracted, no Lean. The working hypothesis of the evening (Deuring window as acceptance window, Fricke dual as
perpendicular side) is not in the thesis and was not asserted.

**7.12.10 The photon's sign, what it means, and the archimedean side (Tom, 2026-10-24 ~19:00: "so what do we do about the
archimedean side.. and are you sure the photon is negative.. so what does that mean"; then "write it down and test, fix
it, we've gone the Mellin").**

*The photon is negative, as a theorem.* On an eigenvector of `T_q` with eigenvalue λ the pencil metric is `4q − λ²`. The
photon has `λ = q + 1`, so its value is `4q − (q + 1)² = −(q − 1)²`, negative at every prime (−1 at q = 2, −4 at q = 3).
Every cusp eigenvalue has `λ² ≤ 4q` (Deligne), and equality would need `λ = 2√q`, impossible for q prime. So the
signature is `(H − 1, 0, 1)` exactly, with the photon the single negative direction, at every level and every prime: this
is `WilsonPencil` (`ramanujan_of_metric`, `photon_metric_indefinite`) and it is what `pontryagin_index` measured at 167,
5003, 20021, 50021.

*On the Weil side the same thing happens, and the run identified the direction.* The pole term of the explicit formula
is `ĝ(i/2) + ĝ(−i/2) = 2∫ g(u) cosh(u/2) du`, the rank-one form `2M₀M₀ᵀ` along `cosh(u/2)`. With the pole removed that
rank-one piece is the single negative square of `Q_ζ`; the measured negative eigenvector overlaps `cosh(w/2)` at ≥ 0.9998
and its eigenvalue equals minus the pole's Rayleigh quotient to 0.2 %. So in both objects the one negative square is the
counting direction: the Eisenstein eigenvalue `q + 1` counts the neighbours of a vertex (`σ₁(q)`), the pole counts the
integers (`Σ_n 1`).

*What it means.* Pontryagin's theorem: a self-adjoint operator on a space with κ negative squares has at most κ pairs of
non-real eigenvalues. With κ = 1 the pole, at `γ = ±i/2` in the centred variable, is that pair. RH is the statement that
nothing else uses the slot: κ stays exactly 1 on every window. For the cubic rows there is no pole, κ = 0, and GRH is
positive-definiteness outright, which is Weil's criterion. The analogy with the level is exact in form: Deligne is
"positive on the cusp space," RH is "positive off the pole." What is missing is a map between the two spaces that carries
the archimedean term; `pontryagin_index` (F) showed the obvious map does not.

*The archimedean side, concretely.* The kernel itself is not the difficulty: it is explicit (`k(τ) = Re ψ(¼ + iτ/2) − log π`
for ζ; `2 Re ψ(½ + iτ) + log(108/4π²)` for L(η) with `Γ_ℂ(s)` and conductor 108), sorry-free in the thesis's `ArchKernel`,
far band proved positive. The difficulty is that the level does not generate it: the Brandt row produces the prime comb
exactly on its window and nothing at the infinite place (W1, proof.md 25870: "a witness whose limit is W needs the
ARCHIMEDEAN place in the family — the weight aspect"). Three observations, the first two to be checked by the test:
(i) The level does carry a Γ factor. `Λ_S(s) = ∫_1^∞ θ_S t^{s−1} dt − …` has `Γ(s)(√p/2π)^s` built in by the Mellin
transform of `e^{−2πnt/√p}`; that is `Γ_ℂ(s) = 2(2π)^{−s}Γ(s)` up to a constant, the same archimedean factor as L(η)'s.
What differs is the conductor: `√p` in the level against `√108` in the limit. The excess `log(p/108)` enters the
explicit formula as `(log(p/108)/2π)·∫h`, extra zero density `(log p − log 108)/2π` per unit height; inside the front
the level's zeros are pinned to L(η)'s, so the extra zeros must sit above the front on the level's own line `Re s = 1`,
which is what the trivial row's dense zeros on `Re s = 1` and the η row's HB structure right of 1 look like. The level's
archimedean place is right in shape (Γ) and wrong in size (conductor). (ii) The weight aspect is where the infinite place
lives in a family, and the pencil is already the weight kernel: the Eichler–Selberg trace formula for `Tr T_n` on
`S_k(Γ₀(p))` weights its Hurwitz-class-number (elliptic) terms by polynomials `p_k(t, n)` whose generating function is
`Σ_{k≥2} p_k(t, n) x^{k−2} = 1/(1 − tx + nx²)`: the pencil polynomial of `WilsonPencil` with `t = λ, n = q`, and at
`x = q^{−s}` the local Euler factor of L(f, s). So the pencil metric at q is the trace formula's weight direction resolved
at one prime, its photon direction is the identity (volume) term, and the elliptic terms are Tom's CM points (Hurwitz
class numbers; cf. receipt 203 and `ClassNumberComb`). This is a concrete bridge from `WilsonPencil` to the (p, k) joint
limit of receipts 220/221, where the thesis found the pole and the archimedean term first appear. (iii) The row's own
Weil form at level p, `W_row(g) = Σ_f w_f W_{L(f)}(g)` with `w_f = |⟨P_η, f⟩|²` (Gross: central values `L(f × θ_η, 1)`,
nonnegative), differs from `W_η(g)` in exactly weight-aspect terms: the conductor `p` against `108` in the archimedean
term, `Γ_ℂ(s + ½)` against `Γ_ℂ(s)`, and at each prime the Euler factor `1 − a X + qX²` (weight 2) against `1 − a X + χ(q)X²`
(weight 1), so `Σ_f w_f Λ_f(q^m) ≠ Λ_η(q^m)` beyond m = 1 even though `Σ_f w_f a_f(n) = 6a_η(n)` on the window.

*The test launched (`research/sage_2026-10-24/weight_aspect/`, Opus, 2026-10-24 ~19:10; ~75 min budget).* (1) the identity
`Σ_k p_k(t, n) x^{k−2} = (1 − tx + nx²)^{−1}` verified symbolically, and the Eichler–Selberg formula checked against Sage's
`CuspForms(Γ₀(p), k)` traces for p = 11, 23, 167, k = 2, 4, 6, 8, n ≤ 20; (2) the η row's own Weil form `W_row` at p = 5003,
20021 from the Brandt spectral weights, compared term by term with `W_η` on both spans (arch difference, comb difference
prime by prime, κ of each and of the difference, whether `W_row − W_η ⪰ 0`); (3) the weight tower at p = 167 (and 23),
k = 2…12: `arch_k`, the identity-channel comb, and the best nonnegative combination over k reproducing `arch108`'s kernel
on the spans, with residual; (4) the joint limit: `‖W_row − W_η‖` on the spans as a function of p = 5003, 20021, 50021 and
whether `log(p/108)` is the dominant difference. Excluded on Tom's word: the Mellin–Parseval self-convolution route of
2026-10-23 ("we've gone the Mellin"; unconditional positivity, cannot see off-line zeros).

**Result (landed 2026-10-24 ~20:10; `research/sage_2026-10-24/weight_aspect/RESULTS.md`, 1.4 MB folder, committed).
The weight-aspect hypothesis fails, and Tom's golden-prime prediction fails with it.** (1) The identity holds exactly:
Sage verifies symbolically to k ≤ 60 that `Σ_{k≥2} p_k(t, n) x^{k−2} = 1/(1 − tx + nx²)`, so `WilsonPencil` (t = λ, n = 2) is
the generating function of the Eichler–Selberg elliptic weights, and the trace formula's elliptic range `t² < 4n` is
exactly the pencil metric's positive range; `p₁ ≡ 0`, so **weight 1 is not in the pencil**. Cohen's trace formula (stated
in RESULTS) matches Sage in 240/240 cells (p = 11, 23, 167; k = 2, 4, 6, 8; n ≤ 20). (2) The η row's own weight-2 form is not
`W_η`: at 5003 and 20021 `P_η` spreads over essentially all weight-2 eigenforms (`Σ w_f = S(1) = 6 = 3 cells × 2 units`);
`Λ_row(q^m) = (S(q^m) − q·S(q^{m−2})) q^{−m/2} log q` matches the eigenbasis sum to 1e−11, and against `Λ_η` it is off by
`q^{−1/2}` at primes and has `−log q` at prime squares where L(η) has 0 or ±2 log q (the `qX²` vs `χ(q)X²` mismatch).
`W_row/6 − W_η` is **positive definite** on both spans (min eigenvalue 1.86–2.31), κ = 0 for `W_row`, `W_η` and the
difference; the arch difference is `log(p/108)` times the L² Gram, every direction (not the rank-one `M₀M₀ᵀ` term
expected above), plus a positive shift from `Γ_ℂ(s + ½)` vs `Γ_ℂ(s)`. (3) Weight tower at p = 167 (the CM-row construction
was not carried to k > 2; the unweighted newform average and the Petersson average were used instead): raising k only
raises the arch term (kernel `2ψ(k/2) + log(p/4π²)`); the Petersson comb is the same for every k ≥ 4 (`−log q` at prime
squares, 0 at primes); the unweighted comb follows Serre's measure. **Fit of `arch108`** with nonnegative weights (pencil
weights `x^{k−2}` included, best x = 0): all weight on k = 2, residual 0.075–0.23, and the fit is positive definite while
`arch108` has a negative direction; signed fits reach ≈ 1e−3 only with alternating coefficients up to ≈ 200, which is
extrapolation in k to k = 1. **`arch108` is exactly the k = 1 kernel, which the pencil and the trace formula do not
contain.** (4) No termwise limit: `‖W_row/6 − W_η‖` grows with p (relative 1.07 → 1.53 → 1.98 on the thesis span at 5003,
20021, 50021); the conductor term is 86–94 % of it and equals the window length `log N` to within 0.007. **Tom's
prediction, verbatim, "golden primes will land on exactly the window, the others won't": fails.** Residuals lie on one
smooth curve in log p with golden and control levels interleaved (167: 0.1697 vs control 173: 0.1724); no level nears the
noise floor; the smallest residual anywhere is 0.041 (p = 67) against 0.042 at the control 71; this is structural, the arch
matrices depend on the level only through log p; full window-form fits sit at 0.20–0.61 for every level. Golden status:
none of the controls is golden; all ten golden levels have `x² + x − 1 | charpoly(T₂)`, but 251 fails the strict
2-dimensional-orbit test (its golden factor is squared inside a 4-dimensional orbit); the fit's weight is over k and sits
at k = 2 for every level, so it cannot concentrate on the golden pencil values 5.382 and 7.618; the golden block's share
of the k = 2 family is 2/d and leaves no trace. At the small golden levels (N = p/108 ≤ 4) there is no window: N ≤ 1 at
23, 107 and the controls 29, 71, 101, where the three CM cells are not even distinct and S(1) = 6 fails; at N = 2–4 both
combs are empty and the comparison sees only `log(p/108)·Gram` plus the Γ-shift. **Verdict: on the level side the
archimedean term is the weight-2, conductor-p factor `Γ_ℂ(s + ½)`, kernel `2 Re ψ(1 + iτ) + log(p/4π²)`. That is not
`arch108` (the weight-1 kernel), and going up in weight moves it further away. The archimedean place of L(η) is outside
the Brandt family at every weight; W1 stands, in numbers.** Track K3 closed negative; K2 stays unjustified.

**Correction (2026-10-24 ~20:45; Tom: "you sure … it not a mistake … the 1/L L work in OpenAI showed the identity").
The weight-aspect verdict compared the wrong object.** `W_row = Σ_f w_f W_{L(f)}` is the Gross-weighted sum of the
*individual* weight-2 forms' Weil forms, each self-dual with conductor p; its zeros are the union of the forms' zeros.
It is not the explicit formula of the level's own function `F_p = c⁻¹ Σ_f w_f L(f, ·)`, whose zeros inside the front
are L(η)'s. The evidence that the two differ is already in the tree, `forward_zeros` table T2: in the box
`0 < Re s < 2, 0 < Im s ≤ 40` the **trivial row** has 65 / 74 / 80 zeros against the smooth count 66.3 / 75.1 / 81.0 for
conductor p, while the **η row has 39 / 40 / 41 against 41.6 for conductor 108**, far below the conductor-p count. So
the η level's own function has L(η)'s zero density, not the level's. The reason is the Fricke dual: `Λ_S(s) = −Λ_D(2 − s)`
with `D ≠ S`, and for the η row D vanishes below N = p/108, so on the left half-plane the log-derivative of the dual
side begins at n = N and contributes `≈ −log N = −log(p/108)` to the archimedean side of the level's own explicit
formula, which cancels the conductor excess exactly: **the effective conductor of the η level is `p/N = |D| = 108`,
L(η)'s own.** (For the trivial row D = S, the dual does not vanish, and the conductor stays p, as its zero count shows.)
This is the identity Tom meant: the `log(p/108)` term that `weight_aspect` found "equal to the window length log N to
within 0.007" is not a mismatch but the quantity the dual side removes; it equals log N because N = p/108 by
construction. The archimedean place of L(η) is therefore on the level after all, supplied by the dual's vanishing
window (Tom's bit 4, Fricke/Krein; "where they vanish is the zeros"), not by the weight aspect. The weight-aspect
negative stands only for the family sum; K3 is **reopened** with the dual side as the archimedean component, and the
Gram question of §7.12.6 (F) is to be rerun with the dual component `Σ_{n≥N} A_g(log n) n^{−1/2} B(n) W P_η` in the
level vectors. **And this was already done, in both trees (Tom, ~20:55: "so did you not check the openai bridge
work, we did this"):** the thesis's W1 run of 2026-09-02 (proof.md §2026-09-02ll, l.26806–26845; instrument
`sage/277_witness_archimedean_sector.sage`, note `notes/W1_archimedean_witness_2026-09-02.md`) derived the level-p
Fricke scattering channels on `s = ½ + ir` in closed form, `δ_p^±(r) = (log p)/(2πD)·[±2√p(p−1)cos(r log p) − 2p(p −
cos(2r log p))]`, `D = p² − 2p cos(2r log p) + 1`, and measured `δ_p^± → −(log p)/π` uniformly with residual
`O(log p/√p)` (0.37 → 0.34 of `3 log p/(π√p)` across p = 101 … 2003; the Fricke SUM channel → `−2 log p/π` with residual
`O(log p/p)`, the DIFF channel → 0; δ_p 100 % negative on r ∈ [0.5, 60]): "the level-p Eisenstein scattering matrix's
correction to level 1's phase is entirely its own conductor divergence (a normalization artifact of raising the level);
stripped, the residual → 0 at rate log p/p." Theorem-grade there, "Lean-able as an algebraic lemma about Γ₀(p)'s
scattering matrix, RH-free." In the Bridge (2026-10-20): `PhotonRenorm` subtracts exactly the dual side,
`R(s) = F(s) + X^{2−2s}Γ(2−s)/Γ(s)·L_*(2−s)`, with the two `res·X^{1−s}/((s−1)Γ(s))` polar terms cancelling at ε = −1
(measured `|R − L_*| = 1.0·10⁻⁴, 1.9·10⁻⁸, 2.7·10⁻¹²`); `SymmetricLevels` states the limit as `g·(s−1)L(η₀)·E` with `g`
"analytic and zero-free (the Γ-factor and conductor normalization)"; `TowerProbe` writes the level's signal through
its explicit formula over the level's own zeros. So the dual side as the carrier of the conductor, and its removal
as the way to the target, were in hand on Sept 2 and Oct 20. The author did not connect them to the weight-aspect
result tonight; the `weight_aspect` agent even quoted W1's "−(log p)/π" in its own RESULTS and still concluded the
archimedean term was absent. Recorded as the failure it is. **And in the OpenAI-side Bridge work the identity is
explicit "with the L and the 1/L(n)" (Tom, ~21:00):** `PhotonLevelSignal.norm_F_sub_R_le` writes the dual correction as
`λ^{s−2} Λ_b(2−s)/(X^s Γ(s)) = λ^{s−2} X_Q^{s−1} L(η₀, s−1)/(X^s (s−1))` (weight-1 functional equation `Λ_b(2−s) =
Λ_b(s−1)`, `Γ(s) = (s−1)Γ(s−1)`): **the dual side is the target L itself at the reflected argument, times the conductor
power** `λ^{s−2} X_Q^{s−1} X^{−s} ∝ q^{1−s} Q^{s−3/2}` — the `p^{1−σ}` of `CMStripLevel`'s scope note, whose
log-derivative is the conductor term; `PhotonRenorm` subtracts exactly it; `Window.inverse_window` gives the
coefficients of `1/L(η)` (the "1/L(n)") exactly on the window from the row, and `WeilWindow.vonMangoldtOf` the von
Mangoldt function likewise; `HalfConnect.SignalTower.signalShift_tendsto` carries the levels' `1/R_k` to OpenAI's `1/L(η)`
on `Re s = 3` with the signals. For the η row the same correction is `λ^{s−2} Λ_D(2−s)/(X^s Γ(s))` with D vanishing below
N, and D's window is what turns the conductor power `q^{1−s}` into `(q/N)^{1−s} = |D|^{1−s}`. The `level_explicit` agent
has been redirected to these four statements as its reference objects. **And the Sage for it exists already (Tom,
~21:05: "we've done this work before in Sage").** Thesis `16_riemann_hypothesis/sage/`: `70_poisson_dual_is_fricke.sage`
(2026-07-01: at p = 167 the Poisson dual of every Hom lattice `L_ij` is the Fricke partner `L_{π(i)π(j)}`, exact lattice
isometry on all 225 pairs, covolume `p/4 = p/σ₁`, Poisson receipt at t = 0.7, 1, 1.3: **the dual side is the Fricke
side, by Poisson**); `12_weil_explicit_formula.sage` (2026-06-28: Brandt spectral data as the prime side of Weil–Guinand);
`247_finite_explicit_formula.sage` (2026-08-31: the finite explicit formula on the Brandt graph at 167, spectral side =
integer closed-geodesic counts, `N₇ = 144`); `198_archimedean_side_is_smooth.sage` (the Γ-factor's log-derivative has no
poles on the line; the resonance structure is entirely on the prime side); `211_explicit_formula_rank_window.sage`
(2026-08-23: the explicit formula as a window form with `g(0) log N + ARCH − PRIME`, the conductor term written out);
`277_witness_archimedean_sector.sage` (W1, 2026-09-02, above); `371_weilform_zero_side_vs_prime_side.sage` (2026-09-21:
the Pólya window's Weil form both ways, zero side as a sum of squares). Bridge side (`research/side_sessions/…/
prolate_gate127/`, 2026-10-20): `photon_renorm.sage` (the renormalised level `R(s)` with the dual's `res·X^{1−s}/((s−1)Γ)`
and `c₀` terms written out and cancelling at ε = −1), `photon_renorm_signal.sage` (OpenAI's shifted signal of `G = E/R_k`
on `Re w = 3`), `afe_test.sage` / `afe_zeros.sage` (the η row's `Λ(s; A)` with both sums, A-independence fixing phase and
sign, zeros by the argument principle), `photon_xi_count.sage` / `photon_xi_local.sage` (the collided pairs). The
`level_explicit` agent has been told to run these first and report their numbers as primary. Test launched (`research/sage_2026-10-24/level_explicit/`,
Opus, ~50 min; redirected to compare with W1's closed form and with `PhotonRenorm`'s term): (A) effective conductor from
the zero counts of the η and trivial rows, extended in height; (B) the dual side's log-derivative coefficients and
the derivation of the explicit formula for a non-self-dual Fricke pair; (C) the level's own explicit formula checked
numerically against its zeros; (D) the corrected window form `Q_level = arch_p − comb_S − comb_D` against `Q_η`
(replaces `weight_aspect` item 2); (E) the Gram comparison with the dual side. Result to be entered here and in §8.


**Result (landed 2026-10-24 ~21:40; `research/sage_2026-10-24/level_explicit/RESULTS.md`; cached data only, no Brandt
module recomputed). The level's own explicit formula equals L(η)'s term by term; the conductor is `p/N₀ = |D|`
exactly; the Γ pair differs by one factor `(1 − s)`; the dual remainder supplies the rest.** (i) Sign: the measured
Fricke symmetry is `Λ_S(s) = +Λ_D(2−s)` in the Sage normalisation (`rows_afe`'s ε = −1 is the theta sign; the Bridge's
`completed D S q (2−s) = −completed S D q s` is the same fact in its own convention). (ii) The explicit formula for the
non-self-dual pair at any centre: `Σ_ρ H(ρ) = A_S + A_D − comb_S − comb_D`, **one** copy of `comb_S`; writing
`P_D(w) = D(N₀) N₀^{−w}(1 + R(w))` splits `comb_D = log N₀ · ĥ(0)/2π + comb_D^{rem}` with `comb_D^{rem}` on the
frequencies `log(n/N₀)`, `N₀ = N + 1 = 47, 186, 464`. (iii) Checked: zero side = prime side to 3·10⁻¹³ at σ = 1 at all
three levels and both centres (½ and 1); at σ = ½ to the comb truncation (6·10⁻⁵ at 5003, ≤ 3·10⁻⁹ at 50021); at σ = ¼
the prime side does not converge at these NMAX. (iv) **Conductor, exactly:** `log N₀ = log(p/108) + 0.0145 / 0.0033 /
0.0018`, so `arch_p − log N₀·ĥ(0)/2π` has conductor `p/N₀ = 106.4 / 107.6 / 107.8`; the η row's effective conductor from
its zero counts is ≈ 108 at T = 10–40 at 20021 and 50021 within one zero (once the `Re s < 0` zero at 20021 is counted),
1–2 short at 5003 for T ≥ 30 (zeros in an uncertified band, (vii)); the trivial row's is ≈ p (0.89–1.02 p). (v) **Γ-factor:
no.** The level's pair is `Γ(s)Γ(2−s)`, L(η)'s is `Γ(s)Γ(1−s)`; the extra `(1 − s)` costs 0.350 / 0.262 / 0.168 at σ = 1 /
½ / ¼, the same at every p. (vi) **What the dual remainder carries:** `comb_D^{rem} = Γ-correction + one more copy of
L(η)'s comb + log(p/108N₀)·ĥ(0)/2π`, measured to 10⁻⁵–10⁻⁹ (0.29327 against 0.29327 at 50021, σ = 1); the remainder is
O(1) and settles to the same value at every p (−0.288, −0.293, −0.293). **So the second (mirror) copy of the comb and the
Γ-shift both come from the dual remainder, and read this way the level's explicit formula equals L(η)'s term for term.**
(vii) Zeros far left: `Λ_S` has zeros at `Re s ≈ −7.5 … −8.6` (−7.46 ± 77.91i at 5003; −7.95 ± 83.04i, −8.58 ± 98.78i at
20021), certified via `P_D`; the band `−3 < Re s < −0.99` is not certified (`fz_common.QR` fails its A-independence check
there at O(1)). **Caveat for the Lean:** `TowerProbe.visible_zero_le` assumes `0 ≤ β`, which these zeros violate (its
Gaussian weight makes them harmless, but the hypothesis is not met by the level as it is). (viii) **Bridge Lean:** for the
photon the `PhotonLevelSignal` prefactor is `2π q^{1−s} Q^{s−3/2}`, the `p^{1−σ}` of `CMStripLevel`'s scope note; for η,
`F(s) = (D(N₀)/6N₀)·((p/N₀)/4π²)^{1−s}·Γ(2−s)/Γ(s)·(1 + R(2−s))`, so `−log q` becomes `−log(q/N₀) = −log|D|`: **the
conductor cancellation is already implied by that identity once D's window is used**; the explicit formula is its
log-derivative read on the zeros. Unlike the photon case, `1 + R(2−s)` is not a known L-function; numerically its
log-derivative supplies `Γ(1−s)/Γ(2−s)` and L(η)'s comb at `1 − s`. `inverse_window` locality holds (c_S = Λ_η below N to
9·10⁻¹⁶, first differing exactly at N₀). (ix) **W1 is a related but different object:** the Eisenstein scattering phase of
Γ₀(p), `−(log p)/π` per channel as a density in r; ours is density `−log N₀/2π = −(log p − log 108)/2π`, half a W1 channel in
the `log p` coefficient plus a `+log 108` that W1 lacks; W1's `O(log p/√p)` is a single frequency `log p`, not our
remainder. The claim above that W1 "measured this" is therefore too strong: W1 measured the conductor divergence of the
scattering channel; the η level's dual-side cancellation to `|D|` was first measured tonight. (x) Not computed: the
window matrices `Q_level` (the full remainder is dominated by the far-left zeros and needs a large power-series run) and
the Gram test E (the dual component `Σ_{n≥N} A_g(log n)…` is identically zero on windows of support `(log N)/2`, so E is
`pontryagin_index` F unchanged). **Verdict:** `weight_aspect` items (2)/(4) are superseded as statements about the level;
the level's own formula cancels `log p` through the dual window and equals L(η)'s explicit formula term by term, with the
dual remainder `1 + R(2−s)` the object that carries the second comb copy and the Γ-shift.

**In Lean (Tom, ~21:35: "so instead of these tests why can we integrate and test in Lean"; two Sonnets, ~3 min each;
compiled and axiom-checked by the parent, 2026-10-24 ~21:55).** `lean/OAI/Bridge/BrandtProbe/DualConductor.lean`
(import `BrandtProbe.StripRow`, namespace `OAI.Bridge.CMStrip`), **no sorry, standard axioms**: `theta_dual_fricke`
(`θ_D(1/y) = −y² θ_S(y)` from `L.fricke`), `completed_swap` and the general `completed_swap_gen` (`Λ_S(s) = −Λ_D(2−s)`, pure
algebra of the two integrals; nothing in the Bridge had it), `completed_dual_eq_LSeries` (on `Re s < −½`,
`Λ_S(s) = −(√q/2π)^{2−s} Γ(2−s) LSeries D (2−s)`, via `mellin_theta_split` with the roles of D and S swapped),
`F_eq_dual_LSeries`, `LSeries_dual_factor` (`LSeries D w = D(N₀) N₀^{−w} (1 + R L N₀ w)` for `Re w > 5/2`, with `R` the
tail series and helpers `D_zero`, `summable_dual_LSeries`), **`F_eq_conductor_form`**: for `L : StripLevel η`, `N₀` with
`D N₀ ≠ 0` and `D n = 0` for `n < N₀`, `Re s < −½`, `Γ(s) ≠ 0`:
`L.F s = −(D N₀/(c·N₀)) · ((q/N₀)/(4π²))^{1−s} · Γ(2−s)/Γ(s) · (1 + R L N₀ (2−s))`
(helper `conductor_algebra`: `(√q/2π)^{2−2s} N₀^{−(2−s)} = N₀⁻¹ ((q/N₀)/4π²)^{1−s}`), `gamma_pair_shift`
(`Γ(2−s) = (1−s)Γ(1−s)`), `window_le_N₀` (`N ≤ N₀`). **The conductor of the η level is `q/N₀`, in Lean.** The open item is
named in the docstring only: the properties of `1 + R(2−s)`. `lean/OAI/Bridge/ScatteringChannel.lean` (Mathlib only),
**no sorry, standard axioms**: `Dscat`, `delta` (W1's closed form as the definition), `Dscat_ge` (`(p−1)² ≤ D`), `Dscat_pos`,
`delta_add_eq`, `key_ineq`, **`delta_residual_le`**: for `p ≥ 4`, `|sgn| = 1`, `|δ_p^±(r) + log p/π| ≤ 3 log p/(π√p)`;
`delta_tendsto` (→ 0 as p → ∞, from `isLittleO_log_rpow_atTop`); the sum channel `delta_sum`, `delta_sum_residual_le`
(`≤ 2 log p (p+1)/(π(p−1)²)`), the difference channel `delta_diff`, `delta_diff_le` (`≤ 2 log p √p/(π(p−1))`). Note from the
agent: the written check `0 ≤ 2p² − p^{3/2} − 6p − √p + 3` in the brief was a slip; the reduction is
`0 ≤ 4p² − 10p + 6 − 2p√p − 2√p`, true for p ≥ 4; the threshold and bound hold. W1's theorem-grade closed form is now a
theorem. Track L1, L2 done (§7.10); L3 (the explicit formula over the level's zeros, with `comb_D` split) and L4 (the
clean-toolchain port) open.

**7.12.11 The Grassmannian and the amplituhedron (Tom, 2026-10-24 ~19:30: "and the grassmannian and amplituhedron is not
giving you the hint").**

*What the thesis holds.* The amplituhedron is **not in the thesis**: `notes/Turok Correspondance/3_synthesis_connections.md`
l.1051, "NOT in the thesis: amplituhedron, cosmological collider (grep-exhaustive)"; the only occurrences are in copied
external papers (`Refs/papers/ahh2017`, `guevara2026`, `Refs/notes/arkani_onshell.md`, `cycle_clock_theory.md`'s
bibliography). "Positive Grassmannian" occurs nowhere. What the thesis does hold, under the mathematical names: (i) the
**Laguerre–Pólya door** (`RHClose/LaguerrePolya.lean`, sorry-free): Ξ a locally uniform limit of real-rooted polynomials
⟹ RH (`rh_of_realRootedApprox`, via Hurwitz); (ii) `RHClose/SpectralDoor.lean` (sorry-free), **the three structural sources
of real-rootedness** (Tom, 2026-09-04: "you could use E8"): coupling positivity (Lee–Yang, `LeeYangDoor`,
`PrimonFerromagnet`), the heat semigroup (de Bruijn–Newman, reaches only `t > Λ`), and **symmetry**: the characteristic
polynomial of a real symmetric or quasi-Hermitian matrix is real-rooted for free, and the framework's own objects supply
it (the E₈ Gram matrix; `B₂(167)` quasi-Hermitian in the Eichler metric with real spectrum proved,
`EichlerMetric.B167R_real_spectrum`); its own caveat: "what symmetry does not supply is the convergence … H-283 shows the
level tower's limit is Plancherel, not the zeros"; (iii) the de Bruijn–Newman cluster (`DeBruijnNewman`, `NewmanMonotone`,
`RealRootedClosed`, `LambdaClass`: `rh_of_lambda'_nonpos` cites nothing, `Λ' ≤ ⅛` proved; `DeBruijnLadder` in the Bridge
feeds it OpenAI's 3/8 strip); (iv) proof.md l.24215, on the shifted-convolution transfer identity: "sign-indefinite terms
whose total positivity is RH"; (v) in the Bridge, `Corner.lean` (2026-10-22): **Plücker relations alone do not exclude
zeros** (the levels' collective kernel `D(a, b) = Λ_b(a)Λ_b(b)` is rank one, satisfies every Plücker relation
identically, and at a zero ρ the whole row vanishes with every relation still true), and the register's 10-22 item that
the Grassmann product has a degree-2 Plücker defect (not a Grassmannian point).

*The hint, stated.* Positive geometry is positivity of **all minors**, not the Plücker relations; the amplituhedron is the
image of the totally nonnegative Grassmannian. The number-theoretic form of total positivity is Schoenberg's theorem
(1951; Aissen–Schoenberg–Whitney, Edrei): a function φ on ℝ is a Pólya frequency function of every order (every minor
`det[φ(u_i − v_j)] ≥ 0`) exactly when its bilateral Laplace transform is `1/Ψ` with Ψ in the Laguerre–Pólya class, i.e.
with real zeros only; PF₂ is log-concavity, and the higher orders are the rest of the positive Grassmannian. So for Pólya's
kernel Φ (whose transform is Ξ) "RH" reads "Φ is totally positive to all orders", a hierarchy of finite, checkable
conditions (the Jensen-polynomial hyperbolicity of Pólya and Griffin–Ono–Rolen–Zagier is the Taylor-coefficient face of
the same criterion). What the Bridge tested on 2026-10-24 (`forward_zeros`) was only PF₂ in the right variable `u = log t`:
log φ concave in u for every row and level; the trivial row's φ even, positive, log-concave (and all its zeros measured on
its line, consistent with Schoenberg); the η row's φ positive and log-concave but **not even**, so its transform is not
real on its line and its zeros fall in two populations (pinned to L(η) inside the front, the level's own line outside).
The orders k ≥ 3 were never tested, for the level or for the limit. **That is the hint not taken: the Grassmannian
positivity that decides real-rootedness is the full minor hierarchy of the Pólya kernel in the log variable, and the finite
level's departure from it can be located at a definite order and scale.**

*The test launched (`research/sage_2026-10-24/total_positivity/`, Opus, 2026-10-24 ~19:40, ~40 min).* (A) Pólya's Φ for ζ:
PF₂ … PF₆ on ≥ 2000 configurations per order, minimum normalised minor (expected nonnegative, as RH is verified to the
relevant height); (B) the conductor-108 weight-1 kernel Φ_η of L(η) (evenness checked; same tests; expected nonnegative
under GRH); (C) the finite levels at p = 5003, 20021: the trivial row (even; predicted to pass every order tested) and the
η row (not even; predicted to fail at a finite order), with the smallest failing order, the configuration, and whether its
scale matches the front or the window; (D) Jensen polynomials `J^{d,n}` for Ξ and Λ_η (d ≤ 6, n ≤ 20, 60 digits) and for
the level's Λ_S on its line; (E) total positivity of `K(u, v) = φ(u − v)` restricted to `|u|, |v| ≤ U` for the η level,
U = 0.5, 1, 2, 4: does the level look totally positive on the scale where it equals L(η) and fail only on the scale where
its own zeros live.

**Result (landed 2026-10-24 ~20:50; `research/sage_2026-10-24/total_positivity/RESULTS.md`, `tables.md`; ~1 min wall).
First, a correction of the framing above (the author's error, caught by the run).** Schoenberg's theorem says a kernel is
PF∞ iff its bilateral Laplace transform is `1/Ψ` with Ψ in the Laguerre–Pólya class, so a PF∞ kernel's transform has
**no zeros at all**. Ξ, Λ_η and the level Λ's have zeros, so none of their kernels can be PF∞ wherever the zeros lie; for
an even kernel, zeros on the line make the transform change sign and by Bochner some principal minor is negative at a
finite order. The total-positivity form of real-rootedness is on the **Taylor side** (Aissen–Schoenberg–Whitney / Edrei):
the Toeplitz matrix of `a_n = b_n/(2n)!`, `b_n = ∫u^{2n}φ`, is totally positive; equivalently the Jensen polynomials are
hyperbolic (Pólya; Griffin–Ono–Rolen–Zagier). RESULTS states both. **Kernel minors (A–C, E), as they must:** Pólya's Φ
passes PF₂–PF₄ and fails PF₅ (equally spaced 5×5 principal minor, spacing 0.1, normalised −8.9·10⁻⁹; recomputed at 120–160
digits); L(η)'s kernel passes PF₂–PF₃ and fails PF₄ (355 of 2200 minors negative, min −2.3·10⁻³ at spacing 0.75); the
trivial row at p = 5003, 20021, all of whose zeros are on its line, fails first, at PF₃ (−1.5·10⁻², −1.1·10⁻²); the η rows
fail at PF₄ (−1.7·10⁻³, −1.4·10⁻³), and that failure is L(η)'s own: the region where the 4×4 minor is negative is L(η)'s
region shifted by `½·log(p/108)` (1.918, 2.611), i.e. the failing configurations sit at `u − v ≈ ½·log N ± 0.5`, the window
scale, not the √p front; no PF_k test separates the two zero populations. Inside `|u|, |v| ≤ 0.5` the η row at 20021 passes
all orders ≤ 6 (at 5003 a −10⁻³² minor at order 6); failures begin once `2U` reaches the shifted L(η) feature. Controls
behaved (Gaussian and `e^{u−e^u}` pass to order 6; the box function fails PF₃). **Taylor side (D): all 126 Jensen
polynomials (d ≤ 6, n ≤ 20, GORZ normalisation) are hyperbolic by exact Sturm count for Ξ, Λ_η, both trivial rows, and
both the even part and the odd part ÷ z of both η rows; the Edrei/ASW Toeplitz minors of orders 2–6 have no negatives in
any case.** Inputs: rows from `brandt_rows/rows_<p>.npz` (exact), `a_η(n)` from the `η(6τ)η(18τ)` q-product (matches to
n = 4000), `Λ_η(½)` to PARI at 20 digits, `Ξ(0), ξ″(½), ξ⁗(½)` to 20 digits. **Verdict:** the positive-Grassmannian reading
of real-rootedness is the Toeplitz/Jensen hierarchy, not the kernel minors; on it, ζ, L(η) and the finite levels are all
consistent to the orders tested (as RH/GRH predict for the first two, and as the level's low zeros, pinned to L(η)'s,
make unsurprising for the rows); nothing here separates a finite level from its limit, so it is consistency, not a
mechanism. The hint is recorded as taken and as not decisive.

**7.12.12 Where the negatives point, and the pivot question (Tom, 2026-10-24 ~20:20: "that still tells us where to
look.. should we find the exact or pivot back to OpenAI's framework and shrink the bound; we found useful work in the L
and 1/L there; why not lift and shift that bridge").**

*Where they point.* Every negative of the night draws the same boundary. The Brandt level supplies the finite part of
L(η) exactly on its window: the coefficients (`G_η(n) = 6a_η(n)` for every n ≤ N), the prime comb (`Λ_η` by
`inverse_window` locality), and the signal of `1/L(η)` (the Möbius-inverted η row reproduces OpenAI's c = 0 signal to
3·10⁻⁵ at p = 50021, `brandt_rows` step 3b). It does not supply the infinite place: its archimedean factor is the
weight-2, conductor-p `Γ_ℂ(s + ½)`, and no combination over weights k ≥ 2 reaches the weight-1 kernel of L(η), because
`p₁ ≡ 0` in the pencil (`weight_aspect`). So the archimedean term must be taken from the target itself (it is explicit
and the thesis has it sorry-free), and the only objects at finite level that carry it are weight-1: the CM theta `θ_η`
of conductor 108 itself, whose Pólya kernel is even and whose total positivity is GRH for L(η) (`total_positivity`,
running). That is the exact direction: weight 1, the kernel in `u = log t`, the minor hierarchy.

*The pivot.* OpenAI's own framework is capped: the exact LP of their full Part II system gives θ* ≈ 0.8749571 with
every length free (register, 10-21), and the landed 41999/48000 already spends that slack. Shrinking the bound inside
their framework is over. Shrinking it by **lifting their contract onto the Brandt row family** has never been computed:
§7.3 designed the probe (rows = class-group twists at a Brandt level, duality = Fricke, low bound = positivity + Deligne
through a row sieve), `BrandtProbe.lean` states its two clauses with the exponents as parameters, and `brandt_rows`
measured the inputs (the row-family sieve holds in the `(p + K)` normalisation with room, exact sup ≤ 0.078, but the
normalised constant grows like `K^{0.54}`, mostly from the trivial row, `K^{0.22}` for the η row; the Möbius-inverted rows
have no dual side, so the "dual short sum of the inverted data" of §7.3 has no object; what they give is the c = 0
signal of `1/L(η)` itself). Two things stand in the way and both are quantifiable: the "L, not 1/L" mismatch (the
operator Möbius inverse has weight-2 Euler factors `1 − aX + qX²` where `1/L(η)` has `1 − aX + χ(q)X²`), and the absence
of symbol amplification (no `z₀ = 1/n` gain; the Hecke squares may supply `ζ(2z)` as the gap note §4c noted, and §4c's
"nothing beyond MoebiusDoor" verdict predates the Deuring window and `inverse_window`, so it is to be re-examined, not
cited). The Oct 19 floors 13/15, 6/7, 3/5 were derived for n-th power symbol detectors (rows colliding ≤ P^{1/n} times);
whether any floor binds a class-group detector is not known.

*Launched (`research/sage_2026-10-24/brandt_lp/`, Opus, 2026-10-24 ~20:30, ~45 min):* OpenAI's exact LP (`full_lp.sage`,
PPL) reproduced, then the Brandt-row probe as a parametric copy: rows = CM twists for `|D| ≤ p/x` (count ≈ (p/x)^{3/2}),
gain `z₀ = 0` and the Hecke-square variant, low side through the row sieve with its exponent as a parameter (DI gives
`1 + ε`; Deligne gives the trivial exponent), the "L, not 1/L" loss as a swept parameter, and the Brandt analogue or
absence of each symbol floor; outputs: θ under the trivial bound, under DI, θ as a function of the sieve exponent with
the exponent needed for θ ≤ 7/8, 5/6, 2/3, → ½, binding constraints and ℚ certificates. The decision this answers: whether
the lift-and-shift gives a boundary below 0.8749571 under a theorem that exists, and if not, which input would have to
hold and how strong. Result to be entered here and in §8.


**Result (landed 2026-10-24 ~21:45; `research/sage_2026-10-24/brandt_lp/RESULTS.md`; every LP exact in PPL, longest 4 min).
Lifting OpenAI's probe onto the Brandt rows gives no boundary: θ = 1 under the theorem that exists.** (1) Sanity: the
verbatim and the parametric copies of `full_lp.sage` both give `θ* = 696932647505/796533561849 ≈ 0.874957040` (cutting
plane at 10⁻¹²; converged record 0.87495706980). (2) Brandt model (window `p/|D| ≥ x`, row count `≍ |D|^{3/2}`, an
amplifier, the row sieve, OpenAI's floor and density bins): with the pointwise Deligne bound θ = 1 (window) or 3/2
(weight 2); with Deshouillers–Iwaniec at `s = 1`, θ = 1, or 3/2 if the operator's √n is kept; the same for gain z = 0, 1/3,
1/2. (3) **Exact ℚ certificate: `θ ≥ (1 + s)/2 + r(½ − z)` whenever `z ≤ ½`.** Cauchy–Schwarz over R rows costs `R^{1/2}`,
which never falls below the gain `R^z`; the certificate uses neither the window, nor κ, nor the high side, so no row
family or zero-density input moves it. (4) θ as a function of the sieve exponent is exactly `(1 + s)/2`: reaching
0.8749571, 7/8, 5/6, 2/3, ½ needs `s ≤ 0.74991, 3/4, 2/3, 1/3, 0`, all below the sieve's diagonal (a sieve over the level-p
eigenbasis has constant at least `dim ≈ p/12`, so `s ≥ 1`): not a better large sieve but a Mertens-type bound for the
level family, RH-type input. (5) Two structural reasons: **the window and the dual exclude each other** (the Fricke dual
vanishes exactly where the forward data equal L(η), so on rows covering the probe the dual is either empty, the probe
then being the signal itself, or at least as long as the probe; OpenAI's gain needs a dual shorter than the probe);
**dimension** (the window forces `p ≥ x·|D|`, so the sieve's diagonal exceeds the probe length). (6) "L, not 1/L"
quantified by exact local algebra: the scalar inverse matches `1/L(η)` on the window; the operator inverse's factor is
`G = ζ(2s−1)/ζ(4s−2)·E` with E absolutely convergent for `Re s > 2/3`; the cost is an `x¹` main term to subtract exactly,
poles at `(2 + ρ_ζ)/4` absorbable for β > 2/3, and an Euler-clause wall at 2/3; none binds. (7) Hecke-square gain: squares
in |D| give z = 1/3, in the Hecke index z = ½; θ stays 1 at `s = 1`; it would take `z > 5/6` to get below 1 and `z ≥ 0.875014`
to beat 0.8749571; row orthogonality caps z at ½; the gap note §4c finding stands (the square gain brings no `1/L(η)`).
(8) OpenAI's floors 13/15, 6/7, 3/5 do not apply (no residue symbols); the Brandt floor-bin analogue `θ ≥ ½ + r(κ − z)` is
absent at r = 0; the binding wall is the dimension wall `(1 + s)/2`, stronger. (9) The literal lift (OpenAI's LP with only
`z₀` swapped) is misleading: it would claim 0.736 at `z₀ = 1/3`, 0.596 at ½; with the window and dimension imposed it gives
1.406, 1.221, 1.075, 0.910 at `z₀ = 0, 1/6, 1/3, ½`. (10) **For the Lean:** `brandt_low_bound` (θ ≤ 41999/48000) does not
follow from `RowSieve` + `DualRow` in any reading computed; its sorry is RH-strength. `RowSieve` as stated lacks DI's
factor K and uses `Σ cm²` where DI gives `max cm²`; on the window it is true but empty (Cauchy–Schwarz alone); beyond the
window neither proved nor refuted (agent's claim, to be checked). Three source scripts (`low_side_lp.py`, `combined_lp.py`,
`push_boundary.py`) were not opened; the models of `ceiling_constants.py` were used. **Verdict: the pivot is closed. The
bound cannot be shrunk by lifting OpenAI's contract onto the Brandt family; O7 (the sieve route) is closed negative;
the remaining content is the forward route and the dual side (§7.12.10, §7.13).**

**7.12.9 Where the open input stands at the end of the night.** *(Written before the Lean of tracks L8–L11 and the wiring
report; the state after them is in §7.10 track L, §7.12.13 and §8.)* Unchanged in form from §7.9: the forward Brandt levels
eventually zero-free on compacts of `Re s > θ`, uniformly in the level, which inside the front is L(η)'s zero-freeness.
Changed in content: the four candidate mechanisms of the evening are all recorded as restatements or negatives; the
pentagonal rows are recorded as a negative; the thirteen modules are read and none holds the missing piece; the 31/36 wall
is gone and with it any hope of lowering OpenAI's own method below 0.874957; the collided-pair data is in the map as the
measured face of the open input; and one formulation that bounds a global invariant (κ) by a proved finite-level one
(the pencil Π₁ space) is stated and under numerical test. The next entry in this file is that test's result, in §8 and
here.

### 7.13 Where the dual-side / L and 1/L work is, by object (2026-10-24 ~21:15; Tom: "I bet you haven't updated the live proof either with where this is")

The claim this indexes: **the level's own function carries L(η)'s archimedean place through the Fricke dual, whose
coefficients vanish on the window, so that the effective conductor of the η level is `p/N = |D|`**; the level supplies
L(η)'s coefficients, 1/L(η)'s coefficients and von Mangoldt function exactly on the window; the photon tower's dual is
L(η₀) at the reflected argument times the conductor power, and renormalisation subtracts it. Everything below exists;
nothing below is new tonight. Status tags: [T] proved Lean (standard axioms), [S] sorry'd Lean, [C] Sage computation
with receipt, [P] thesis prose / ledger.

**Lean, `lean/OAI/Bridge/`.**
- `PhotonLevelSignal.lean`: `norm_F_sub_R_le` [T]: the dual correction `λ^{s−2} Λ_b(2−s)/(X^s Γ(s))` equals
  `λ^{s−2} X_Q^{s−1} L(η₀, s−1)/(X^s (s−1))` (weight-1 functional equation `Λ_b(2−s) = Λ_b(s−1)`, `Γ(s) = (s−1)Γ(s−1)`),
  bounded on `Re s = 3`. **The dual side is L at the reflected argument times `λ^{s−2} X_Q^{s−1} X^{−s} ∝ q^{1−s} Q^{s−3/2}`.**
  Also `F_eq_LSeries` [T] (`F = (1/6)Σ S(n)n^{−s}`), `LFunction_eta0_eq_LSeries` [T], `norm_F_sub_L_le` [T] (the window
  kills the head), `norm_R_sub_L_le`, `err_tendsto` [T], `signalTowerOfPhotonLevels` [T], `riemannHypothesis_of_photonLevels` [T].
- `PhotonRenorm.lean`: the renormalised level `R(s) = F(s) + X^{2−2s} Γ(2−s)/Γ(s) · L_*(2−s)` (docstring; the two
  `res·X^{1−s}/((s−1)Γ(s))` polar terms cancel at ε = −1; `|R − L_*| = 1.0e−4, 1.9e−8, 2.7e−12` at 5003, 20021, 50021);
  `heckePoly_ne_zero`, `E_ne_zero`, `E_zero` [T]; `RenormalizedTower.toPhotonTower`, `riemannHypothesis_of_renormalized` [T];
  `renormalizedTower_exists` [S] (RH-strength).
- `PhotonLevel.lean`: `R_sub_L_eq` [T]: `R(s) − L_b(s) = (Δ(s)/6 − λ^{−s}E(s) − λ^{s−2}E(2−s))/(X^s Γ(s))`, the exact identity
  with the dual far tail `E(2−s)`.
- `PhotonLevelBound.lean`, `PhotonFrontAny.lean`, `PhotonTargetEta0.lean` [T]: the front from that identity; the target
  `Λ_b(s) = (1/6)(2/√3)^{−s} Λ_{η₀}(s)` (`completed_eq`), i.e. the photon target's archimedean factor matched to OpenAI's
  with conductor 3.
- `CMStripLevel.lean` [T]: `StripLevel` with `D`, `dual_window : D n = 0 for n < N`, `fricke : θ_S(1/y) = −y² θ_D(y)`;
  `completed = ∫_1^∞ θ_S t^{s−1} − ∫_1^∞ θ_D t^{1−s}`; scope note: for the trivial character `D = S` and the dual carries
  `p^{1−σ}` (the conductor power that the η row's vanishing dual removes).
- `BrandtProbe/Window.lean`: `inverse_window` [T] (the Dirichlet inverse of a row, the coefficients of `1/L(η)`, is local
  to the window), `inverse_window_bound_poly` [T]. `BrandtProbe/WeilWindow.lean`: `vonMangoldtOf = (a·log) ⋆ a⁻¹`,
  `vonMangoldtOf_window`, `primeTermOf_window`, `brandt_primeTerm_window` [T] (the row supplies L(η)'s prime comb exactly
  for test functions of support `|u| < (log N)/2`), `L_ne_zero_of_windows` [T on named inputs].
- `HalfConnect.lean` [T]: `SignalTower η` (levels' inverses `G_k → 1/L(η)` on `Re s = 3`), `signalShift_tendsto` (the
  levels' shifted signals → OpenAI's shifted signal), `SignalTower.ofTower` (CM cusp tower), `SignalTower.ofPhoton`,
  `uniformCommonProbe_half`, `riemannHypothesis_of_towers`.
- `BrandtProbe.lean`: `DualRow` (the Fricke dual per row, named input), `RowFamily.window`, `orth`, `photon_free`.
- `SymmetricLevels.lean` [T + 1 S]: the limit written as `g · (s−1)L(η₀) · E` with `g` "analytic and zero-free (the
  Γ-factor and conductor normalization)"; `real_on_line`, `zero_quadruple`, `locallyZeroFree`.
- `TowerProbe.lean` [T + 1 S]: the level's signal through its explicit formula over the level's own zeros; `hidden_zero_le`,
  `visible_zero_le`, `TowerZeros.windowBound`.
- `Archimedean.lean` [T]: `level_F_eq_mellin` (every level's archimedean factor `X^s Γ(s)` is the Mellin transform of the
  dilated heat state), `norm_dilate_factor_half` (unimodular exactly on `Re s = ½`). `ArchimedeanJoin.lean` [T]: the Weil
  archimedean weight is the Riemann–Siegel phase velocity `2θ′ + log π`.
- `DualCancel.lean` [T]: which CM vectors have cancelled duals (complex characters `ψ² ≠ 1`); the real-character obstruction.

**Sage, thesis `thesis_final/16_riemann_hypothesis/sage/` (receipts in `sage/_out/`).**
- `70_poisson_dual_is_fricke.sage` (2026-07-01) [C]: at p = 167, `W = B₁₆₇(167)` is an exact involution (trace 11,
  signature (13, 2)); the Poisson dual of every Hom lattice `L_ij` (dual Gram `(p/4)Gs⁻¹`, covolume `p/4 = p/σ₁`) is the
  Fricke partner `L_{π(i)π(j)}`, representation numbers equal for n < 14 on all 225 pairs, then exact lattice isometry;
  Poisson summation receipt at t = 0.7, 1.0, 1.3. **The dual side is the Fricke side, by Poisson.**
- `12_weil_explicit_formula.sage` (2026-06-28) [C]: Brandt spectral data as the prime side of Weil–Guinand; the per-prime
  sieve `∏(qu² − λu + 1) ≠ 0` for `|u| < q^{−1/2}`.
- `247_finite_explicit_formula.sage` (2026-08-31) [C]: the finite explicit formula on the Brandt graph at 167: spectral
  side (Hashimoto eigenvalues) = integer closed-geodesic counts `N_m`, `N₇ = 144`; "the tower AVERAGE is Serre
  equidistribution; the POINTWISE upgrade = RH".
- `198_archimedean_side_is_smooth.sage` [C]: the Γ-factor's log-derivative `−log π/2 + ψ(s/2)/2` has no poles on
  `Re s = ½`; the explicit formula's resonance structure is entirely on the prime side.
- `211_explicit_formula_rank_window.sage` (2026-08-23) [C]: the explicit formula as a window form `Σ_ρ h(γ) = g(0) log N +
  ARCH(g) − 2Σ s_k(p) log p g(k log p)/p^{k/2}`, the conductor term `g(0) log N` written out, `ARCH = (1/2π)∫h[−2 log 2π +
  2 Re ψ(1 + it)]`, calibrated on 11a1 … 5077a1.
- `277_witness_archimedean_sector.sage` (W1, 2026-09-02) [C, theorem-grade closed form]: the level-p Fricke-split scattering
  channels `δ_p^±(r)` in closed form, `→ −(log p)/π` uniformly, residual `O(log p/√p)` (0.37 → 0.34 of `3 log p/(π√p)`,
  p = 101 … 2003), sum channel `→ −2 log p/π` with `O(log p/p)`, diff channel `→ 0`; δ_p 100 % negative on r ∈ [0.5, 60];
  note `notes/W1_archimedean_witness_2026-09-02.md`; proof.md §2026-09-02ll l.26806–26845; preceding derivation
  `notes/attack_tower_limit_scattering_2026-08-31.md`, proof.md §2026-08-31 l.21824 ("the KM Euler factor IS the local
  scattering denominator"). **The level-p correction to the archimedean phase is its own conductor divergence.**
- `371_weilform_zero_side_vs_prime_side.sage` (2026-09-21) [C]: the Pólya window's Weil form computed on both sides, the
  zero side as a sum of squares `2Σ_{γ>0} ĝ(γ)²`.
- `226_eisenstein_phase_measure.sage` (the level-1 phase density `d₁(r)` that 277 corrects); `231` (window analytics reused
  by 277); `266_witness_plancherel_limit.sage` (the tower average is Plancherel, H-283).

**Sage, Bridge side (`research/side_sessions/local_5eddc4d7…/prolate_gate127/`, 2026-10-20; results in the `*_RESULTS.md`
there).**
- `photon_renorm.sage` [C]: the renormalised level with every dual term written out, `R(s) = F(s) + res·X^{1−s}/((s−1)Γ(s)) +
  c₀X^{−s}/(sΓ(s)) − ε[X^{2−2s}Γ(2−s)/Γ(s)·L(2−s) − …]`, the `res` terms cancelling at ε = −1; `R → L_*` measured
  (`PHOTON_RESULTS.md`).
- `photon_renorm_signal.sage` [C]: OpenAI's shifted signal of `G = E/R_k` on `Re w = 3` (the 1/L side on the renormalised
  tower); `photon_tighten.sage` (the un-hidden zeros, `TIGHTEN_RESULTS.md`).
- `afe_test.sage`, `afe_zeros.sage` [C]: the η row's `Λ(s; A)` with both sums (main and dual, lengths ≈ √p), A-independence
  fixing the Frobenius-fixed CM point and the sign (relative error 8.5e−25 … 4.6e−20), `F` vs `L(η)` on the strip, zeros
  by the argument principle (`STRIP_RESULTS.md`).
- `photon_xi_count.sage`, `photon_xi_local.sage` [C]: the symmetric level `Ξ_p` and the collided pairs (`PHOTON_RESULTS.md`
  l.100–119; §7.12.5).
- `window_bound.sage` (`WINDOW_BOUND_RESULTS.md`): the tower signal `Σ μ_k(n) K(x/n)` with the level's own `1/𝒮`.

**Sage, today (`research/sage_2026-10-24/`).** `brandt_rows/rows_inverse.py` [C]: the Möbius-inverted η row = OpenAI's c = 0
signal of `1/L(η)` (agreement 4.8e−4 … 2.8e−5 at 5003 … 50021); the inverted rows have no dual side (no functional
equation), so "the dual short sum of the inverted data" has no object. `forward_zeros/fz_zeros.sage` [C]: table T2, the
η row's zero count 39/40/41 against the conductor-108 smooth count 41.6 and the trivial row's 65/74/80 against conductor p
(66.3/75.1/81.0): **the effective conductor of the η level is 108, of the trivial level p.** `level_explicit/` (running):
the level's own explicit formula with `comb_D`, against W1 and `norm_F_sub_R_le`.

**Thesis prose.** proof.md §2026-08-31 (l.21824, the scattering channels derived by hand; Ward exact at every level);
§2026-09-02ll (W1, above); §2026-09-02 W3 / H-266 (l.25870, 26776: level-aspect witnesses "contain no pole and no
archimedean term, so it cannot be W"; W1: "a witness whose limit is W needs the archimedean place in the family");
H-283 (l.26943: the level tower's limit is Plancherel). Tom's readings tonight: "we had the pole stuff done already";
"where they vanish is the zeros"; "the 1/L L work in OpenAI showed the identity".

**What is not anywhere yet (the actual open item, unchanged in substance):** a proof that the dual side's contribution
to the η level's own explicit formula is exactly the conductor shift `log p → log|D|` plus a remainder that stays
positive on every window (W1 measured the shift and an `O(log p/√p)` residual for the photon's scattering channels; for
the η row's `Λ_D`, which vanishes below N, nothing is measured yet beyond the zero counts of T2). That is what
`level_explicit` is computing and what would have to be proved.

### 7.14 The connections, in one table (2026-10-24 ~21:30; Tom: "do you have all these connections written down")

Every identity or correspondence between two of the pieces that is established, measured, or stated, one per row.
Status: **T** proved in Lean on standard axioms; **S** Lean with a sorry; **C** Sage/Python computation with receipt;
**P** thesis prose or derivation only; **N** tested negative. "Where" names the file or receipt. Rows marked ★ were
established tonight or corrected tonight.

| # | this | ↔ | that | status | where |
|---|---|---|---|---|---|
| 1 | the level's dual side `D(n) = ⟪P, B(n) W P⟫` | = | the Fricke / Atkin–Lehner involution `W = B_p(p)` acting on CM points by Frobenius `x ↦ −x` | T (fields), C | `CMStripLevel.StripLevel.fricke`, `PhotonLevelCM.levelCoeff_fricke` (T for constructed levels); `DualCancel` (W acts by −x) |
| 2 | the Poisson dual of every Hom lattice `L_ij` | = | the Fricke partner `L_{π(i)π(j)}`, exact isometry, covolume `p/σ₁` | C (exact at 167, all 225 pairs) | thesis `sage/70_poisson_dual_is_fricke.sage`, 2026-07-01 |
| 3 | the photon tower's dual correction `λ^{s−2}Λ_b(2−s)/(X^sΓ(s))` | = | `L(η₀, s−1)` times the conductor power `∝ q^{1−s}Q^{s−3/2}` | T | `PhotonLevelSignal.norm_F_sub_R_le` |
| 4 | the renormalised level `R = F + X^{2−2s}Γ(2−s)/Γ(s)·L_*(2−s)` | → | `L_* = L(η₀)·E`, polar terms cancelling at ε = −1 | T (identities), S (tower existence), C (`|R−L_*|` 1e−4, 1e−8, 1e−12) | `PhotonRenorm`, `photon_renorm.sage` |
| 5 ★ | the η level's zero count to height 40 (39/40/41) | = | the conductor-**108** smooth count (41.6), not conductor p (66–81); trivial row = conductor p | C | `forward_zeros/RESULTS.md` T2 |
| 6 ★ | the η row's D vanishing below `N = p/|D|` | ⇒ | `F(s) = −(D(N₀)/(c·N₀))·((q/N₀)/4π²)^{1−s}·Γ(2−s)/Γ(s)·(1+R(2−s))` on `Re s < −½`: effective conductor `q/N₀ = |D|` (106.4/107.6/107.8); the level's own explicit formula equals L(η)'s term by term, the dual remainder carrying the second comb copy and the Γ-shift (to 1e−5–1e−9) | **T** (`DualConductor.F_eq_conductor_form`), C (3e−13 check) | `BrandtProbe/DualConductor.lean`, `level_explicit/RESULTS.md`, §7.12.10 |
| 7 | the level-p Eisenstein scattering channel's correction to the archimedean phase | = | its own conductor divergence: `|δ_p^± + log p/π| ≤ 3 log p/(π√p)` for p ≥ 4; related to row 6 but a different object (density `−log p/π` per channel vs the level's `−log N₀/2π`) | **T** (`ScatteringChannel.delta_residual_le`), C | `ScatteringChannel.lean`, thesis `sage/277` (W1), `level_explicit` (ix) |
| 8 | D vanishes on the window | ⟺ | the character has `η̄² ≠ 1` (cubic orthogonality `Σ_x η̄(x)² = 0`) | T, C | `DualCancel.B_char_eq_zero`, measured D(n) = 0 at 5003, 20021, 50021 |
| 9 | a CM vector with cancelled dual | ⇒ | no weight on any real character; ζ must come from the photon | T | `DualCancel.main_weight_real_char_eq_zero` |
| 10 | `S(n) = ⟪P_η, B(n) P_η⟫` | = | `6·a_η(n)` for every `n < N = p/|D|` (Deuring window) | C exact (every n, three levels), field | `brandt_rows`, `RowFamily.window` |
| 11 | the Dirichlet inverse of the row on the window | = | the coefficients of `1/L(η)` ("1/L(n)"); its von Mangoldt `(a·log) ⋆ a⁻¹` = `Λ_η` | T | `Window.inverse_window`, `WeilWindow.vonMangoldtOf_window` |
| 12 | the Möbius-inverted η row's smoothed sum | = | OpenAI's c = 0 signal of `1/L(η)` (4.8e−4 … 2.8e−5) | C | `brandt_rows/rows_inverse.py` |
| 13 | the levels' inverses `1/R_k` on `Re s = 3` | → | OpenAI's `1/L(η)`; the shifted signals converge | T | `HalfConnect.SignalTower.signalShift_tendsto` |
| 14 | the forward level `F_k` | → | `L(η)` locally uniformly on `Re s > ½`; zeros right of θ ⟺ eventual level zeros | T | `CMStrip.strip_tendsto`, `StripRow.brandt_rows_zeroFree_iff`, Hurwitz |
| 15 | every level zero | is | within `ε_p` of a zero of `L(η)` / of OpenAI's `L(η₀)`, or above the √q front | T | `FrontStrip`, `StrongFrontExp`, `PhotonFrontAny.photon_zero_pinned_eta0` |
| 16 | the photon (all-ones vector) | = | the Eisenstein eigenvector, eigenvalue `σ₁(n)`; OpenAI's principal row `L(η₀, 6z)`; the pole of `ζ(s)ζ(s−1)` | T | `BrandtTower.photon_eigen`, `PrincipalPhoton.principalRowIntegral_eq_photon` |
| 17 | the photon | = | the one negative direction of the pencil metric, `4q − (q+1)² = −(q−1)²`; cusp space positive by Deligne; inertia `(H−1, 0, 1)` | T, C (167, 5003, 20021, 50021) | `WilsonPencil`, `pontryagin_index` E |
| 18 ★ | the pole | = | the one negative square of the pole-free Weil form, along `cosh(u/2)` (overlap ≥ 0.9998); κ = 1 for ζ, 0 for η, on every span | C (60-digit) | `pontryagin_index` A–C |
| 19 | κ(arch − comb) = 1 on every window | ⟺ | RH (Weil's criterion in Pontryagin form; one allowed non-real pair, taken by the pole) | P (derivation) | §7.12.6 |
| 20 ★ | κ exceeds its RH value | ⟺ | the comb is truncated short of the test functions' reach (doubled windows with the level's comb: κ = 2–8) | C | `pontryagin_index` D |
| 21 ★ | the pencil polynomial `1 − tx + nx²` | = | the generating function `Σ_k p_k(t,n) x^{k−2}` of the Eichler–Selberg weight-k elliptic weights; its positive range `t² < 4n` = Ramanujan; weight 1 is outside it (`p₁ ≡ 0`) | C exact (k ≤ 60), trace formula 240/240 | `weight_aspect` (1) |
| 22 ★ | the Gross-weighted family sum `Σ_f w_f W_{L(f)}` | ≠ | the level's own explicit formula; it has conductor p and is not W_η (the wrong comparison of the night) | C, N | `weight_aspect` (2), corrected §7.12.10 |
| 23 ★ | the level's pencil Π₁ space and the window form's Π₁ structure | have | the same index and the same ghost but **no Gram correspondence**: not with the Hecke orbit of `P_η`, not with the Fricke-dual orbit at the shifted frequency `log(m/N₀)` (distance to `Q_η` 0.88–1.00; the dual part indefinite and fitted away) | C, N | `pontryagin_index` F; `gram_dual` |
| 24 | the local Euler factor `1 − a p^{−s} + p^{1−2s}`, `a² ≤ 4p` | has | both roots on `|p^{½−s}| = 1`; finite products Lee–Yang; GraphRH at every level | T | `PhotonRenorm.heckePoly_ne_zero`, `LeeYangPrimes`, `GraphRH` |
| 25 | the level determinant `det(I − uB_q + qu²)` | = | the product of pencils (Bowen–Lanford); its Plücker relations hold identically (rank one), excluding nothing | T | `BowenLanford`, `Corner.collective_plucker` |
| 26 | off-line zeros of finite symmetric levels | are | collided pairs (an L zero next to a Ward zero of E) above the front, returning to the line as p grows (12/16 → 14/16 → 16/16) | C | `PHOTON_RESULTS.md` l.100–119, §7.12.5 |
| 27 | the Ward factor `E` | = | `∏` Hecke polynomials at 2 and 3 (`a₂ = 0`, `a₃ = 1`), `L_* = L(η₀)·E`; the Ward counterterm `K_∞ = −log(s−1)` | T | `PhotonRenorm.E_eq_photon_div_ward`, `WardGrassmann.frullani` |
| 28 | the Weil archimedean weight | = | the Riemann–Siegel phase velocity `2θ′ + log π`; the throat measure `|Γ(¼+it/2)|²` with Fourier side `1/√cosh` positive definite | T (spectral side open) | `ArchimedeanJoin`, `Throat` |
| 29 | the level's archimedean factor `X^sΓ(s)` | = | the Mellin transform of the dilated heat state; the dilation is unimodular exactly on `Re s = ½` | T | `Archimedean.level_F_eq_mellin`, `norm_dilate_factor_half` |
| 30 | the photon target's `Λ_b` | = | `(1/6)(2/√3)^{−s} Λ_{η₀}(s)`: OpenAI's completed L with conductor 3 | T | `PhotonTargetEta0.completed_eq` |
| 31 | `W_0 + W_η + W_η̄` | = | the Weil form of `ζ_H`, `H = ℚ(ω, ∛2)` | P (derivation) | §7.5 |
| 32 | the η rows' near-band deficit | is | not paid by the pole at N = 185, 463 (unchanged with any pole multiple); nor by the golden pair, the icosian line or the golden census | C, N | `joint_weil`, `pentagonal_rows` |
| 33 | the Jensen polynomials `J^{d,n}`, d ≤ 6, n ≤ 20 | are | hyperbolic for Ξ, Λ_η, and both rows at 5003, 20021; the kernel PF_k fails at finite order as it must | C | `total_positivity` D, A–C |
| 34 | Hermite–Biehler domination of the Fricke pair below Re s = 1 | ⟺ | the zero statement (Phragmén–Lindelöf); vacuous as stated | T, N | `HermiteBiehler.lean` correction |
| 35 | OpenAI's probe with every length free | tops out at | θ* ≈ 0.8749571 (exact LP); 41999/48000 landed; the 31/36 wall retracted (penalty `(M+ℓ−1)/2`) | C exact, T | `full_lp.sage`, `08ed419de`, `GeneralRowNorm` |
| 36 | the pentagonal field ℚ(ζ₅) in OpenAI's probe | gives | theta gain 1/10 (wall ≥ 11/12, under-estimate) and no amplification (`gcd(5,6) = 1`) | T (stale penalty), N | `FieldWall`, `FifthFrequency` |
| 37 | the golden Hecke block at 23, 67, 107, 167, 191, 199 | has | eigenvalues `−φ, φ⁻¹`, `det = −1 = e^{iπ}`, Fricke-odd at 107, 167, 191; golden levels do no better than controls for the archimedean fit | T, C, N | `GoldenPhase`, `weight_aspect` (3) |
| 38 | OpenAI's 7/8 | ⇒ | `|Re ρ − ½| ≤ 3/8` ⇒ `Λ ≤ 9/128` (de Bruijn–Newman, thesis `LambdaWeld`) | T + thesis | `DeBruijnLadder` |
| 39 | the three structural sources of real-rootedness | are | coupling positivity (Lee–Yang), the heat semigroup (de Bruijn–Newman), symmetry (charpoly of a quasi-Hermitian matrix, `B₂(167)` real spectrum proved) | T/P | thesis `RHClose/SpectralDoor` |
| 40 | the thesis's two quasicrystals (E₈→H₄ fold; comma set) | have | no stated link to the Deuring window or the Fricke dual; pentagonal frustration against the comb falsified (H-261) | P, N | `2026-10-24_quasicrystal_strand.md` |
| 41 | the Mellin–Parseval self-convolution of a level on its line | gives | `∫|Ξ_b|² j^{iσ}` at τ = 0, unconditional, blind to off-line zeros | P, N (excluded on Tom's word) | §8, 2026-10-23 |

| 42 ★ | the argument principle on a rectangle | is | a Lean theorem, Mathlib only: `∮ h·logDeriv f = 2πi Σ m_ρ h(ρ)` for entire f nonvanishing on the boundary | T | `ArgumentPrinciple.lean` |
| 43 ★ | the level's finite-height zero sum `Σ_{ρ ∈ zerosIn} m_ρ h(ρ)` | = | `(2πi)⁻¹[right edge (von Mangoldt series = Λ_η on the window) − left edge (dual log-derivative, conductor q/N₀ = |D|) + horizontal edges]`, no assumption left (`a ≤ Aleft`, `b > 9/2`, a zero-free `T` in every unit of height) | T | `LevelExplicit.lean`, `LeftEdge.lean` |
| 44 ★ | the level's finite-height window form `Qlevel(Φ,Ψ)` | = | its zero sum `Σ m_ρ conj(Φ(γ̄_ρ))Ψ(γ_ρ)`; `≥ 0` when the window zeros are on the line | T | `LevelExplicit.lean` |
| 45 ★ | for a symmetric photon level, κ ≤ 1 of the ghosted window form `QΞ − P*P` on a resolving span | ⇒ | every zero below the height is on the line (the per-level certificate) | T (hypotheses listed in §7.12.14) | `PhotonLevelExplicit.lean`, `VisibleZeros.lean` |
| 46 ★ | `Λ_S ≠ 0` on `Re s ≤ Aleft` | from | `‖R(w)‖ < 1` for `Re w` large and `Λ_S(s) = −(√q/2π)^{2−s}Γ(2−s)D(N₀)N₀^{−(2−s)}(1+R(2−s))` | T | `LeftEdge.lean` |

| 47 ★ | RH | ⟸ | a symmetric photon tower whose every level has `KappaOne`: the level's own finite-height window form, ghost removed, has at most one negative square on a resolving span (`riemannHypothesis_of_kappaOne`) | T (inputs: `PreTower` data, `∀ k, KappaOne`) | `KappaRH.lean` |

**The one connection not established**, in the same terms: row 6's "⇒" is measured (row 5) and derived (§7.12.10) but
not proved; what is needed is that the dual side's contribution to the η level's own explicit formula is exactly the
conductor shift plus a remainder positive on every window, uniformly in the level. Rows 17–19 and 23 say what a
mechanism would have to look like (a Gram realisation in the level's Π₁ space with the dual as the archimedean
component); rows 22–23 say the obvious vectors are not it.

**7.12.13 The night's Lean, counted (2026-10-24 ~23:40, wiring report `a94220688`).** Ten Bridge files added, all compiled and
axiom-checked by the parent, no sorry, standard axioms: `BrandtProbe/DualConductor` (the η level's conductor is `q/N₀`
through the Fricke dual), `ScatteringChannel` (W1's bound), `PontryaginPencil` (the Brandt pencil is Π₁, Gram matrices
inherit κ ≤ 1), `PencilGaps` (the pencil wired into every open input it reaches; the diagonal Gram proved equivalent to
the positivity it concludes), `VisibleZeros` (an off-line pair forces a second negative square; κ ≤ 1 on windows below the
front ⇒ visible zeros on the line, against the named shape of L3's output), `LocalWeil` (the one-prime Weil correspondence
exact: pole-paid positivity, the Fricke-odd sector has no ghost, the orbit Gram is the local Weil form, the Fricke-parity
recipe named), `KreinLanger` (the Brandt Hamiltonian and its flow at every level and prime, W's isometries, kernel
matrices of pencil-isometric groups have ≤ 1 negative square, realisation ⇒ positivity / κ ≤ 1), `FreeItems`
(`ArchIntegrable` proved for every test function via Ostmann's digamma strip, `TailTheta` discharged for the chain's prime
sets, `logDeriv_F_conductor`), `Discharged` (the consumers without those two hypotheses), `BrandtProbe/LevelLogDeriv` (the
level's log-derivative is its von Mangoldt series, = `Λ_η` on the window; the dual side's `−log N₀ + logDeriv(1 + R)`). Plus
`PontryaginPencil` and `DualConductor` on the clean toolchain (`brandt_bridge`, 8,941 jobs). **What changed in the chain's
accounting:** two hypotheses that the Oct 23 report carried as open inputs on the Weil-parity and probe chains,
`ArchIntegrable` and `TailTheta`, are theorems; the closed count stays 5 of 126 because every target still carries an
RH-strength input (`WeilCriterion` and the sector positivities; `ProbeBoundsAt`; the `PhotonSplit*` / `UniformCommonProbe*`
family; `LemmaA`; the tower fields). **What changed in the mathematics on the table:** the level's own explicit formula
has both half-planes in Lean (right: its von Mangoldt series; left: the conductor `q/N₀ = |D|`, the Γ pair, the dual
remainder), and the finite statement "κ ≤ 1 of the level's form on windows below the front ⇒ visible zeros on the line"
is a theorem; the two are joined by one missing classical piece, the residue theorem on `Λ_S` over a rectangle with the
tail bound against the visible part (L3 proper). At one prime the Weil form is literally the pencil Gram of the Hecke
orbit; across primes no Gram realisation of the window form has survived measurement (direct orbit, dual orbit at either
frequency or weighting), and the bare existential is Cholesky-equivalent to positivity. The Sage of the night is in
`research/sage_2026-10-24/` (nine runs), each with a RESULTS.md and each recorded in §8.

**7.12.14 L3, the level's own explicit formula, built in Lean (2026-10-24 ~23:50 to 2026-10-25 ~00:50; Tom: "so build L3 the
residue theorem in Lean"; then "are you building Lean into the root with everything or just in isolation to this"; then
"so should we update the live proof and not drop or flatten or condense anything").** This is the full record of the five
files, every theorem with its hypotheses, every finding that changed a statement, and the build. Nothing here is
compressed on purpose; §7.10 tracks L3a–L3e carry the same items as checklist lines.

*Why this piece and not another.* Everything the finite-height explicit formula needs was in the tree by 23:30 except the
residue theorem on a rectangle, which Mathlib (rev `d13f23b7`) does not have: it has Cauchy–Goursat on rectangles
(`Complex.integral_boundary_rect_eq_zero_of_differentiableOn`, `…_of_differentiable_on_off_countable`), the Cauchy formulas on
circles, `dslope`, the `logDeriv_*` algebra, and the divisor machinery (`MeromorphicOn.divisor`, `MeromorphicOn.extract_zeros_poles`),
but no residue theorem, no argument principle, and not even `∮ (s − ρ)⁻¹` on a rectangle. So L3 was split into the classical
piece (L3a), the level's edges (L3b, independent of L3a), the assembly (L3c), the one assumption L3c had to keep (L3e), and the
symmetric-level version that VisibleZeros consumes (L3d). Five Sonnets and one Opus; every file compiled and axiom-checked by
the parent before commit; no sorry anywhere; standard axioms everywhere.

*L3a, `Bridge/ArgumentPrinciple.lean` (Opus, 40 min of a 90-min budget; 524 lines; `import Mathlib` only; commit `1baec33b0`).*
`rectIntegral f z w` is defined as Mathlib's own four-edge boundary expression, so Mathlib's Cauchy theorems apply to it
unchanged; `rect z w = [[z.re, w.re]] ×ℂ [[z.im, w.im]]`, `openRect` Mathlib's open rectangle, `bdry = rect \ openRect`; `z` is the
lower-left corner wherever orientation matters. Theorems: `rectIntegral_inv_sub` (`∮ (s − ρ)⁻¹ = 2πi` for ρ in the open
rectangle, computed edge by edge with the fundamental theorem of calculus for `log`, the left edge using the branch
`log(ρ − s)`, the two half-plane jumps contributing πi each; `HasDerivAt.clog_real`, `arg_neg_eq_arg_sub_pi_of_im_pos`,
`arg_neg_eq_arg_add_pi_of_im_neg`); `rectIntegral_mul_inv_sub` (`∮ h/(s − ρ) = 2πi·h(ρ)` assuming only `∀ x ∈ rect, DifferentiableAt
ℂ h x`, by Cauchy off `{ρ}` applied to `dslope h ρ`, which is continuous at ρ by `continuousAt_dslope_same`);
`rectIntegral_mul_inv_sub_of_not_mem` (the integral is 0 when ρ is outside); `finite_zeros_of_isCompact` (U preconnected, K ⊆ U
compact, f analytic on U with `∃ s ∈ U, f s ≠ 0` ⇒ the zeros of f in K are finite; openness of U not needed) and
`finite_zeros_rect` for entire f; `exists_factor_of_finite_divisor` (V open, f analytic on V with finite order everywhere and
finite divisor support ⇒ `∃ g` analytic and zero-free on V with `f =ᶠ[𝓝 x] (∏_{u ∈ Z} (s − u)^{analyticOrderNatAt f u}) · g` at every
x ∈ V; from `MeromorphicOn.extract_zeros_poles` plus the identity theorem; this is the factorisation the brief feared might
have to stay a hypothesis, and it did not); `rectIntegral_mul_logDeriv_of_factor` (a Finset of points with orders, the
factorisation needed only near boundary points, no ρᵢ on ∂R, g analytic zero-free on R, h differentiable on R ⇒ `∮ h·logDeriv f
= 2πi Σ_{i, ρᵢ ∈ R°} mᵢ h(ρᵢ)`, zeros outside R contributing 0); **`rectIntegral_mul_logDeriv_entire`** and
`two_pi_I_inv_mul_rectIntegral_mul_logDeriv_entire` (f entire, `∃ s, f s ≠ 0`, `f ≠ 0` on `bdry`, h differentiable on `rect`:
`rectIntegral (h · logDeriv f) = 2πi Σ_{ρ ∈ (finite_zeros_rect …).toFinset} (analyticOrderNatAt f ρ : ℂ) · h ρ`; internally,
factorise on a slightly larger open rectangle, then apply the factorised form). Reusable: `rectIntegral_add`, `rectIntegral_sum`,
`rectIntegral_const_mul`, `rectIntegral_congr` (the integral depends only on boundary values), `rectIntegral_eq_zero_of_differentiableAt`,
`logDeriv_sub_const_pow`. Nine `#print axioms` lines, all standard.

*L3b, `BrandtProbe/LevelExplicitEdges.lean` (Sonnet, 14 min; commit `e76913c84`; imports `CMStripLevel`, `DualConductor`,
`LevelLogDeriv`, `FreeItems`; namespace `OAI.Bridge.CMStrip.StripLevel`; `abbrev L.Lam := completed L.coeff L.D L.q`).*
`Lam_differentiable` (from `completed_differentiable` with `q_pos`, `norm_coeff_le`, `dual_bound`), `Lam_analyticOnNhd`;
`Lam_ne_zero_of_large_re` for `7/2 ≤ Re s` (better than the brief's 9/2: it uses the existing `CMWindow.Level.LSeries_ne_zero`,
`|LSeries coeff s − 6| < 6` on `Re s ≥ 7/2`, through `Lam_eq_of_Gamma_ne : Λ = c·(√q/2π)^s·Γ(s)·F(s)` and `F = c⁻¹·LSeries`);
`Lam_not_identically_zero` (witness `s = 7/2`). **`logDeriv_Lam_right`** for `9/2 < Re s`: `logDeriv L.Lam s = Complex.log (√q/(2π)) +
logDeriv Complex.Gamma s − LSeries ⇑(vonMangoldtOf L.levelArith L.levelInv) s` (principal log of a positive real;
`logDeriv_Lam_right_real` with `Real.log`; 9/2 kept because `logDeriv_F_eq_vonMangoldt_levelInv` is the unconditional form).
**`logDeriv_Lam_left_swap`**, for every `s` with no hypotheses: `logDeriv L.Lam s = −logDeriv (completed L.D L.coeff L.q) (2 − s)`
(from `completed_swap` and the chain rule; the Γ hypotheses are not needed because `completed` is entire and `logDeriv` is
`deriv/f`, equal to 0 where `f = 0`). **`logDeriv_Lam_left`** (`N₀`, `hN₀`, `hD`, `Re s < −½`, `Γ(s) ≠ 0`, `Γ(2−s) ≠ 0`, `1 + R(2−s) ≠ 0`,
`hRd`): `logDeriv L.Lam s = Complex.log(√q/2π) − Complex.log((q/N₀)/(4π²)) − logDeriv Γ (2−s) − logDeriv (fun w => 1 + R L N₀ w) (2−s)`,
the `ψ(s)` terms cancelling exactly as sketched; cross-checked independently against `completed_dual_eq_LSeries` and
`logDeriv_LSeries_dual` (both give `−log A + log N₀ − ψ(2−s) − (1+R)'/(1+R)(2−s)` with `A = √q/2π`, and `log A − log((q/N₀)/4π²)
= −log A + log N₀` since `A² = q/4π²`). **`zeros_finite_in_rect a b T`** with no hypotheses on `a b T` (an infinite zero set in
the compact box would have an accumulation point, `Set.Infinite.exists_accPt_of_subset_isCompact`, contradicting
`AnalyticOnNhd.eqOn_zero_of_preconnected_of_frequently_eq_zero` and `Lam_not_identically_zero`). **`exists_rect_boundary_zero_free
a b T₀`**: `∃ T ∈ [T₀, T₀+1]`, `Λ_S ≠ 0` on `Im s = ±T` within `a ≤ Re s ≤ b` (the finitely many zero heights removed from an
infinite interval). `hEdge L a b T h := ∫ x in a..b, h(x + T·i) · logDeriv L.Lam (x + T·i)`, `continuousOn_logDeriv_Lam_horizontal`,
`hEdge_intervalIntegrable`, `hEdge_integrable_of_boundary_zero_free` (both edges `T' = ±T`). No size bound proved; none claimed.
Nine theorems, standard axioms.

*L3c, `BrandtProbe/LevelExplicit.lean` (Sonnet, 5 min; commit `6ba77d4c5`; imports `ArgumentPrinciple`, `LevelExplicitEdges`,
`Bridge.VisibleZeros`).* Corners `llc a T := a − T·i`, `urc b T := b + T·i`; `zerosIn L a b T` the `finite_zeros_rect` toFinset,
`mem_zerosIn_iff` (for `a ≤ b`, `0 ≤ T`: `(a ≤ Re ρ ≤ b ∧ |Im ρ| ≤ T) ∧ Λ_S ρ = 0`). `boundary_zero_free` takes `hhor` (zero-free
horizontal segments, from `exists_rect_boundary_zero_free`, re-exported as `exists_window`) and `hleft` (`Λ_S ≠ 0` on `Re s = a`);
the right edge is automatic for `7/2 ≤ b`; the left edge did not follow as the brief suggested, because `Lam_ne_zero_of_large_re`
is for `completed coeff D q` while the swap needs it for `completed D coeff q`, whose coefficients satisfy only `|D n| ≤ 6 n^{3/2}`
and no `|LSeries − 6| < 6` bound — kept as the explicit assumption `hleft`, discharged by L3e. **`level_explicit_formula`** (`a ≤ b`,
`0 ≤ T`, boundary zero-free, `h` differentiable on the rectangle): `2πi · Σ_{ρ ∈ zerosIn} (analyticOrderNatAt L.Lam ρ : ℂ) · h ρ =
rectIntegral (fun s => h s · logDeriv L.Lam s) (llc a T) (urc b T)`. **`rectIntegral_Lam_edges`**, the signs as Lean checks them:
`rectIntegral = hEdge L a b (−T) h − hEdge L a b T h + i·∫_{−T}^{T} h(b+iy)·Λ'/Λ(b+iy) dy − i·∫_{−T}^{T} h(a+iy)·Λ'/Λ(a+iy) dy` (bottom `+`,
top `−`, right `+i`, left `−i`, counter-clockwise). **`level_explicit_formula_edges`** (`a ≤ b`, `9/2 < b`, `0 ≤ T`, `hhor`, `hleft`, `hh`):
`2πi Σ m_ρ h(ρ) = hEdge(−T) − hEdge(T) + i∫ h(b+iy)·[log(√q/2π) + logDeriv Γ(b+iy) − LSeries Λ_a(b+iy)] dy − i∫ h(a+iy)·(−logDeriv Λ_D(2−(a+iy))) dy`
with `Λ_a = vonMangoldtOf L.levelArith L.levelInv`, `Λ_D = completed L.D L.coeff L.q`. **`level_explicit_formula_edges_conductor`**:
the left edge in the conductor form `log(√q/2π) − log((q/N₀)/4π²) − ψ(2−s) − (1+R)'/(1+R)(2−s)`, with `a < −½` and the `FreeItems`
hypotheses as `∀ y ∈ uIcc (−T) T` assumptions. `level_explicit_formula_simple`, `level_explicit_formula_edges_simple` under
`hsimple : ∀ ρ ∈ zerosIn, analyticOrderNatAt L.Lam ρ = 1` (then `2πi Σ h(ρ)`). **The level's finite-height window form:**
`reflectFn Φ w := conj (Φ (conj w))` (entire when Φ is); `hPair Φ Ψ s := reflectFn Φ ((s−1)/i) · Ψ((s−1)/i)`, centred at `Re s = 1`
where `Λ_S(s) = −Λ_D(2−s)` fixes the level; `hPair_line` (`hPair(1 + γi) = conj(Φ γ)·Ψ γ` for real γ), `hPair_of_re_eq_one`,
`hPair_differentiable`; `Qlevel L a b T Φ Ψ := (2πi)⁻¹ · rectIntegral (hPair Φ Ψ · logDeriv L.Lam) (llc a T) (urc b T)`;
**`Qlevel_eq_zero_sum`**: `Qlevel = Σ_{ρ ∈ zerosIn} m_ρ · conj(Φ(conj γ_ρ)) · Ψ(γ_ρ)` with `γ_ρ = (ρ−1)/i` — the finite-level
analogue of `Σ_ρ conj(φ̂(γ)) ψ̂(γ)`; `Qlevel_eq_zero_sum_online` (all window zeros on `Re = 1` ⇒ terms `conj(Φ(Im ρ)) Ψ(Im ρ)`);
**`Qlevel_self_re_nonneg`** (Φ = Ψ and zeros on the line ⇒ `Qlevel = ↑(Σ m_ρ · normSq(Φ(Im ρ))) ≥ 0`); `Qlevel_edges`. Item (c) of
the brief as docstring only: `Λ_S` does not fit `LevelZeroSum` because its zeros pair `s ↔ 2 − s`, not `s ↔ 1 − s̄`. Fourteen
theorems, standard axioms.

*L3e, `BrandtProbe/LeftEdge.lean` (Sonnet, 4 min; commit `3448c999e`; imports `LevelExplicit`).* `exists_D_ne_zero` / **`exists_first_D`**
(a first nonzero dual index `N₀` with `D N₀ ≠ 0` and `D n = 0` below it exists: if `D ≡ 0` then `completed_dual_eq_LSeries` makes
`Λ_S = 0` on `Re s < −½`, hence everywhere by the identity theorem, against `Lam_not_identically_zero`), `N₀_ne_zero`;
`Rmaj L N₀ n := ‖D n/D N₀‖·(n/N₀)^{−3}`, `summable_Rmaj` (via `≤ (6N₀³/‖D N₀‖)·n^{−3/2}`); **`norm_R_le`** (for `3 ≤ Re w`:
`‖R L N₀ w‖ ≤ (Σ' Rmaj)·(N₀/(N₀+1))^{Re w − 3}`, needing only `hN₀`); `R_tendsto_zero` (`Tendsto (R L N₀) (comap re atTop) (𝓝 0)`);
`exists_R_lt_one`; **`Lam_ne_zero_of_small_re`** (`∃ A, ∀ s, Re s ≤ A → Λ_S s ≠ 0`, for all `Im s`; `A = 2 − max W 3` with `W` the
`exists_R_lt_one` threshold; via `Λ_S(s) = −(√q/2π)^{2−s} Γ(2−s) D(N₀) N₀^{−(2−s)} (1 + R(2−s))`, every factor nonzero for
`Re(2−s)` large); `def Aleft L` (`Classical.choose` of `exists_A_le`), `Aleft_le : Aleft L ≤ −1`, `Lam_ne_zero_of_le_Aleft`;
`hleft_of_le` (`a ≤ Aleft L ⇒ hleft` for every `T`); **`level_explicit_formula_edges_unconditional`** (hypotheses `a ≤ Aleft L`,
`9/2 < b`, `0 ≤ T`, `hhor`, `hh`; `a ≤ b` automatic); **`exists_level_explicit_formula`** (`a ≤ Aleft L`, `9/2 < b`, `0 ≤ T₀` ⇒
`∃ T ∈ [T₀, T₀+1]`, the edge-split formula for every `h` differentiable on the rectangle); `boundary_zero_free_unconditional`.
**The level's explicit formula has no remaining assumption.** Thirteen theorems, standard axioms.

*L3d, `Bridge/PhotonLevelExplicit.lean` (Sonnet, 4.5 min; commit `c710d6e54`; imports `LevelExplicit`, `SymmetricLevels`;
namespace `OAI.Bridge.SymmetricLevels`, `variable (T : SymmetricLevelTower) (k)`).* `evAt Φ s := Φ((s−½)/i)`; `hPairHalf Φ Ψ s :=
reflectFn Φ ((s−½)/i) · Ψ((s−½)/i)`; `hPairHalf_differentiable`, `hPairHalf_line` (at `½ + γi`: `conj(Φ γ)·Ψ γ`), `hPairHalf_of_re_eq_half`,
`conj_gamma` (`conj((s−½)/i) = ((1 − s̄) − ½)/i`), **`hPairHalf_partner`**: `hPairHalf Φ Ψ s = conj(evAt Φ (1 − s̄)) · evAt Ψ s`, exactly the
term `LevelZeroSum.explicit` needs. `QΞ T k a b T₀ Φ Ψ := (2πi)⁻¹ · rectIntegral (hPairHalf Φ Ψ · logDeriv (T.Ξ k)) (llc a T₀) (urc b T₀)`;
`zerosΞ`, `mem_zerosΞ`, `mem_zerosΞ_iff`; **`QΞ_eq_zero_sum`** (`= Σ_{ρ ∈ zerosΞ} m_ρ · conj(Φ(conj γ_ρ)) · Ψ(γ_ρ)`), `QΞ_eq_zero_sum_partner`,
`QΞ_eq_zero_sum_online`, `QΞ_self_re_nonneg`; `comb Φ u := Σ uᵢ Φᵢ`, `evLin Φ s : (Fin m → ℂ) →ₗ ℂ`, `QΞV`, `QΞV_eq_zero_sum`;
**`levelZeroSumΞ … P hres : LevelZeroSum (T.Ξ k) T₀ (Fin m → ℂ)`** with `Q u v := QΞ(comb u, comb v) − conj(P u)·P v`, `vis := zerosΞ`,
`ev := evLin Φ`, `pole := P`, `tail := 0`, `ε := 0`; `vis_zero` (a zero-free boundary puts every zero in the open rectangle, so
`|Im| < T₀`); `levelZeroSumΞ_Q` (`rfl`). **`visible_on_line_of_κ`**, hypotheses exactly: `hent : Differentiable ℂ (T.Ξ k)`, `hne : ∃ s,
T.Ξ k s ≠ 0`, `hab : a ≤ b`, `hT₀ : 0 ≤ T₀`, `hbd : ∀ s ∈ bdry (llc a T₀) (urc b T₀), T.Ξ k s ≠ 0`, `hΦ : ∀ i, Differentiable ℂ (Φ i)`,
`hsimple : ∀ ρ ∈ zerosΞ, analyticOrderNatAt (T.Ξ k) ρ = 1`, `hstrip : ∀ s, |Im s| < T₀ → T.Ξ k s = 0 → a ≤ Re s ∧ Re s ≤ b`, a ghost
functional `P : (Fin m → ℂ) →ₗ ℂ`, `hres : LinearIndependent ℂ (Sum.elim (fun s : {x // x ∈ zerosΞ} => evLin Φ s.1) (fun _ => P))`,
`hκ : ∀ u v, ¬ NegPlaneG (fun u v => QΞ (comb Φ u) (comb Φ v) − conj(P u)·P v) u v`; conclusion `∀ s, |Im s| < T₀ → T.Ξ k s = 0 → Re s = ½`.
It applies `VisibleZeros.visible_on_line_of_noNegPlane` with `hpartner` from `zero_quadruple`, does not use `T.visible_on_line`,
and uses the non-tower theorem because the height `T₀` is free (the tower version forces `T₀ = T.H k`). Reality of the `Φᵢ` is
not needed; `a + b = 1` is not needed (an asymmetric strip fails `hstrip` for the partner zero). **Two findings that changed
the statements.** (i) `LevelZeroSum` cannot encode "no pole": its `resolves` field requires `{ev s} ∪ {pole}` linearly independent,
so `pole := 0` is impossible; hence the ghost `P` is auxiliary data and `hκ` is on the ghosted form `QΞ − P*P`. This is the right
encoding: if `QΞ` is positive semidefinite on the span (RH for the visible zeros) the ghosted form has exactly one negative
square and no negative plane; an off-line pair plus an independent `P` gives a negative plane (the Sylvester argument of
L10). (ii) Route (ii), `Ξ_k` entire: the tower's `analytic : DifferentiableOn ℂ (Ξ k) U` field already excludes a pole at `s = 1`
(`1 ∈ U`), and with `sym` at `0`; the Sage `Ξ_p = ½[Λ_R(s) + Λ_R(1−s)]` does have simple poles at 0 and 1, for which the argument
principle on `s(s−1)Ξ` would give `Q = Σ_ρ − h(0) − h(1)`, with `h(0) + h(1) = conj(A u)B v + conj(B u)A v`, `A = Φ(i/2)`, `B = Φ(−i/2)`,
a rank-2 indefinite piece and not a single square — not formalised. **Per-level checkability from `PHOTON_RESULTS.md`:** `hbd`,
`hsimple`, `hstrip` are checkable per level up to the front (`a = −½, b = 3/2, T₀ = 20` is the box with 16/16 identified zeros at
p = 50021); `hres` is a rank condition needing `m ≥ #zeros + 1`; `hκ` is a Gram-signature test on `QΞ − P*P`. Twelve theorems,
standard axioms.

*The build (Tom: "are you building Lean into the root with everything or just in isolation").* Every one of the night's files
imports Bridge modules that import OpenAI's trunk, so each compiles against OpenAI's objects, and the import graph ties them
to the chain's consumers: `PontryaginPencil → PencilGaps → {Discharged, LocalWeil, KreinLanger}`; `DualConductor → {FreeItems,
LevelLogDeriv, LevelExplicitEdges} → LevelExplicit → {LeftEdge, PhotonLevelExplicit}`; `VisibleZeros → PhotonLevelExplicit`;
`Discharged` restates `ProbeOnly`/`WeilParity` theorems. OpenAI's root `OAI.lean` imports none of the Bridge and is not edited.
There was no Bridge root; now `OAI/Bridge/All.lean` imports every Bridge module (970 imports; generated by `find OAI/Bridge
-name '*.lean' | grep -v All.lean | sort | sed 's|/|.|g; s|\.lean$||; s|^|import |'`; the first version put the docstring before the
imports and failed to parse, corrected), and `lake build OAI.Bridge.All` builds the entire Bridge together with OpenAI's trunk:
13,886 jobs, clean (`lean/scripts/build_all_aggregator_2026-10-24_night.log`; a `lake --dir` run from outside `lean/` trips elan's
toolchain lookup and is not a build failure). The full build of all 993 Bridge + RHProof modules passed at 13,906 jobs, and the
wiring report was regenerated from it (§7.12.13).

*What L3 changes and what it does not.* The level's own explicit formula, which on 10-24 afternoon existed only as a Sage
check (`level_explicit`, zero side = prime side to 3·10⁻¹³), is a Lean theorem at every level with no assumption: the finite-height
zero sum of Λ_S equals the von Mangoldt edge (Λ_η on the window), the dual edge (conductor `q/N₀ = |D|`), and two explicit
horizontal integrals. The level's finite-height window form is literally its zero sum. For the symmetric photon levels the
per-level certificate is a theorem: κ ≤ 1 of the ghosted window form on a resolving span forces the visible zeros onto the line.
What it does not do: it does not bound the horizontal edges (the tail against the visible part, where the front enters), it does
not supply κ ≤ 1 for any level (that is a Gram-signature check per level, and a theorem for all levels would be RH), and the
chain's closed count is unchanged at 5 of 126. The open input of the forward route is now stated against a level whose
explicit formula is a Lean theorem, and the per-level half of it is a finite statement.

**7.12.15 The thesis's Krein space, the Born rule and the Ward identity against tonight's Π₁ (Tom, 2026-10-25 ~01:10: "that's the
exact same as Turok's work, Krein and the ghost space, Born rule or Ward identity; or is the Möbius work I did giving you this
more mechanistically"; "or I thought some of this work was already done").** It was, and it is the same family of structures.
Where it is: `notes/turok_send/email.md` §4 ("The Krein space, and your ghost parity"): the weight-symmetrised `S = D^{−1/2}BD^{1/2}`
at 167, the energy form `[x, y] = ⟨x, Sy⟩` with inertia `(8, 7)`, the Pontryagin space `Π₇` with fundamental symmetry `κ = sign(S)`
(`κ² = I`, `tr κ = 1`), the flip evolution `U(t) = e^{−iSt}` Krein-unitary and commuting with κ, `H² = (3I − B)²` with `[W, H²] = 0`,
the golden pair straddling the sign (`1/φ` positive, `−φ` negative) as the root-number −1 sector, the table `N₊/N₋` over the
four framework levels (`Σ N₋ = 24`, `Σ(N₊ − N₋) = 36`), the seven ghost modes never condensing; `5_cover_email.md`: "Ward identity,
the Born rule, the Krein space, and the gravitational entropy — five readings of one identity"; `RHClose/BrandtUnitary.lean`
("Ward identity is time": the photon the stationary phase `e^{−3it}`); `lean/Framework/Brandt/MobiusFermion.lean` (the primon-gas
fermion number `(−1)^F = μ(n)` on integers and the Atkin–Lehner `U_p` as `(−1)^F` on the Brandt eigenmodes; every framework prime a
Möbius fermion; `μ(144) = 0` Pauli-blocked); `lean/Framework/Brandt/CrossLevelAtkinLehner.lean` (`U_p` an involution with `N₊, N₋,
Tr U_p` framework constants at 167, 197, 263, 349). **What tonight changed in that picture, exactly.** The thesis's indefinite form
is `⟨x, S x⟩`, whose negative squares are the negative Hecke eigenvalues: seven at 167 (`Π₇`), a different number at every level,
with the golden pair split across the sign. Tonight's pencil form `4ℓ·ip − ip(Tℓ·, Tℓ·)` has **exactly one** negative square at
every level and every prime, the photon, because `4ℓ − λ² ≥ 0` is Deligne on the cusp space and `4ℓ − (ℓ+1)² < 0` only for the
Eisenstein eigenvalue; the golden pair sits on the positive side (`8 − φ² > 0`, `8 − φ⁻² > 0`). That is the signature the Weil form
of ζ actually has (one ghost = the pole, `pontryagin_index`), so the pencil is the thesis's Krein space refined to the RH-relevant
index, and it is now Lean at every level (`PontryaginPencil`, `KreinLanger`: the flow is pencil-isometric at every prime, fixes
the photon, commutes with every `T n` and with `W`). The Born rule (`tr A†A`, positivity of the cusp block) is `pen_cusp_nonneg` and
`cusp_hecke_contraction`; the Ward identity (the photon fixed, the pole as the one ghost) is `flowV_photon`, `pen_photon_neg`,
`pen_add_photon_nonneg`. **What the Möbius / fermion work gives mechanistically, and what it does not.** `U_p = W` is the Fricke
involution; the Möbius-fermion sector is its `−1` eigenspace. Tonight's `LocalWeil.pen_frickeOdd_nonneg` is the theorem that
**the fermionic sector is ghost-free**: `W u = −u ⇒ ip(𝟙, u) = 0 ⇒ pen(u, u) ≥ 0`, so the one negative square lives entirely in the
bosonic (`W = +1`, photon) sector. That locates the ghost by parity, mechanistically, and gives `OddSectorPositive`-on-windows
from the named `FrickeParityGram` recipe (untested). It does not give the global `κ ≤ 1` of the level's window form: by the Sylvester
embedding (§7.10 L6) that needs vectors common to all primes reproducing the form, and the parity only says which sector such
vectors' ghost must lie in. **So: already done in the thesis — the Krein space, the ghost parity, the Krein-unitary flow, the
Möbius fermion as `U_p`, all at 167 and the framework levels; done tonight — the same at every level with the index corrected to
one, and the parity theorem for the ghost; not done — the common-vector realisation, which is κ ≤ 1 itself.**

**7.12.16 What the terminal theorem stands on from OpenAI (Tom, 2026-10-25 ~01:35: "but you're building off OpenAI in our open
work").** Traced from `KappaRH.riemannHypothesis_of_kappaOne` down: it ends in `SymmetricLevels.riemannHypothesis_of_symmetricLevels
→ PhotonSector.riemannHypothesis_of_photonTower`, whose proof uses, from OpenAI's tree, only **definitions and identities of the
target**: the Hecke family's trivial character `η₀` and `LFunction η₀`, `HeckeReciprocal.regularizedL` with `regularizedL_eq`
(`(s−1)·L(η₀, s)` off the pole), `HeckeDirichlet.LFunction_eq_dirichlet_product` (`L(η₀, s) = ζ(s)·L(χ₋₃, s)` as a Dirichlet
product with the modulus-1 character), `LFunction_ne_zero_of_one_lt_re`, and Mathlib's `riemannZeta_one_ne_zero`; the step from
`ζ ≠ 0` on `Re s > ½` to Mathlib's `RiemannHypothesis` is ours (`CMTower.riemannHypothesis_of_zeta_ne_zero`, reproved from
Mathlib's functional equation in the clean tree as well), as is Hurwitz (`hurwitz_ne_zero_local`). **Not used anywhere on this
route:** OpenAI's `7/8` / `41999/48000` theorem, their probe, their contract (S1), their signal criterion (S2); `ConnectPhoton`
carries their region onto the levels but the κ chain does not pass through it. The transitive import closure of `KappaRH` holds
3,792 `OAI` modules, 3,730 of them outside the Bridge, because OpenAI's Hecke-family files import their whole library; the
load-bearing content is the handful of definitions and identities above. **The two trees:** the ζ-tower route to RH is stated
against OpenAI's objects for the target by the standing instruction to keep their sockets, and it builds together with their
trunk (`All.lean`); the Brandt forward route for the cubic `L(η)` has the Mathlib-only twin (`brandt_bridge`, 8,941 jobs) that
depends on nothing of OpenAI's but ends at `L(η)`, not ζ. To make the ζ route OpenAI-free, the photon-tower chain
(`PhotonSector`, `PhotonRenorm`'s target `L_* = L(η₀)·E`, `SymmetricLevels`, `KappaRH`) would be ported to `brandt_bridge` against
Mathlib's `riemannZeta` and `DirichletCharacter.LFunction` directly, replacing `LFunction η₀` by `ζ·L(χ₋₃)` from Mathlib; a port
of the same kind as C1–C6, not launched.


---

## 8. Register: negatives, scratch tests, conditional certificates, corrections (by date)

What §§3, 7.9 and 7.10 leave out: the routes that failed, the numbers measured and the certificates that hold only on
unproved inputs. Tags: **NEG** refuted or false as stated; **TEST** a numerical test and its number; **COND** a certificate
conditional on unproved inputs; **FIX** an error found and corrected; **DECISION** a route chosen or shelved. The thesis's
own ledger of negatives (proof.md's H-entries, `SORRY_CENSUS_2026-08-31.md`) is not duplicated here. **The transcript register** `research/notes/2026-10-24_transcript_register_oct19-24.md` (769 lines; sessions e2f0d14e 10-19
17:43 → 10-20 15:31, 73ff28ee 10-20 10:19 → 10-24 09:43, dd43365a 10-23 07:14 → 10-24 11:37; 230 dated items: NEG 130, TEST 52,
FIX 39, COND 33, PROVED 30, DECISION 17; 452 of Tom's messages verbatim; 34 items that exist only in transcripts) is the
primary record for Oct 19–24. The entries below are the headline items; read the register for the rest. Its three headline
negatives: (1) the ½ chain's 18 remaining leaves are all refuted (17 in Lean, `HalfEulerWalls`/`MarginWalls`, the 18th by
exact arithmetic) because the generator kept OpenAI's fixed geometry, and OpenAI's slot replacement stops decaying below
Re s = 3/5 (`principalSlot_add_one_eq`); (2) **the 31/36 wall was retracted**: the long-row penalty is `(M + ℓ − 1)/2`, the
low-side wall is 13/15, the method tops out at θ* ≈ 0.8749571, and the four wall files still carry the stale penalty; (3)
three thesis axioms prove `False` and the exceptional Gram block is not a photon Gram (indefinite kernel). Never run:
the Davenport–Heilbronn controls (10-20 16:34, 10-22 22:30). (The register says the close-pair refinement has no verdict;
it does: `PHOTON_RESULTS.md` l.111–119, entered under Oct 20 below.)

### 2026-10-19 (gap note `OPENAI_QUASI_RH_GAP_2026-10-19.md` §§1–4b; scripts `review_checks_2026-10-19/openai_quasi_rh/`)
- NEG: OpenAI's architecture with row counts at full density-hypothesis strength stops near **0.867 ≈ 13/15**; three
  constraints fail together (`push_boundary.py`). Bits fed into *their* architecture move 7/8 by at most ≈ 0.008.
- NEG §4a: the degree-n theta template has floor `1 − 1/n`: quintic is worse than cubic; `n = 2` has nothing to average.
- NEG §4b: longer theta rows (`low_side_lp.py`, `combined_lp.py`): 31/36 in the current design; averaging the marked moment
  moves the wall to the high side (≈ 0.858), where it needs better-than-density-hypothesis zero counts near ½: circular.
- NEG §4c: the Brandt/Eichler–Selberg family as a probe gives nothing beyond `MoebiusDoor`: the squares supply the counting
  gain, no `1/L(x, η)` comes with it.

### 2026-10-20 (gap note §4c–4u; `research/side_sessions/local_5eddc4d7…/{HARD_LOOK_2026-10-20.md, prolate_gate127/}`; Bridge)
- COND §4g, §4j: every literal 7/8 (483 occurrences, 84 files) swapped to 437/500: `certificate_fails_at_0874` (exponent
  +0.0051 at δ = 97/250, y = 0). The **golden certificate** holds at 8741/10000 on the inputs α = φ/2, c_M = 1/φ
  (`GoldenEndpoint.golden_certificate`) and OpenAI's inputs fail there (`openai_fails_at_8741`); both inputs unproved; the
  exact golden boundary is 0.873993, a degree-8 algebraic number.
- NEG §4h, §4i: α = 5/6 is forced by sextic blindness to sixth powers; a pentagonal step would give 4/5 but
  `FifthFrequency.gauss_fifth_frequency` leaves the residual sextic phase (gcd(5, 6) = 1): no mixed construction. The
  Coxeter-phase / Elser–Sloane sheet prediction is negative (271 split primes, z = −1.15). The wall `m ≤ ½` is the
  functional equation of the plain polynomial, untouched by any copy factor; a perfect single copy moves the boundary by
  0.001. Verdict: the Wick rotation is the engine of OpenAI's row count, not a missing part; missing are α ≤ 0.808 and
  c_M ≥ 0.634.
- NEG §4k (`Ceiling`): each wall is an attained LP optimum (`*_attained`): 583/832, 31/36, 13/15, 6/7, 3/5; `floor_le_bin`.
  The thesis's conditional closes (`ThreeColorHalfClose`, `GoldenHorizonTraceClose`, `KreinColorHalves`) do not consume a strip.
- NEG §4l–4n: under the 5/6 wall needs a power-saving corrected dispersion (κ < 1); the detector's bins are selections by
  zeros, not smooth weights, so the dispersion structure is gone exactly where the wall is. A search of all `thesis_final`
  for photon line / Ward centering / negative moments / ratios / `1/L′(ρ)` / mollifiers: nothing reaches the 5/6 wall.
- NEG §4o, §4p: at Re s = ½, ‖R‖ = ‖A‖ and `1/(1 − R)` is uncontrolled; the Euler clause is no constraint above 2/3; below
  7/8 the only wall is the probe. Better counts alone stop at 0.842, floor cancellation alone ≈ 0.83, both ≈ 0.74 (then the
  theta-row wall). Every Euler route in the thesis tree is per-prime; the two global clauses are unreached.
- NEG §4q: the ch9 CM motive forgets the frequency (`gauss_cube_mulShift`): the cube erases the phase χ(a)⁻¹ the probe rows
  are built on; ψ₂₇ has infinity type, outside OpenAI's `Character` family. No fit.
- NEG §4r, §4s (`MotiveEuler`, `LowContour`): the motive is the Euler clause's 2/3 wall (defect ≤ 4N^{−min(6θ−2, 1+θ)},
  the motive's own factor stops at θ = 2/3 = the edge Re w = 1 of its critical strip); `coordR_bound_sharp`: OpenAI's `R`
  bound is false below 27/80.
- NEG, FIX §4t, §4u (`TeethFit`, `TeethContour`): with the moved contour σ₀ ≥ 29/40 for every contour, floor and count;
  correction: 31/36 from the low side alone (`low_side_wall`, attained at l_x = 5/16, l_y = 11/16); the Lean `Design` carries
  an optimistic row-norm term, so the 583/832-type statements hold conditionally on the row norm with z_a = 0.
  **Retracted 2026-10-21 (register, 73ff28ee): "The 31/36 was wrong."** `GeneralRowNorm.long_dual_breaks_row_norm`: once
  `M + ℓ > 1` the long-row penalty is `(M + ℓ − 1)/2`, not `(M − 1)/2` (`thirtyone_design_penalty`: the 31/36 design sits at
  37/36). The low-side wall is **13/15**, and the exact LP of OpenAI's full Part II system (`full_lp.sage`, PPL, ℚ certificate)
  tops out at θ* ≈ 0.8749571 with every length free (gain 4.3·10⁻⁵ over 7/8). `Ceiling`, `TeethFit`, `TeethContour` and
  `FieldWall` still carry the stale penalty and/or the marked loss `(1 + ℓ − 2M)/8`, so their walls 3/4, 29/40, 2455/3328,
  31/36, 43/48, 11/12, 143/144 are **under-estimates**; the monotonicity in the theta gain (`theta_gain_wall`) survives. The
  fix to the four files was proposed on 10-21 00:32 and never made. Only `PhotonGainTest` imports them.
- NEG `DualCancel`: a CM vector with cancelled dual carries no weight on any real character, so ζ, ζ_K must come from the
  photon (Eisenstein) sector. `CMStripLevel` scope: trivial-character levels have D = S on the window and the dual carries
  p^{1−σ}: they do not reach ζ.
- TEST (`prolate_gate127/*_RESULTS.md`): Fricke identity exact at ε = −1 (2e−16) and wrong at ε = +1 (0.71–0.76); exactly
  one choice of Frobenius-fixed CM point and sign passes, every other is wrong at order 1; window S(n) = 6a_η(n) exact
  below n = 11, 47, 187, 469 (D = −108) and 7, 22, 83, 206 (D = −243); AFE split-point independence 8.5e−25 … 4.6e−20;
  complex-time shift un-hides the zeros OpenAI's Gaussian hides by e^{−γ²} (`TIGHTEN`); six levels p = 1013 … 200003:
  the critical exponent converges to ½ (`LARGE_LEVELS`); Gate 127: throat Jacobi b_n = √(n(n − ½)) exact to n ≤ 59, 127's
  Lanczos failure is the grid not precision, `dim(Sonin) = 2 = N₋` does not appear (one negative eigenvalue from N = 100
  to 800); the ω cell split exact below p/3 (`OMEGA_CELL`); `Ξ_p` 16/16 on the line at p = 50021 are the known low zeros.
- TEST (`PHOTON_RESULTS.md`, the per-level certificate of the symmetric photon level Ξ_p on [−½, 3/2] × [0.3, 20]):
  p = 5003: 12 sign changes on the line vs 16 zeros in the box (4 unaccounted); 20021: 14/16; **50021: 16/16, every zero
  identified** as a Ward zero of E at 3 (1.14, 4.54, 6.85, 10.25, 12.56, 15.96, 18.33), of E at 2 (2.22, 6.75, 11.28, 15.81),
  of L(χ₋₃) (8.03, 11.23, 15.67, 18.23) or of ζ (14.09). Refinement (step 0.004 + local boxes): at 5003 the pair
  L(χ₋₃) 11.25 / E₂ 11.33 has **collided and sits off the line** (2 zeros in the box, 0 on the line), above the front at 5.2;
  at 20021 that pair is back on the line (11.248, 11.332) and the pair 15.70/15.86 is off, above the front at 10.5; at 50021
  both pairs are on the line. So the off-line zeros of finite levels are collided close pairs (a global L zero next to a
  local Ward zero) above the front, separating back onto the line as p grows. Tom's "zeros moving to ½" is this data.
- DECISION (`HARD_LOOK_2026-10-20.md`): the seven open targets (`photonTower_exists`, `renormalizedTower_exists`,
  `photonSignalTower_exists`, `photon_towerZeros_exists`, `symmetricLevelTower_exists`, `LemmaA`, `UniformCommonProbeAt ½`)
  are each "there exist approximants with property P" with P on the limit = RH; the constant tower meets every axiom but
  the on-line field, which is RH; "the missing link is the passage from a proved per-level property to the global zeros …
  the thesis's transport statement, in Bridge form. It is not in what is built."

### 2026-10-21 to 23 (`research/side_sessions/local_98df055e…/agent_*.md`, `euler_half/README.md`; `local_5eddc4d7…/{PROOF_MAP, INVENTORY_BRIDGE_2026-10-21}.md`; `lean/scripts/wiring_report.txt`)
- NEG (`HalfEulerWalls`, agent_half_euler): the six ½-Euler leaves of the generated ½ chain refuted in Lean with explicit
  witnesses (e.g. Q = 10⁴, A = −1, η = 0: ‖U − 1‖ ≥ 1/4 against ≤ 0.024; Q = 4, A = 19/20: `regionMarked = 95/4 > 16`);
  mechanism: the slot replacement leaves `B·R` with no extra q, `|slot + 1| ≈ Q^{3 − 5 Re s}`.
- NEG (agent_sweep_3): 12 of the 13 non-Euler leaves false as stated (closed-form witnesses), the 13th redundant: **all 19
  leaves of `riemannHypothesis_half_motive` are refuted or redundant**; the generator shifted thresholds but kept OpenAI's
  geometry (17/48, 499/4000, 5747/12000, d = 13/16). Nothing in the 58 Bridge files proves, refutes or reduces any of the
  16 provider-less inputs. **Three thesis axioms are inconsistent** (`GraphRH.deligne_bound`, `LeeYang.lee_yang_circle_theorem`,
  `GramPoints.gramPoint_exists_unique`), so every thesis theorem consuming them is vacuous; `RHProof`'s RH-bearing objects
  are opaque axioms (68 in all; `RHProof.Main.riemann_hypothesis` rests on 7).
- TEST (`euler_half/README.md`): the motive product is `L_S(3.7.b.a, 6s)`, critical line Re s = 7/12; OpenAI's continued
  correction vanishes at s₀ = 7/12 + 1.08503i, so the strict clause 1 fails for the probe's own correction
  (`strict_clause_fails`); no common zero of ζ_K and L(f, 6s) up to Im s = 50 (min |ζ_K| = 0.0419 over 328 zeros). The
  docstring claim `K_exc(i, j) = ⟪P row_i, P row_j⟫` is false on OpenAI's objects.
- `DescentBMotive.beta_le_descB`: 9 sorry leaves (was 15). Oct 23 wiring report: 60 theorems, 1 closed
  (`TailOpenAI.beta_le`); `riemannZeta_ne_zero_photon`'s leaves are exactly `high_band`, `photon_time_split`.
- DECISION (`gen_half.py`, `gen_photon_high.py`): parametric copies of OpenAI's chain abandoned (§6 rule 4a).
- NEG/TEST (register, Oct 20–21): exact boundaries: OpenAI's σ₀* = 0.874957200615 (root of `s² − (46809/25840)s +
  15245321/18604800`, binding at x = ½, δ = 0.387); golden 0.873993452207 (irreducible quartic over ℚ(√5)). Variable
  geometry / Ricci flow cannot beat the LP optimum (every constraint linear in four log-lengths, mixtures convex).
  `PhotonGainTest`: n-th power symbols collide ≤ P^{1/n} times, untwisted rows collide every time; floors 13/15, 374/457
  (κ = ½), 3/5. `LemmaA` as stated forces simple zeros. Fermionic prime gas in the `LemmaA` slot gives only the trivial
  bound (‖v_P‖² ~ P log P). The Grassmann product has a degree-2 Plücker defect (not a Grassmannian point).
- NEG (register, 10-24 08:15): Φ_x(j) = C_j(1 + 2ix) must take negative values near every zero height, so the identity
  routes give no sign. `PhotonSplitAt θ c`, `PhotonSplitMotiveHalf` are vacuous when β ≤ θ and at θ = ½ equivalent to β ≤ ½.
  Krein has no Lean theorem; `WardBounded` is RH-equivalent by its own docstring.

### 2026-10-24 (this session; `research/sage_2026-10-24/*/RESULTS.md`; `research/notes/2026-10-24_*.md`)
- FIX: `cusp_bound_all` at n = 0 unprovable (Sonnet counterexample); every statement restricted to `0 < n`.
- FIX: `inverse_window_bound` with exponent `n^{k+2}` false (a = δ₁ + Cδ₂); replaced by the proved `inverse_window_bound_poly`.
- NEG: `HBDominant L θ` false for every θ < 1 (‖Λ_D‖ = ‖Λ_S‖ on Re s = 1); reflected across θ it is Phragmén–Lindelöf-
  equivalent to the zero statement: a restatement, not a mechanism (`hb_region/RESULTS.md`: fails at every level for σ < 1;
  holds on Re s > 1 with ratio maxima 0.956, 0.942, 0.934).
- FIX: `WindowPositive` support halved to |u| < (log N)/2 (`conv g g` reached n < N²).
- FIX: "sum of the three row forms = 3 × cell diagonal" (brief) wrong: it is the Weil form of ζ_H, H = ℚ(ω, ∛2).
- NEG: the Bridge header's "thesis receipt 193 Hasse–Weil product" cites an unsaved, unchecked, divergent computation.
- TEST (`brandt_rows`): window identities exact; `G₁(n) = 6Σ_{d|n} χ₋₃(d)` fails first at n = 3; the table fails first at
  the first integer ≥ p/108 (47, 186, 464).
- TEST (`forward_zeros`): η rows' cusp theta positive and log-concave; the trivial row is self-dual with all zeros on
  Re s = 1 (Pólya) but `log θ` is not concave in t (fails on [0.073, 39.2], max (log θ)″ = 49); the η row's even part is
  bimodal, not log-concave (fails on |u| < 0.378); **Lee–Yang fails** (coefficients on n ≡ 1 mod 6); inside the front the
  zeros sit at ½ + iγ_η to 1e−7.
- NEG (`joint_weil`): the pole is nearly orthogonal to the η rows' near-band deficit; unpayable at N = 185, 463 ("pole
  multiple needed" = ∞); the deficit grows with the span (6-dim thesis span vs 16-dim cosine span); Comb_η has signature
  (3, 3); a rank-one pole covers at most one negative window cell. The ∀-window payment is false (thesis ledger 07-04,
  receipt 165).
- NEG (quasicrystal reading, bit 13): two unjoined quasicrystals; no Dyson/Meyer statement; no link to the Deuring window or
  Fricke dual; thesis H-261 pentagonal frustration falsified; BRS ruled out; the 167 jitterbug retracted; no Lean.
- NEG (grassmann cluster): every transfer of the charpoly / Bowen–Lanford determinant into the strip is an axiom or named
  Prop; H-283 "zero-free by construction" is per-prime.
- NEG (archimedean cluster): no standalone L(η) Weil form anywhere in the thesis; "no theorem covers M₀ = 0 windows"; the
  pole-outside `WindowCertificate` is unfillable; `payment_mirror` superseded/refuted (receipt 169).
- NEG (`pentagonal_rows`, bit 13): golden pair, icosian photon line and golden-census CM rows added to the joint Weil form:
  none pays the η near-band deficit through a pole (η deficit unchanged to three digits with any pole multiple); (a) and (c)
  pay the thesis span with their own pole-free blocks, (b) worsens it; cosine span keeps a small unpayable residual at N = 463.
- TEST/NEG (`pontryagin_index`, §7.12.6): the conserved index. κ(arch − comb | span) = 1 for ζ and Z₀, 0 for η, η̄, 1 for
  ζ_H on both spans at N = 46, 185, 463, 60-digit confirmed; the negative eigenvector is the mirror mode cosh(w/2) (overlap
  ≥ 0.994); κ exceeds its RH value exactly when the comb is truncated short of the window's reach (doubled windows with
  the level's comb: κ = 2–8). Pencil metric inertia (H − 1, 0, 1) at p = 167, 5003, 20021, 50021, q = 2, 3 (exact at 167,
  5003). **Gram realisation of the window form by level vectors: none** (d = 0.95–1.00 literal; bilinear nearest the comb
  at 0.15–0.43 but indefinite). Same index, same ghost, no correspondence; the archimedean term is absent on the level
  side (W1). Track K2 not justified; K3 open.
- NEG (standing, from 2026-10-23, restated 10-24 on Tom's word "we've gone the Mellin"): the Mellin–Parseval
  self-convolution of the level on its line, `M_j(1 + iτ) ≈ (1/2π)∫ Ξ_b(σ)Ξ_b(τ − σ) j^{i(σ − τ/2)} dσ`, gives at τ = 0 an
  unconditional positivity `∫|Ξ_b|² j^{iσ}` that holds with or without RH; not to be re-run.
- NEG (`brandt_lp`, §7.12.12, done): lifting OpenAI's contract onto the Brandt rows gives θ = 1 under Deshouillers–Iwaniec
  (exact ℚ certificate `θ ≥ (1+s)/2 + r(½ − z)`, z ≤ ½); θ as a function of the sieve exponent is `(1+s)/2`, and every target
  below 1 needs `s < 1`, below the sieve's diagonal; the window and the dual exclude each other; the symbol floors do not
  apply but the dimension wall is stronger; `brandt_low_bound`'s sorry is RH-strength; the gap note §4c verdict stands.
- TEST (`level_explicit`, §7.12.10, done): the η level's own explicit formula equals L(η)'s term by term (3e−13 check at
  σ = 1); conductor `p/N₀ = |D|` exact (106.4/107.6/107.8); Γ pair differs by `(1−s)`; the dual remainder `1 + R(2−s)` carries
  the second comb copy and the Γ-shift; zeros of Λ_S at Re s ≈ −7.5…−8.6 violate `TowerProbe.visible_zero_le`'s `0 ≤ β`;
  the band −3 < Re s < −0.99 uncertified; W1 is a related but different object (correction of §7.13's wording).
- NEG (`gram_dual`, §7.10 K2′, 20:00 EDT): the Gram candidate with the Fricke-dual orbit at frequency `log(m/N₀)` does not
  reproduce `Q_η` (0.88–1.00) or `Arch_108` (0.98–1.00); the dual part is indefinite and 100–900× the direct part; controls
  behave. The Gram route is closed for the dual as well; K2 stays closed.
- PROVED (Lean, 2026-10-24 ~23:50 to 2026-10-25 ~00:50, §7.10 L3a–L3e, §7.12.14): `ArgumentPrinciple` (the residue theorem on a
  rectangle, Mathlib only), `LevelExplicitEdges`, `LevelExplicit` (the finite-height explicit formula and the level's window
  form = its zero sum), `LeftEdge` (no assumption left), `PhotonLevelExplicit` (`visible_on_line_of_κ`, the per-level
  certificate). `Bridge/All.lean` aggregator; `lake build OAI.Bridge.All` 13,886 jobs clean. Two agent findings that changed
  statements: `LevelZeroSum` cannot encode "no pole" (ghost functional explicit); the tower's `analytic` field makes `Ξ_k`
  pole-free while the Sage `Ξ_p` has poles at 0 and 1 (the `s(s−1)Ξ` variant adds a rank-2 piece, not formalised).
- PROVED (Lean, 2026-10-24 ~22:00–23:35, §7.10 tracks L3 (prime side), L4, L5, L6, L8, L9, L10, L11): `PontryaginPencil`,
  `PencilGaps`, `VisibleZeros`, `LocalWeil`, `KreinLanger`, `FreeItems`, `Discharged`, `LevelLogDeriv`; the clean-toolchain
  ports. `ArchIntegrable` and `TailTheta` discharged. Wiring report 2026-10-24 night: 126 targets, 5 closed (unchanged in
  count), the discharged hypotheses gone from the primed consumers. Full Bridge + RHProof build 13,906 jobs clean.
- PROVED (Lean, Sonnets, §7.10 track L1–L2, 2026-10-24 ~21:55): `BrandtProbe/DualConductor.lean` (`F_eq_conductor_form`:
  the η level's conductor is `q/N₀`, on `Re s < −½`; `completed_swap`; the dual Dirichlet series) and `ScatteringChannel.lean`
  (W1's bound `|δ_p^± + log p/π| ≤ 3 log p/(π√p)`), both no sorry, standard axioms, compiled by the parent.
- FIX/TEST (`total_positivity`, §7.12.11, done): the author's framing "RH = the Pólya kernel is PF∞" was wrong (a PF∞
  kernel's transform has no zeros); every kernel fails at a small order as it must (Φ at PF₅, L(η) and the η rows at PF₄,
  the trivial row at PF₃; the η rows' failure is L(η)'s own shifted by ½ log N). The correct total-positivity form is the
  Toeplitz/Jensen hierarchy (ASW/Edrei): all 126 Jensen polynomials hyperbolic and Toeplitz minors ≤ 6 nonnegative for
  Ξ, Λ_η and both rows at 5003, 20021: consistency, not a mechanism. Recorded: the amplituhedron is not in the thesis
  (3_synthesis l.1051); Plücker relations alone exclude nothing (`Corner.lean`).
- FIX (2026-10-24 ~20:45, Tom): `weight_aspect` item (2) compared the family sum `Σ_f w_f W_{L(f)}` (conductor p) with
  `W_η`, not the level's own function. `forward_zeros` T2 shows the η level's zero count (39/40/41 to height 40) matches
  conductor 108, the trivial row's (65/74/80) conductor p: the Fricke dual's vanishing window cancels `log(p/N) = log 108`
  … i.e. the effective conductor of the η level is `p/N = |D|`. The archimedean place of L(η) is on the level, carried by
  the dual side. K3 reopened; `level_explicit/` test launched. **Already done before tonight and not connected:** thesis
  W1 (2026-09-02ll: level-p scattering channel = its own conductor divergence `−(log p)/π + O(log p/√p)`, closed form,
  theorem-grade); Bridge `PhotonRenorm` (dual side subtracted, polar terms cancel at ε = −1), `SymmetricLevels` (the
  Γ-factor and conductor normalisation as the zero-free `g`), `TowerProbe` (the level's own explicit formula); Sage:
  thesis `70_poisson_dual_is_fricke`, `12`, `247`, `198`, `211`, `277`, `371`; Bridge `photon_renorm(.signal).sage`,
  `afe_test/afe_zeros.sage`, `photon_xi_count/local.sage`.
- NEG (`weight_aspect`, §7.12.10, track K3, done, **for the family sum only; see the FIX above**): the pencil is exactly the Eichler–Selberg weight kernel (symbolic, k ≤ 60;
  trace formula 240/240), but weight 1 is not in it (`p₁ ≡ 0`); no nonnegative combination over k ≥ 2 reproduces `arch108`
  (residual ≥ 0.075, all weight at k = 2); `arch108` is the k = 1 kernel; `W_row/6 − W_η ≻ 0` and grows with p (conductor
  term = log N to 0.007); **golden primes do no better than controls** (167: 0.1697 vs 173: 0.1724; one smooth curve in
  log p). The archimedean place of L(η) is outside the Brandt family at every weight.
- DECISION: `RowSieve`, `brandt_low_bound`, `brandt_high_bound` shelved; the inverse-probe design replaced by the forward
  route (§7.9). Pending here: pentagonal rows (`pentagonal_rows/`), the transcript register.
