# exp_fricke_parity: does the Fricke parity carry the ghost and the conductor? (proposal, written before any run)

Date 2026-10-26. Scratch only: everything is written to this folder; `rh-lean/` and `new-physics/` are read-only.
Hint source: the hints register `scratchpad/hints/hints.md`, section (C), item **C3** (built on H35, with H33, H53).

## The hint, quoted

Register C3, verbatim (Tom's and the record's words as the register quotes them):

> **C3. The Fricke parity carries the ghost and the conductor (H35, with H33, H53)**
> W1: "The ENTIRE log-conductor divergence lives in the Fricke-EVEN (trace) channel; the Fricke-ODD (Atkin–Lehner −1) channel is
> asymptotically NEGLIGIBLE." LP l.3012: "the fermionic sector is ghost-free". Tom: "or is the Möbius work I did giving you this more
> mechanistically". The recipe `FrickeParityGram` is defined in Lean (`LocalWeil`) and has never been evaluated (LP l.1833). Untouched.
> - **QUESTION:** At p = 5003 (N = 46) and 20021 (N = 185), split the η level's window data by the Fricke involution `W = B_p(p)` ...
>   (a) Does the odd-sector window form of L(η) equal `c·pen(orbitVec g, orbitVec h)` for a Fricke-odd row (the `FrickeParityGram`
>   recipe, odd window test functions, orbit `ℓ^j < N`, ℓ = 2, 3), up to one positive scalar? (b) In the η level's own explicit
>   formula, is the conductor term `log N₀·ĥ(0)/2π` carried entirely by the W-even part, as W1's sum/difference channels are for the
>   Eisenstein scattering?
> - **HYPOTHESIS:** (b) yes, as W1's channel law; (a) the record expects it to fail "for the W1 reason" (LP l.1814), so the content is
>   whether the parity split leaves the odd sector closer to a pencil Gram than the unsplit forms were (relative distance after the
>   scalar fit, against `pontryagin_index` F's 0.77–1.00 and `gram_dual`'s 0.88–1.00).
> - **WHAT WOULD REFUTE IT:** (b) the conductor term splitting between parities in proportion to their dimensions; (a) odd-sector
>   distance at the random-vector control level (≥ 0.7) at both levels.
> - **NODES:** `RH_LocalWeil_pen_frickeOdd_nonneg`, `RH_LocalWeil_pen_orbit_eq`, `RH_LocalWeil_orbitGram_posSemidef_of_photonFree`,
>   `RH_CMStrip_F_eq_conductor_form`.

The hints it cites, in the register's words: **H35** (W1 §2 "Bonus structural finding" + LP §7.12.15 "the fermionic sector is ghost-free:
`W u = −u ⇒ ip(𝟙, u) = 0 ⇒ pen(u, u) ≥ 0` … gives `OddSectorPositive`-on-windows from the named `FrickeParityGram` recipe (untested)";
Tom 10-25 ~01:10 "or is the Möbius work I did giving you this more mechanistically" — the Möbius fermion is `U_p = W`).
**H33** Tom 10-20 14:39 "the twisted vector is the throat"; LP l.906–912 "the dual is also the carrier of the archimedean place";
status "the literal comparison … was never made". **H53** Tom 10-24 ~22:30 "shove it into our gaps and see"; `PencilGaps`:
"X is a pencil Gram" ⟺ κ(X) ≤ 1; "the one untested recipe `FrickeParityGram` is H35".

## What I read before designing (end to end unless noted)

`hints.md` (all 742 lines); LIVE_PROOF §7.12.6, §7.12.10 (incl. the 10-24 ~20:45 correction and the `level_explicit` result);
W1 note `W1_archimedean_witness_2026-09-02.md` (all); `LocalWeil.lean`, `WeilParity.lean` (all), `WeilWindow.lean` (`weilOf`,
`primeTermOf`, `archTermOf`); `level_explicit/RESULTS.md` §B–C; `gram_dual/RESULTS.md` (A–D); `pontryagin_index/mp_window.py`
(all) and `mp_window_46.log`; `exp_hecke_generator/{proposal,RESULTS(verdict, D, runtimes),build_level.sage,hg_common.py(first 250
lines)}`; Sage's `quatalg/brandt.py` (`_brandt_series_vectors`, `_ideal_products`) to reproduce the Brandt-matrix convention.
The 277 instrument was not re-run (W1's closed form is already a Lean theorem, `ScatteringChannel`).

## Two facts that fix the design (derived before any run; checked numerically in Part 0)

Write `e = U^{1/2}P_η` (Eichler-orthonormal coordinates, U = diag(u)), `S(n)` the Eichler-self-adjoint Hecke operator, W the Fricke
involution (a class permutation commuting with every S(n), u∘W = u), `e_± = (e ± We)/2`, and the sector rows
`s_±(n) = ⟨e_±, S(n)e_±⟩`. Since W commutes with S(n) and is self-adjoint, the cross terms vanish and

  **S(n) = ⟨e, S(n)e⟩ = s_+(n) + s_−(n),   D(n) = ⟨e, S(n)We⟩ = s_+(n) − s_−(n).**

So the level's own row S is the *trace* over the two Fricke sectors and its Fricke dual D is the *W-weighted trace* (the difference).
D(n) = 0 for n < N₀ (level_explicit) means **s_+(n) = s_−(n) = S(n)/2 for every n < N₀**: on the window both sectors carry the
same row, L(η)'s comb, half each; ‖e_+‖ = ‖e_−‖ (D(1) = 0). Each sector's own Dirichlet series `Λ_± = Λ_S ± Λ_D` is self-dual
(Λ_S(s) = Λ_D(2−s) gives Λ_±(2−s) = ±Λ_±(s)) with the full Γ-factor and conductor p. On Re s = 1, Λ_±(1+it) = 2Re Λ_S, 2i Im Λ_S:
their zeros interlace and each has the conductor-p count. The −log N₀ that turns p into p/N₀ = |D| in the level's formula is the
leading log-derivative of D = s_+ − s_−: it belongs to the *difference* of the sectors, not to either one.
**Prediction for (b), stated now: refuted.** The conductor term is in both sectors equally, and its cancellation is in neither.

Second: in the Weil form the two parities are those of the test function (`weil_parity_split`, s ↦ 1 − s). For odd g the pole term
is `−2(∫g sinh(u/2))²` (it enters the pole-free form with the *positive* sign), for even g it is `+2(∫g cosh(u/2))²`. So for ζ and
Z₀ the one ghost is in the even test-function sector by construction, the odd sector is ghost-free with margin; the conductor term
`log q·(g⋆g̃)(0) = log q·‖g‖²` is in both parities. On the Brandt side the photon is W-even (W𝟙 = 𝟙) and W P₀ = P₀ (trivial row),
so its ghost is W-even by construction, and **P_η is photon-free: neither W-sector of the η orbit has a ghost.**

Third, a rank fact about the Lean recipe (this decides (a) independently of any coefficient choice): in `FrickeParityGram` the right
side is `c·pen(x_g, x_h)` with `x_g ∈ span{T(ℓ^j)P_r : j < M}`, `ℓ^j < N`, so M ≤ ⌊log(N−1)/log ℓ⌋ + 1 (= 6 for ℓ = 2, 4 for ℓ = 3 at
N = 46; 8 and 5 at N = 185). For any k odd window test functions the matrix `[Q_η(g_a, g_b)]` would have rank ≤ M. If Q_η restricted
to the odd window span has more than M eigenvalues resolved away from 0, `FrickeParityGram` is **false at that level for every
Fricke-odd row, every c > 0 and every coefficient map** (the map is existential data in Lean, so this is the only uniform statement).
With the coefficient map left free and k ≤ M the recipe is a tautology (Sylvester; `PencilGaps`), so any distance number for the
recipe means something only with a coefficient map fixed in advance from the explicit formula (below).

## Objects and spans (exact)

**Levels.** p = 5003 (N = 46, N₀ = 47) main; 1013 (N = 9, N₀ = 10) and 167 (N = 1, module-level only) supporting; 20021 (N = 185,
N₀ = 186) if the budget allows (BrandtModule(20021) builds in ~16 s per the pencil_level log; W known on the CM cells only, from
M(p) restricted to the CM columns; the left-order pairing of find_v is not used).

**Brandt data.** Rebuilt in Sage from `BrandtModule(p).right_ideals()` with Sage's own convention (`_brandt_series_vectors`):
column b of M(n) = theta series of `L_i · conj(L_b)` over all classes i, B(n) = M(n) diag(u)^{−1}; computed only for the columns b in
the CM cells (D = −108, from the `exp_hecke_generator` caches; 20021: cells [25, 32, 1209] from `pencil_level_20021_numeric.log`,
verified by S(n) = 6a_η(n) on the window) and in a control set R (one W-fixed class and one W-pair, random, seeded 20261026), to
K = N₀·N (2162 at 5003, 90 at 1013, 34410 at 20021). Gate: the recomputed columns reproduce the cached B_q (q ≤ 43) exactly, and S(n),
D(n) reproduce `brandt_rows` G[1,1], `D` (5003, 20021) to the cache range.

**Rows.** P_η = Σ_k ω^k e_{x_k}; W P_η = phase·P_η̄ (phase 1 at 5003, ω at 20021 per gram_dual); e_± = (e ± We)/2.
Control row P_R = e_a + ω e_b + ω² e_{Wb} (a W-fixed, b ↔ Wb), same W-structure as the CM row, random classes.

**Window side** (adapted from `mp_window.py`, read in full; mpmath, dps 40, two quadrature levels, inertia counted at 10× the level
difference). L = log N, β the same smooth bump, δ = min(L/4, ¼).
* even span (as before): g_k = cos(2πkw/L)β(w), k = 0..15;
* **odd span (new):** g_k = sin(2πkw/L)β(w), k = 1..15 (C^∞, compact support in |w| ≤ L/2, odd: `IsTest`, the hypotheses of
  `OddWindowPositive` / `FrickeParityGram`).
Forms on each span: Nm = A(0) (L² Gram), arch108, archζ, comb_η, comb_Z₀, comb_ζ, Q_η = arch108 − comb_η, Q_Z₀ = arch108 − comb_Z₀,
Q_ζ = archζ − comb_ζ, pole moments M0 = ∫g cosh(w/2) (even), S0 = ∫g sinh(w/2) (odd), W_ζ = Q_ζ + 2M0M0ᵀ (even), Q_ζ − 2S0S0ᵀ (odd).
The cross-parity block is identically zero (A_{even,odd}(t) is odd in t; `weil_parity_split`) and is not computed.
For the recipe comparisons A_kl(t) at t = log n, log(m/N₀) is computed in float64 by trapezoid correlation on a fine w-grid (the
integrand is C^∞ with compact support) and gated against the mp comb matrices (relative 1e−8).

## Measurements

**Part 0 (sector algebra, exact up to float).** ‖e_+‖² − ‖e_−‖²; max_{n<N₀}|s_+(n) − s_−(n)|; first n with s_+ ≠ s_−; D real;
⟨S(n)e_+, S(m)e_−⟩ = 0; W P₀ = P₀.

**(i) conductor attribution.** (a) the identities above, numerically; (b) zero counts of Λ_± on Re s = 1 (sign changes of Re, Im
Λ_S(1+it), approximate functional equation `Λ_S(s) = Σ S(n)(X/n)^s Γ(s, n/X) + Σ D(n)(X/n)^{2−s}Γ(2−s, n/X)`, X = √p/2π, mpmath
dps 40, t ≤ 30, step 0.02) against N_sm(T; p) and N_sm(T; 108) (level_explicit's smooth count); (c) on window test functions each
sector's own explicit formula: comb coefficients of `s_±/s_±(1)` against Λ_η (equal below N₀ ⇒ the two sectors' window forms are the
same form, arch_p − comb_η, with log p in both); and the test-function-parity version: the conductor term is log q·Nm on both spans.
Under the hint: Λ_+ conductor ≈ p and Λ_− conductor ≈ 1 (or 108); refuted if both ≈ p (equal split).

**(ii) ghosts.** Pencil metric G_q = 4q − S(q)², q = 2, 3, on the full W = +1 and W = −1 eigenspaces of the module (167, 1013,
5003): predicted (H_+ − 1, 0, 1) and (H_−, 0, 0) (`pen_frickeOdd_nonneg`, photon W-even). Eichler and Pen₂ Grams of the sector orbits
{S(n)e_± : n < N}: predicted positive semidefinite in **both** sectors (P_η photon-free). Window side: κ of Q_ζ, Q_Z₀, Q_η on the even
and the odd span at N = 46 (and 185): predicted 1, 1, 0 (even) and 0, 0, 0 (odd); the even negative eigenvector against cosh(w/2).
The hint is confirmed for the module and the trivial row, and refuted for the η row, if this holds (the η even sector carries no ghost).

**(iii) FrickeParityGram, odd sector.** (R0) the rank test above: number of positive eigenvalues of Q_η on the odd span resolved
at 10× the quadrature difference, against M_max(ℓ) for ℓ = 2, 3 at N = 46, 185. (R-floor) with the coefficient map free, the best
distance any rank-M pencil Gram can reach is the rank-M truncation of Q̃_η|odd: d_floor(M) = (Σ_{i>M}λ_i²/Σλ_i²)^{1/2} (L²-orthonormal
coordinates); it does not depend on the vector, so the random row reaches it too (stated as a restatement, not evidence).
Coefficient maps fixed in advance from the explicit formula (the explicit formula pairs the frequency log n with the weight n^{−1/2}
and the row S(n); the dual pairs log(m/N₀) with (m/N₀)^{−1/2} and D(m), level_explicit §B):
* **R_ℓ (Lean-literal):** x_g = Σ_{j<M} ℓ^{−j/2} g(j log ℓ) T(ℓ^j) e_−, ℓ = 2, 3 (the pencil Gram of the ℓ-orbit is then
  4ℓ Σ_f w_f |Σ_j g(j log ℓ) sin((j+1)θ_f)|² in the Sato–Tate angles, a sine form: derived, stated in RESULTS).
* **R_lin (all n, linear in g):** v_g^s = Σ_{2≤n<e^{L/2}} g(log n) n^{−1/2} S(n)e_s + σ Σ_{m: log(m/N₀)<L/2} g(log(m/N₀))(m/N₀)^{−1/2} S(m)We_s.
* **R_lit (F / gram_dual convention, per basis function):** v_i^s = Σ_{2≤n<N} A_ii(log n) n^{−1/2} S(n)e_s
  + σ Σ_{N₀≤m<N₀N} A_ii(log(m/N₀))(m/N₀)^{−1/2} S(m)We_s, Gram Re⟨v_i, v_j⟩ — now with the **full** dual range (gram_dual could reach
  m ≤ 86 at 5003 and nothing at 20021 from its cache).
* **R_bil (polarized):** X^s_ij = Σ_{n<N} A_ij(log n) n^{−1/2} c_s(n) + σ Σ_m A_ij(log(m/N₀))(m/N₀)^{−1/2} c′_s(m), c_s = s_s,
  c′_s(m) = ⟨e_s, S(m)We_s⟩ = ±s_s(m).
Metrics: Eichler and Pen₂. σ ∈ {+1, −1, best real}. Dual frequency: log(m/N₀) (main), log(m/N) (variant), and the **literal log m**
(the dual vectors S(n)We for n < N at frequency log n; in sector s this is S(n)We_s = ±S(n)e_s, so the literal reading multiplies the
direct sum by (1 ± σ): it doubles one sector and annihilates the other — stated, and computed).
Comparison exactly as gram_dual / pencil_compare: L²-orthonormal coordinates, best positive scalar c, d = ‖Q̃ − cX̃‖_F/‖Q̃‖_F; inertia of
X; targets Q_η|odd (main), arch108|odd, −comb_η|odd.
Controls (all with the same code path): random row P_R in place of P_η; wrong frequency (log m); parity roles swapped (W-odd sector
against the even span, W-even against the odd span); and the unsplit row e (the gram_dual baseline, recomputed here).

**(iv) the trivial row / Q_Z₀ with the photon as ghost.** Since W P₀ = P₀ the W-odd part of the P₀ orbit is {0}: the split is vacuous
for the trivial row and the photon sits in the even sector by construction. Measured: κ(Q_Z₀|even) = 1 with the negative eigenvector
on cosh(w/2), κ(Q_Z₀|odd) = 0 and the odd pole term's sign; R_lit/R_bil of e_0 (all W-even) against Q_Z₀|even with inertia and mirror
overlap, against the unsplit gram_dual C numbers.

## Expected outcome under the hint, and what refutes it

Under the hint: (b) the conductor term (and the −log N₀ cancellation with it) attributable to the W-even sector, the odd sector
conductor-free; (ii) odd sector κ = 0, even sector κ = 1; (iii) the odd-sector Gram recipe at distance well below 0.88 and clearly
below every control.
Refuted: (b) both sectors carry the conductor (each Λ_± with conductor p) or the split follows dimension; (ii) the η even sector with
κ = 0 (the ghost not a property of the W-even η data); (iii) rank(Q_η|odd) > M_max (recipe false for every coefficient map), and the
fixed-map distances at the control level (random row, wrong frequency, swapped parities within 0.05 of the main candidate or better).
My own expectation, written down so it can be held against me: (b) refuted by the trace/difference identity; (ii) holds for the
module and Z₀ (structurally), and the η even sector has κ = 0; (iii) R0 refutes the recipe at both levels, the fixed-map distances stay
≥ 0.8 and match the controls.

## What is new relative to gram_dual / pontryagin_index F / hecke_generator

Those three runs used the **unsplit** level vectors and **even** test functions only (pontryagin F: v_g = Σ_{n<N} A_g(log n) n^{−1/2}
B(n)P, no dual; gram_dual: the same plus σ·(dual orbit of WP at log(m/N₀)), lit Gram only for m ≤ 86 at 5003; hecke_generator:
generators on span{S(n)e}, with W measured only as a commutator [A, W]). The **only** new elements here are (1) the Fricke-parity split
of the vectors and rows (e_±, s_± = (S ± D)/2) and (2) the dual component inside each sector, with the full dual range now reachable
because the Brandt columns are recomputed to K = N₀N; plus the odd test-function span that `FrickeParityGram` / `OddWindowPositive`
are stated on (never computed before: every earlier span was even). Everything else (targets, comparison metric, spans' even half,
controls) is reused unchanged so that the numbers are comparable to 0.77–1.00 / 0.88–1.00.

## Precision and budget

Brandt columns exact (Sage integers); Gram algebra float64 (complex128); window forms mpmath dps 40 with two quadrature levels;
Λ_S via mpmath dps 40. Budget ≈ 2 h compute: 5003 and 1013 first, then the window forms at N = 46 (and 185), 20021 last and only if
the remaining budget covers it; any level dropped is said so.
