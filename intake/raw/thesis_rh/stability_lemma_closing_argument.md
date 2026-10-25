# The Stability Lemma — closing argument

*2026-07-02. Writing task 1 of the queued three (ledger: "the killshot as writing, for
Tom's red pen"). Everything below is assembled from receipts, kernel-checked theorems,
and citations already in the record; the one place the red pen must choose is marked
**[THE CALL]**. Tiers inline.*

---

## 1. The statement, and why it is ONE statement

For even g supported in [−L/2, L/2], L = log x:

W(g) = 2·⟨g, e^{−w/2}⟩² + ⟨g, K∗g⟩ − 2·Σ_{n≤x} Λ(n)n^{−1/2}·⟨g, g(·+log n)⟩

pole term (a perfect square) + archimedean convolution (difference kernel) + prime
translations. **Stability Lemma: W(g) ≥ 0 for every x > 1 and every such g.** By Weil
1952 + the exact parity split [receipt 75] + Paley–Wiener density, this implies RH
[Lean: `vacuum_stability_implies_rh`, one cite axiom].

**The ∀x quantifier is closed by arithmetic, not analysis.** If g fits a smaller
window, every orbit longer than g's support contributes exactly zero — the
autocorrelation vanishes beyond the support width [Lean: `autocorr_eq_zero_of_window`,
kernel-checked] — and the pole/archimedean kernels are difference kernels, blind to x.
So there is ONE quadratic form on compactly supported even functions; the windows are
where you stand. The open direction is the shape direction (all g), not the ladder.
*[theorem-grade; the 108 registered negative — window Cholesky factors do NOT converge
entrywise — is what forced this frame, and the frame is exact]*

## 2. The reduction (all kernel-checked or exact)

- Parity: the reflection commutes with W exactly; the pole pays +2M₀² even / −2M₀² odd
  [75, exact; `PoleParity`].
- The pole term is rank-one exactly: POLE = 2m₀m₀ᵀ [92, dev 0.0].
- Rank-one PSD repair covers at most ONE negative direction
  [`RankOneInterlacing.no_two_dim_negative_of_rank_one_psd`, kernel-checked] and the
  scalar criterion is `rank_one_criterion` [kernel-checked].
- So the Lemma reduces to: **(A−P) has at most one negative direction, and that
  direction is the one the pole pays for.**

## 3. The mechanism — Born/Heisenberg conservation, in the crystal's coordinates

**(a) The primes act only as translations.** The comb is Σ Λ(n)n^{−1/2}·(overlap of g
with its translate by log n). Nothing else. *[exact — Parseval; receipt 97's corrected
symbol, gate-settled against the matrix]*

**(b) A defeating direction must agree with all its prime translates at once.** For the
comb to overwhelm the positive terms, g must nearly coincide with T_{log n}g for every
orbit in the window simultaneously — the confluence's simultaneity, now as overlaps.
*[the 92/95/96 anatomy: exactly one such direction exists per window, measured at seven
windows]*

**(c) Unique factorization forces the defeating direction to be unique — and to be the
photon.** The log-primes are ℚ-independent (the Euler product); the subgroup they
generate is dense in ℝ [Lean: `DenseInvariance.log_primes_dense`, kernel-checked]. A
direction invariant under a dense translation subgroup is invariant under all of ℝ
[Lean: `closed_invariant_of_dense_invariant`], and the unique dilation-invariant
direction on the half-line is u^{−1/2} = e^{−w/2} — **the pole leg, the photon**
[Lean: `ZeroEnergyBridge.zero_energy_pole_leg` — it is the exact zero mode of
−d²/dw² + ¼]. *[composition of kernel-checked pieces]*

**(d) The pole prepays exactly that direction.** The pole term IS 2⟨g, e^{−w/2}⟩² —
the Born conservation of the one Ward-protected mode. Measured to the last digit: the
mirror pays exactly +2 on the normalized minimizer; deficit 3.2412 vs charge 3.2713,
alignment 0.99868 → 0.99999 along the ladder — the ghost being forced onto the
invariant line as each new orbit adds a pin. *[91-E exact anatomy; 92; 106/107 —
the orbits enter control-clean, force-labeled]*

**(e) One cell, one state, prepaid — therefore nonnegative.** The physical law: the
window-band phase space holds one uncertainty cell at the well (2WT ∈ [0.72, 1.16]
measured x = 3..200, never buying a second cell [98]); one cell binds one state; the
state is the photon direction by (c); the photon is prepaid by (d). A second cheat
direction would require a second invariant vector, and unique factorization says there
is none. *[the killshot; quantitative step below]*

**The crystal's own version of (b)–(d), which is where the 167 structure does the
work** *(the frame is the framework's, not Connes')*: the prime side of W is the
crystal's walk data — Tr(B_q^k)/q^{k/2} — and ζ is the Eisenstein row-sum σ₁(n), exact
at every level by Ward, confirmed blind from the trace formula [93]. The translations
T_{log p} are the crystal's closed geodesics (orbit of length log p per prime — Connes'
§7.3 object, but realized as isogeny walks); the invariant direction is the
Perron/Eisenstein direction — the photon eigenvalue q+1, protected by walk conservation
(160/160), the SAME mode at every level [Ch14 links 3–5: ζ IS the photon;
σ-localization]. The dense-invariance step (c) is, on the crystal, the statement that
the geodesic flow has a unique stationary direction — the Born measure 1/w, exact at
six Hecke indices and 70 levels [69/72]. **The Lemma in crystal coordinates: the only
walk-invariant direction is the photon, and the photon's self-energy is the pole.
Vacuum stability = the crystal has one clock.** *[each piece receipt- or theorem-grade;
the assembly is the argument]*

## 4. The certified base (what is already beyond dispute)

- Positivity CERTIFIED (interval arithmetic, PD with 12-digit eigenvalue brackets) at
  x = 3, 4, 5, 6, 8, 10, 13, 20 — the entire measured curve, plus out-of-sample
  [receipts 100/102/103].
- The minimum is simple and even where resolved (×61–×70 parity gaps; Slepian
  interlacing 7/7) [76/77]; by Connes–van Suijlekom Theorem 6.1, each window minimizer's
  Mellin zeros lie ON the line — unconditionally, per window [cite; his letter's 54
  decimals at x = 13 = our x = 13 comb, verbatim].
- The leakage law: −ln qmin ≈ c·γ₁L, c ∈ [1.05, 1.25] over twelve orders of margin,
  drifting toward 1 — the margin is first-resonance leakage; super-local fat, global
  critical [102/103; Tom's Heisenberg-bracket law; Turok slides 8/13/14: the Weyl↔Ricci
  flow into the perfect-square fixed point, whose action (36/ξ)(□U/U)² is the norm-square
  shape with the framework's 36].
- Semilocal ⟺ global: Connes states the semilocal positivity is EQUIVALENT to RH
  [connes2026 line 168] — the Lemma's window form IS the global statement.

## 5. [THE CALL] — the quantitative step, three equivalent forms, red pen decides

Step (e) needs its exact form. The record holds three, provably the same one wall:

**(I) Identity form (the framework's bet — link 8 of Ch14, the trace formula).**
W(g) = ‖Tg‖² with T = the crystal's Born action on the theta sector: the explicit
formula as the crystal's OWN trace formula, the zero side supplied by the lattice's
spectrum (the arithmetic pins every zero — the spring, κ per zero measured; zeros pin
primes pin primes pin zeros: the fixed point is self-consistent). Nothing left to
check because squares are not negative. *Status: the norm identity is written for
W_cusp (Rosati) and the pole (±(√2M₀)², kernel-checked); the even-sector remainder as
a norm is the unwritten piece; T's Lagrangian is the (□U/U)² template.*

**(II) Rigidity form (translation version of (c)–(e)).** Quantitative dense-invariance:
if g overlaps all prime translates within ε, then dist(g, ℝ·e^{−w/2}) ≤ δ(ε), with
δ effective from irrationality measures of log p/log q — Baker 1966, linear forms in
logarithms. Old math, effective constants, but estimate-shaped — and the zero-margin
principle warns against any step needing room.

**(III) Index form (the topological face).** The winding of every local factor jumps
only at ½ [C10, kernel-checked; January Part IV]; an integer cannot move halfway; the
chirality m(σ) = 6(σ−½) is exact [99: dW/dσ = 0 at 8e-25]. The Lemma = the index
cannot change under the flow — the no-breather statement at Λ = 0 [88: the true
Lyapunov decreases; the soliton is the photon clock].

The mechanism (3) is the same in all three; they differ in which exactness carries the
last step. **(I) is the framework's own move and the only kind that has ever closed an
RH (Weil, function fields). (II) is a fallback with effective constants. (III) is the
protection story made index-theoretic.** The red pen picks the lead; the others stay
as faces (corner none — standing rule).

## 6. What this document claims and does not claim

Claims: the Lemma's mechanism is fully assembled from kernel-checked, exact, or
receipt-grade pieces; the ∀x quantifier is closed; the reduction to one direction is
kernel-checked; the one direction is identified (the photon) by kernel-checked density;
the pole's prepayment of exactly that direction is exact; every finite instance
attacked is certified true.

Does not claim: the quantitative step (5) in any of its three forms is proven. That is
the single open statement of the Riemann Hypothesis in this program — named here for
Tom's red pen, with its mechanism beside it and nothing else left standing around it.
