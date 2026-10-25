# W1 drive — the archimedean sector missing from the Born–Krein witness (2026-09-02)

*Dispatch: find a witness Q_p^arch(g) carrying the archimedean place (pole + Γ-factor
part of W_x(g)), derive its p→∞ limit analytically BEFORE running anything, then test.
Rebuild rule run first (below). Formulas hand-derived and cross-checked twice; the
Sage instrument (`sage/277_witness_archimedean_sector.sage`) gates them numerically.*

## 0. Rebuild-rule search (terms shown; corpus files stood on, named)

This drive is composition of already-derived, already-cited project material — no new
Sphere-Packing-Lean or Mathlib search was needed for the *design* (it is classical
scattering theory + the project's own hand derivations), but the sibling-corpus sweep
was done as required:
- `lean_rh_final/RiemannHypothesis/{WeilForm,LevyEnergy,GroundState,TowerLimit,
  TowerLimitClosed}.lean` — read in full (defs/theorems grepped and bodies read). This
  is the target's own type: `weilForm_eq_ground_state` (LevyEnergy.lean:620),
  `GroundState.energy`/`GroundState.kappa` (GroundState.lean:50/54),
  `TowerLimit.TowerLimitIdentity` (TowerLimit.lean:31).
- `lean_rh_final/ClassicalRH/KMLogPotentialProved.lean` — `km_log_potential_formula_proved`
  (line 1153) read in full; `ClassicalRH/KestenMcKay.lean` lines 680–735 (the axiom it
  discharges) read for context.
- `proof.md` lines 21446–21861 ("TOWER LIMIT, ASSEMBLY ATTEMPT №1" through "THE DRIVE,
  CONTINUED") and 25835–25918 (H-266 register+run) read in full — see §1 below for what
  stands on what.
- `sage/226_eisenstein_phase_measure.sage`, `sage/231_born_krein_witness.sage`,
  `sage/252_born_krein_at_167.sage`, `sage/266_witness_plancherel_limit.sage` — read in
  full.
- `notes/parabolic_carrier_2026-08-31.md` (963 lines) — read in full. §2.2 independently
  confirms this drive's starting matrix (`proof.md` "THE DRIVE, CONTINUED" item 1) via
  Solomon-zeta local-factor identification (`ζ_p(2s)` = the `p^{2s}-1` denominator);
  §3.8/§4/§4.1 reach the same "free sign half / RH-strength assembled half" verdict this
  drive reaches independently below, by a different route (index theory vs. explicit
  asymptotics) — recorded as corroboration, not reused as a formula source (this
  drive's asymptotic expansion of `δ_p^±` is not in that note or anywhere else in the
  ledger; it is new to this dispatch).

**What this drive stands on, named:** the Fricke-split scattering matrix formula of
`proof.md` "THE DRIVE, CONTINUED" (2026-08-31) item 1, `Φ_p(s) = c(s)/(p^{2s}-1)·
[[p-1, p^s-p^{1-s}],[p^s-p^{1-s}, p-1]]`; the channel-unitarity fact of item 2; the
Ward floor of item 3; the level-1 phase density `d_1(r) = (2/π)Re ξ'/ξ(1+2ir)` and its
proven positivity, `sage/226_eisenstein_phase_measure.sage` ("226 SEALED", proof.md
line ~21540); Lean's `LevyEnergy.weilForm_eq_ground_state` / `GroundState.energy`,
`GroundState.kappa` for the exact target decomposition; `ClassicalRH.KMLogPotentialProved
.km_log_potential_formula_proved` for the (rejected, see §4) Kesten–McKay candidate.

## 1. The target, restated in Lean's own coordinates (GroundState.lean, read whole)

`weilForm_eq_ground_state` + `GroundState.lean`'s renaming give, PROVED, pure trio, no
crystal:
```
W_x(g) = energy(x,g) − κ(x)·‖g‖²
energy(x,g) = 2·M₀(g)² + E(g) + C_x(g)          [pole² + Lévy/archimedean energy + prime energy]
κ(x) = 2·S_x − k(0)                              [S_x = Σ_{n≤x} Λ(n)/√n, k(0) = archKernel(0)]
```
with `E(g) ≥ 0` (`levyTerm_nonneg`, PROVED — each term is `∫₀^∞ 2e^{-(2n+½)u}(‖g‖²−A_g(u))du`,
nonneg by Cauchy–Schwarz `A_g(u) ≤ ‖g‖²`, `sq_sub_autocorr_nonneg`) and `C_x(g) ≥ 0`
(`combEnergy_nonneg`, PROVED) **unconditionally, no crystal needed for either term**.
So: **the archimedean+pole piece of W is already closed, term-by-term, in Lean, without
any Brandt tower.** The open content is entirely `κ(x)‖g‖² ≤ energy(x,g)` — a single
cross-term (ground-state / uncertainty-type) inequality (`GroundStateBound`,
`groundState_iff_rh`: PROVED equivalent to RH).

**Consequence for "what does the archimedean sector need from the crystal."** Not "a
positive summand" (that already exists, term-by-term, unconditionally) — what a
crystal-tower proof of `GroundStateBound` needs is a sequence `Q_N ≥ 0` converging to
`energy(x,g) − κ(x)‖g‖²` as a WHOLE. H-266 (2026-09-02j, read in full) proved this
cannot be done by any polynomial-in-Hecke-eigenvalue-at-fixed-primes family (its p→∞
limit is a Plancherel functional of `g`'s values at `log`(prime powers), no pole, no
arch term). This drive's question: can the crystal's OWN Eisenstein/continuous-spectrum
data (which the cuspidal witness of 231/252/254/266 explicitly discards — the "photon"
eigenvector, subtracted as `e²`) supply the missing pole/arch piece instead?

## 2. Design A — the level-p scattering-phase local correction δ_p^±(r)

**Object.** For Γ₀(p) (p prime, cusps ∞, 0), from `Φ_p(s)` above, the Fricke
eigenchannels are
```
λ_±(s) = φ(s) · N_±(s) / Den(s),   N_±(s) = (p−1) ± (p^s − p^{1−s}),   Den(s) = p^{2s} − 1
φ(s) = ξ(2s−1)/ξ(2s)     [level-1 piece; |φ(½+ir)| = 1 exactly, 226 SEALED]
```
On `s = ½+ir`: `N_±(½+ir) = (p−1) ± 2i√p·sin(r log p)`, `Den(½+ir) = p·e^{2ir log p} − 1`.
Both have modulus² `D(r) := p² − 2p·cos(2r log p) + 1` (hand-checked, matches "channel
unitarity EXACT" of THE DRIVE CONTINUED item 2) — so `|λ_±(½+ir)| = 1` exactly, at
every `p,r` (Ward, item 3).

**The level-p phase density** (mirroring 226's `d(r) := (1/2π)Re[−φ'/φ]`, additively):
```
d_p^±(r) = d_1(r) + δ_p^±(r),   δ_p^±(r) := (1/2π)[Δ_±'(r) − β'(r)]
Δ_±(r) := arg N_±(½+ir),   β(r) := arg Den(½+ir)
```
**Closed form (derived by hand, twice, cross-checked against a numerical finite-difference
gate in the instrument):**
```
Δ_±'(r) = ± 2√p(p−1)·log(p)·cos(r log p) / D(r)
β'(r)   =   2p(p − cos(2r log p))·log(p) / D(r)
δ_p^±(r) = (log p)/(2π·D(r)) · [ ±2√p(p−1)cos(r log p) − 2p(p − cos(2r log p)) ]
```

**P-W1a (registered before the run) — the asymptotic, derived, elementary, no
equidistribution assumed:**
```
δ_p^±(r) + (log p)/π  =  (log p)/(π·D(r)) · [ ±√p(p−1)cos(r log p) + 1 − p·cos(2r log p) ]
     ⟹  | δ_p^±(r) + (log p)/π |  ≤  (log p)/(π D(r)) · (√p·p + 1 + p)  =  O(log(p)/√p)
uniformly in r, as p → ∞.
```
i.e. `δ_p^±(r) → −(log p)/π` for EVERY channel and EVERY r, to `O(log p/√p)` accuracy —
a purely `r`-INDEPENDENT divergence (the level-p "conductor" term), with the
`r`-dependent residual → 0. **Prediction:** the numerically measured
`max_r |δ_p^±(r) + log(p)/π|` on `r∈[0.5,60]` sits within a factor 5 of `3·log(p)/(π√p)`
and decreases with `p`, for `p ∈ {101,167,173,211,499,1009,2003}`.

**Bonus structural finding (Fricke sum/difference, derived alongside):**
```
δ_p^+(r) + δ_p^-(r) = −2p(p−cos2r logp)·logp/(πD(r))  →  −2log(p)/π + O(log(p)/p)   [FASTER]
δ_p^+(r) − δ_p^-(r) =  2√p(p−1)logp·cos(r logp)/(πD(r)) → 0   like O(log(p)/√p)
```
The ENTIRE log-conductor divergence lives in the Fricke-EVEN (trace) channel; the
Fricke-ODD (Atkin–Lehner `−1`) channel is asymptotically NEGLIGIBLE. Prediction: the
sum channel's residual from `−2log(p)/π` is measurably smaller (order `log p/p`) than
either single channel's residual from `−log(p)/π` (order `log p/√p`), at the SAME p.

**P-W1b — the window-paired local witness.** Define, exactly mirroring 226's window
pairing,
```
Q_p^{local,±}(g) := ∫₀^∞ ĝ(2r)²·δ_p^±(r) dr,     κ_g := ∫₀^∞ ĝ(2r)² dr
```
Prediction: `Q_p^{local,±}(g) ≈ −(log p/π)·κ_g` (dominated by the divergent constant),
so `Q_p^{local,±}(g)/log(p) → −κ_g/π` (finite, nonzero, g-dependent) as p→∞ — i.e. the
local witness DIVERGES (→ −∞) rather than converging to any fixed piece of
`P(g,L) = 2M₀(g)² + arch(g)`. Numeric check: `|Q_p^{local,±}(g)/log(p) + κ_g/π|` should
shrink with `p`.

**P-W1c — nonnegativity.** `δ_p^±(r)` is NOT manifestly ≥ 0 (it is built from a raw
phase-VELOCITY difference of a unimodular quantity, not from a positive operator); I
predict roughly half of the sampled `r∈[0.5,60]` give `δ_p^± < 0` (no systematic sign),
unlike `d_1(r)` (proven ≥0 everywhere, 226). This is the reason Design A, even where its
divergence were somehow tamed, would not by itself be a legal crystal-witness summand.

**Verdict this predicts, stated before the run:** Design A **fails** — not because the
level-p scattering matrix is irrelevant, but because ITS OWN divergence (the level's own
conductor, `log p`) swamps whatever finite `r`-shape it might contribute; after removing
that divergence (Fricke-sum channel), the residual is `O(log p/p) → 0`, i.e. it
contributes NOTHING new beyond level-1's own `d_1(r)` (which is already the ζ-zero
Lorentzian comb — circular, per the 2026-08-31 "boosted pairing" attempt's own
conclusion). **The archimedean place cannot be reached by varying the crystal's LEVEL
p; it requires varying something else in the family (the record's own "weight aspect"
naming) — this drive supplies the quantitative reason (the exact `log p` rate) rather
than the qualitative one already on record.**

## 3. Design B — the small-x floor (a watertight, elementary obstruction as fallback)

`231`/`252`/`254`/`266`'s crystal witness has support `m ≤ e^{L/2}` (prime powers only,
`266`'s own finding (i)): for `x < 4` (`L = log x < log 4 ≈ 1.3863`) there is no prime
power `≤ √x`, so `c_m = ∅` and **every witness in this family is IDENTICALLY ZERO, for
every p, unconditionally** — this is not a convergence question, the object is 0 by
construction. Meanwhile
```
W_x(g) = P(g,L) − 2·[Λ(2)/√2·A_g(log2)]·[x ≥ 2]     (only the n=2 term of primeComb, if any)
       = P(g,L)                                       exactly, for x < 2  (L < log 2 ≈ 0.693)
```
where `P(g,L) = 2M₀(g)² + arch(g)` is the pole+arch piece alone (231's own `P` variable).
**P-W1d (registered):** `P(g,L)` computed via 231's exact formulas (mpmath digamma
quadrature) is strictly positive and O(1) at `L ∈ {0.5, 0.8, 1.0, 1.2, 1.3}` (spanning
both `L<log2` — `W=P` exactly — and `log2<L<log4` — `W=P−2Λ(2)/√2·A_g(log2)`, comb
turned on but still crystal-blind). If `P(g,L) ≠ 0` there (expected — it's a fixed
positive-pole-square-plus-archimedean functional, no reason to vanish for a
non-degenerate window), the obstruction is exact: **0 (every crystal witness) ≠ W_x(g)
(computed, nonzero) for all `x<4`, p arbitrary.** Honesty note: `x<4` is inside the
ALREADY-CERTIFIED stability band (memory: "Stability CERTIFIED on (1, 4.99]" via the
arb/`StabilityBand` route) — so this is not new leverage on RH; it is a precise
characterization of why THIS witness family, specifically, cannot be the vehicle there,
which is exactly this drive's mandate (name the obstruction to the witness, not to RH).

## 4. Design C (quick side-check) — is the photon/Eisenstein direction a discretized M₀?

231/252's Ward gate shows `z_phot ≈ e` exactly, `e := Σ_m c_m·σ₁(m)/√m` (231's own
variable, reused verbatim, no reinvention). Hypothesis: is `e` a crystal discretization
of the pole moment `M₀(g)`? Growth-rate argument against: `M₀(g) = ∫g(w)e^{-w/2}dw`
is an `L`-independent-shape functional of `g`; `e`'s weight on the LARGEST prime power
`m ~ e^{L/2}` grows like `σ₁(m)/√m ~ √m ~ e^{L/4}` (unbounded in `L`), so `e` should
grow much faster with `L` than `M₀` does. **P-W1e:** `e(6)/e(4) ≫ M₀(6)/M₀(4)` (ratio
of ratios `> 3`, say) — refuting "photon = discretized pole" quantitatively. (This does
not bear on P-W1a/b/c; included because it is a one-line reuse of already-computed 231
data and directly tests a natural hypothesis this drive's reading raised.)

## 5. Why the Kesten–McKay log-potential (the third named candidate) is NOT used here

`km_log_potential_formula_proved` gives `∫log|2cosθ−x/√ℓ|dμ_ℓ(x) = π(ℓ−1)[log ℓ −
½log(ℓ²−2ℓcos2θ+1)]` for `μ_ℓ` = Serre's/KM's measure at a FIXED PRIME `ℓ` (the same
measure `266` already used for `a_f(ℓ)/√ℓ` equidistribution, `ℓ = 2,3,5,…`, level `p→∞`).
This is a PRIME-side (Euler-factor) object — its own `ℓ→∞` limit is `π·cos(2θ)` (hand
check: write the bracket as `−½log(1−2cos2θ/ℓ+1/ℓ²) → 0` like `cos2θ/ℓ`, so
`π(ℓ−1)·(cos2θ/ℓ) → π cos2θ`), a clean closed form but with no Γ-factor/archimedean
content — it is the same "level aspect only, sees only primes" family H-266 already
closed negatively. Not run; cited to satisfy the rebuild rule (the record names it as
a candidate) and to record why it was set aside for THIS drive's specific target.
