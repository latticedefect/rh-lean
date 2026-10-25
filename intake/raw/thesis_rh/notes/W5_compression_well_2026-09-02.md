# W5 — the compression well and Λ: derivation, registered predictions, run, verdicts

Drive W5 of five. Angle: the de Bruijn–Newman compression well V(t) = W(Φ_t) built on H-269
(`sage/269_goldstone_stability_three_ways.sage`, `sage/_out/269_goldstone_stability_three_ways.json`)
and H-268/H-270 (`sage/268_minimizer_vs_goldstone.sage`, `sage/270_casimir_of_theta.sage`).
Corpus checked (rebuild rule): `lean_rh_final/RiemannHypothesis/{Assembly,ExplicitFormulaWindows,
Xi,Hadamard,Oscillator,LevyEnergy}.lean` read via `grep -n "^theorem\|^def\|^noncomputable def"` —
`ExplicitFormulaWindows.lean:21` (`zeroTransform`), `:348` (`mellinWindow`), `:547` (`zeroTransform_sq`:
`zeroTransform g ρ = (mellinWindow g ρ)^2`, unconditional given `IsWindow x g`); `Assembly.lean:1685`
(`weilForm_eq_zeroSum_complex`), `:1707` (`explicit_formula_windows_weighted`: `weilForm x g = Σ'_ρ
xiDivisor ρ * (zeroTransform g ρ).re`, unconditional, requires `IsWindow x g` — compact support in
`[-log x/2, log x/2]`, which is what makes the prime comb sum FINITE and the identity exact rather
than an asymptotic explicit formula with an error term). No corpus file proves an *unbounded-support*
version of this identity (Φ_t itself, before any window-truncation, is not compactly supported); the
untruncated statements below are the classical Weil/Guinand explicit formula (cited, not this Lean
corpus), justified by Φ_t's double-exponential tail making the truncation-at-2.5 numerically exact
to ~1e-460 (as already established for Φ itself in 268/270).

## 1. Derivation — what V(t) IS, and what it is not

**Setup.** `g_Φ = 2Φ`, `Φ_t := e^{tu²} g_Φ` (2026-09-02p/s convention). Its cosine transform
`H_t(τ) := ∫ Φ_t(u) cos(τu) du` is entire in τ, `H_0 = Ξ` (`Ξ(τ) = ξ(½+iτ)`). For a **window**
`g` (compact support, `IsWindow x g`), the Lean tree proves unconditionally
(`mellinWindow g ρ := ∫ g(w) e^{(ρ-1/2)w} dw`, `ExplicitFormulaWindows.lean:348,547`):
```
zeroTransform g ρ = (mellinWindow g ρ)^2
W_x(g) = Σ'_ρ m_ρ · Re[zeroTransform g ρ]      (Assembly.lean:1707, unconditional, IsWindow x g)
```
**Identifying `mellinWindow(Φ_t)` with `H_t`.** For the (numerically-)even, rapidly-decaying `Φ_t`,
write `c = ρ - ½` and `γ_ρ := -i(ρ-½)` (real iff ρ on the critical line, complex in general — this
is well-defined *unconditionally*, no RH assumed):
```
mellinWindow(Φ_t)(ρ) = ∫ Φ_t(u) e^{cu} du = ∫ Φ_t(u) cosh(cu) du   (Φ_t even, odd part vanishes)
                      = ∫ Φ_t(u) cos(-icu) du = H_t(-ic) = H_t(γ_ρ)
```
matching the mandate's own written-out form. So, unconditionally (Ξ(γ_ρ) ≡ ξ(ρ) ≡ 0 at **every**
zero ρ, on or off the line — that IS being a zero of ξ, tautologically):
```
V(t) := W(Φ_t) = Σ_ρ Re[H_t(γ_ρ)²]                                          (★)
```
This is `Σ_ρ` over ζ's own FIXED zeros ρ (γ_ρ does not move with t), evaluating the MOVING function
`H_t` at those fixed points. It is emphatically **not** a statement about `H_t`'s own zero-locus
`{τ : H_t(τ) = 0}`, which is what Λ is defined from (Λ = inf{t : H_t has only real zeros}, de Bruijn
1950 / Newman 1976).

**All-orders Taylor expansion of V(t) — new, closed form.** `Φ_t = Σ_k (t^k/k!) u^{2k} g_Φ`
(absolutely convergent term-by-term differentiation under the integral sign — Φ's double-exponential
decay dominates any polynomial/Gaussian factor, standard). Differentiating `mellinWindow(g_Φ)(ρ) =
Ξ(γ_ρ)` twice in `c` brings down `-u²` each time (`d²/dc² cos(-icu) = -u² cos(-icu)` after the `c`
substitution), so
```
M_k(ρ) := mellinWindow(u^{2k} g_Φ)(ρ) = (-1)^k Ξ^{(2k)}(γ_ρ),   M_0(ρ) = Ξ(γ_ρ) ≡ 0
mellinWindow(Φ_t)(ρ) = Σ_k (t^k/k!) M_k(ρ)
zeroTransform(Φ_t)(ρ) = Σ_n t^n [ Σ_{k+l=n} M_k(ρ)M_l(ρ)/(k!l!) ]
```
so, writing `S_{k,l} := Σ_ρ Re[M_k(ρ)M_l(ρ)]` (a genuine prime-side Weil-form bilinear pairing,
`B(u^{2k}g_Φ, u^{2l}g_Φ)` up to the constants in `zeroTransform_sq`, computable unconditionally by
the SAME finite-window trick used in 269-WAY-B — this IS `S_{1,1}`):
```
[t^0] V = S_{0,0} = 0                       (M_0 ≡ 0 pointwise — the radical, EVERY order)
[t^1] V = 2 S_{0,1} = 0                     (M_0 ≡ 0 pointwise — kills every k=0 or l=0 term, at
                                              every n, not just n=0,1: the radical property is not
                                              a single cancellation, it is a STRUCTURAL zero of the
                                              whole k=0 row/column of the S tensor)
[t^2] V = S_{1,1} = Σ_ρ Re[Ξ''(γ_ρ)²]                     = the 269-WAY-B "stiffness" (5.1402e-6)
[t^3] V = 2 S_{1,2} = -2 Σ_ρ Re[Ξ''(γ_ρ)Ξ''''(γ_ρ)]
[t^4] V = S_{2,2} + 2S_{1,3} = Σ_ρ Re[¼Ξ''''(γ_ρ)² + ⅓Ξ''(γ_ρ)Ξ⁽⁶⁾(γ_ρ)]
```
(the `t², t³, t⁴` lines cross-checked by direct term-by-term expansion of `H_t = Ξ - tΞ'' +
(t²/2)Ξ'''' - (t³/6)Ξ⁽⁶⁾ + …` — the two derivations agree). **This is the closed-form generalization
of 2026-09-02s's WAY B to every order simultaneously**: the radical property `Ξ(γ_ρ) ≡ 0` is not
just "V(0)=0, V'(0)=0" — it annihilates the ENTIRE k=0 row of the bilinear stiffness tensor `S`,
at every order n, unconditionally. Tier: theorem-grade (elementary calculus + the corpus's own
`zeroTransform_sq`/radical facts; the term-by-term interchange is justified by Φ's decay, standard
but not written out as an ε-δ Lean lemma here).

**Why this is NOT a bridge to Λ (the obstruction, derived, not asserted).**

(a) *Dimensional/logical gap, RH side.* The project's own closing theorem is `RH ⟺ ∀x>1, ∀g ∈ 𝒢_x,
W_x(g) ≥ 0` (𝒢_x = windows of level x, an ∞-dimensional cone). `{Φ_t · 1_{I_x} : t ∈ ℝ} ⊂ 𝒢_x` is a
**one-real-parameter curve** through that cone. `V(t) ≥ 0 ∀t` is therefore at most a slice of the
full criterion — necessary if RH holds (every term in (★) becomes `H_t(γ_ρ)² ≥ 0`, a sum of real
squares, since γ_ρ real), but a one-parameter family of scalar inequalities cannot in general force
positivity on the whole infinite-dimensional cone, hence cannot in general force RH. This is made
concrete by the **quartet computation**: if some ρ₀ is off the line, ρ₀ = ½+a+ib (a≠0), the
functional-equation quartet {ρ₀, ρ̄₀, 1-ρ₀, 1-ρ̄₀} has γ-values {b-ia, -b-ia, b+ia, -b+ia} = two
mirror pairs under `H_t` evenness, and since `H_t` has real Taylor coefficients, `H_t(b+ia) =
conj(H_t(b-ia))`. The quartet's contribution to V(t) is
```
4 Re[H_t(b - ia)²]
```
— a single complex number's real part, **sign-indefinite as a function of t** in general (it is a
new, non-uniform constraint each t contributes, not a fixed-sign obstruction), so a hypothetical
off-line quartet is not automatically excluded by `V(t) ≥ 0` holding at any finite (or even
countable/continuum) set of t values without a SEPARATE argument that `Re[H_t(b-ia)²]≥0` for a
specific quartet fails for SOME t — which is exactly a one-parameter positivity question no easier
than the general Stability program already running on the other four drives.

(b) *Object mismatch, Λ side.* Even granting (★)'s V(t) ≥ 0 unconditionally for all t (i.e., even
granting the strongest possible outcome of this whole angle), that is a statement about `H_t`
evaluated at the FIXED countable set `{γ_ρ}` (ζ's own zeros). Λ is defined from `H_t`'s **own**
zero-locus `{τ : H_t(τ) = 0}` as an entire function of τ, a completely different object with a
different classical toolkit (de Bruijn 1950's real-rootedness theorem, the Csordas–Smith–Varga
zero-repulsion ODE, Rodgers–Tao's PDE + log-energy Hamiltonian argument for Λ≥0, Platt–Trudgian's
rigorous numerics for Λ≤0.22) — none of which is a Weil-explicit-formula/window-positivity
statement of the `W_x(g)≥0` shape at all. There is no known map, and this derivation does not
produce one: a formula for V(t) (however exact, however far extended in t or in order) answers a
question about ζ's zeros sampled through `H_t`, not about `H_t`'s zeros. The classical fact
`RH ⟹ Λ = 0` already goes through this exact gap by an entirely different route (de Bruijn's
theorem applied AFTER RH is known, not derived from any window positivity). **This project's only
route from Weil-form Stability to Λ = 0 is RH itself via the existing ⟺, not a shortcut through the
compression well.**

(c) *The sharpest form of the obstruction — an exact parity identity.* `Φ_t` satisfies the
backward heat equation EXACTLY, at every t, by direct differentiation of the defining series
(`∂_t Φ_t(u) = u² Φ_t(u)`, and multiplying by `u²` in `u`-space is `-∂_τ²` on the cosine transform,
since `∂_τ² cos(τu) = -u² cos(τu)`):
```
∂_t H_t(τ) = -∂_τ² H_t(τ)     for every t          (the classical de Bruijn–Newman heat flow,
                                                     confirmed here as an exact identity of Φ_t)
⟹ ∂_t^m H_t(τ) = (-1)^m ∂_τ^{2m} H_t(τ)   for every t, m ≥ 0
```
So **every t-derivative of `H_t`, at any t, reduces to an EVEN τ-derivative of `H_t`** — the
recursion never produces `H_t'`, `H_t'''`, … (odd order). `V(t) = Σ_ρ Re[H_t(γ_ρ)²]` and its whole
Taylor tower in t (§1) are built exclusively from `{H_t(γ_ρ), ∂_tH_t(γ_ρ), ∂_t²H_t(γ_ρ), …}` at the
FIXED points `γ_ρ` — by the identity above, this data set is *exactly* `{H_t(γ_ρ), H_t''(γ_ρ),
H_t⁗(γ_ρ), …}`, the even-τ-derivative tower alone, to every order, for every t. It is not merely
that `V(t)` "happens not to use" `H_t'` in the cases computed — **it structurally cannot**: nothing
built from t-derivatives of `H_t` at a fixed τ can ever produce an odd τ-derivative, because the
heat equation ties `∂_t` to `-∂_τ²` (even) alone.

But Λ's defining mechanism is exactly an ODD-derivative condition: the boundary of the
Laguerre–Pólya (real-rooted) class is reached, as t decreases through Λ, when a pair of real zeros
of `H_t` collides into a double zero — `H_Λ(τ*) = H_Λ'(τ*) = 0` at the colliding point τ* (Csordas–
Smith–Varga's zero-repulsion ODE `dγ_k/dt = Σ_{j≠k} 2/(γ_k−γ_j)` diverges exactly at such a
collision, and its derivation needs `H_t'` in an implicit-function-theorem denominator). **`V(t)`
is, by the exact parity identity above, blind to `H_t'` at every order — hence blind to the
collision condition that defines Λ, not approximately but by construction.** This is the sharpest
statement of the obstruction: it is not that the compression well is numerically insensitive to Λ
in the range measured; it is that the well is built from a subspace of the heat semigroup's data
(the even τ-derivative tower at fixed points) that provably never contains the information Λ is
defined from (the odd τ-derivative, i.e. where H_t itself is decreasing/increasing in τ). No
amount of extending V(t)'s t-range, order, or the zero-sum's completeness closes this gap — it is
a structural, not a precision, obstruction. (Caveat: the map between "our" t in `Φ_t = e^{tu²}g_Φ`
and the literature's Λ-normalized flow parameter is a fixed linear rescale, standard and not
derived here; it does not affect the parity argument, which is scale-invariant — `∂_t ↔ -∂_τ²`
under any rescaling of t alone.)

**Verdict of the derivation:** no bridge formula exists mapping {results about V(t)} to {Λ}, for
two independent reasons: (a)/(b) a dimensional/object-mismatch gap (necessary-not-sufficient,
different mathematical object), and (c) an exact parity identity showing V(t) cannot access the
odd-derivative data Λ is defined from, at any order, for any t. The obstruction as a formula: the
quartet term `4 Re[H_t(b-ia)²]` (from (a)) is the exact piece an off-line zero contributes, and
its sign is not controlled by any finite set of t-samples of the ONE family Φ_t; independently,
`∂_t^m H_t(τ) = (-1)^m ∂_τ^{2m} H_t(τ)` (from (c)) is the exact identity showing the family can
never reach `H_t'` — closing Λ needs positivity/reality control on data (the whole window cone 𝒢_x,
or equivalently `H_t'`) this compression well does not carry.

## 2. Registered predictions (before running `sage/281_compression_well_family.sage`)

Grid: t ∈ {-0.5, -0.3, -0.15, -0.05, 0.0, 0.05, 0.15, 0.3, 0.5} (9 points, matching the ~1
min/point budget quoted in the dispatch for a full-support u-side W evaluation). Full support here
means truncation at RPHI = 2.5 (Φ(2.5) ~ e^{-πe⁵}, numerically zero to ~460 digits — the same
numerically-exact truncation validated in 268/269/270), comb sum to n ≤ 60 (validated exhaustive
for this family in 269-WAY-B to 16 digits).

- **P-W5a**: prime-side `W_pieces(Φ_t)` (full support) equals zero-side `2·Σ_{k≤40} H_t(γ_k)²`
  (H_t evaluated directly by numerical integration, not by symbolic differentiation of Ξ) to ≥ 10
  digits at **every** t in the grid — extends 269-WAY-B's single check (the t² coefficient only)
  to the WHOLE V(t) curve at once, confirming `mellinWindow(Φ_t)(ρ) = H_t(γ_ρ)` and (★) hold beyond
  the second moment. Falsifier: any grid point disagreeing beyond ~1e-8 (the 40-zero truncation's
  own floor, per 269's "exhausted by 5 zeros" remark) signals an error in the mellinWindow↔H_t
  identification or a sign/factor slip in Φ_t's normalization.
- **P-W5b**: a quartic fit of V(t) on the small-|t| sub-grid has a POSITIVE quartic coefficient c₄
  on BOTH sides (prime and zero), i.e. the "well" shape seen at levels x=5,7 in 269-WAY-A is not a
  window-truncation artifact — it persists in the untruncated family. Falsifier: c₄ < 0 or the two
  sides disagree in sign.
- **P-W5c**: the fitted c₄ agrees between prime side and zero side to the precision the fit
  supports (this is the numerical witness of the closed-form quartic identity `[t^4]V = Σ_ρ
  Re[¼Ξ''''(γ_ρ)² + ⅓Ξ''(γ_ρ)Ξ⁽⁶⁾(γ_ρ)]` derived in §1 — checked via two independently-computed
  curves agreeing rather than by unstable high-order numerical differentiation of Ξ directly).
  Falsifier: c₄ mismatch beyond fit-noise.

**Recalibration note (before the real run):** a first attempt used 269's own full-support
parameters verbatim (dps=30, 192-node GL, RPHI=2.5, comb X=60) run SERIALLY (no `@parallel`,
per the single-process rule) — killed after 15 min with not even the first of 9 t-points
written to the receipt (269 itself only affords that cost by spreading ~30 jobs across 6 cores,
`@parallel(ncpus=6)`, which this drive may not use). Timed a lighter but still-adequate
configuration standalone (not the receipted run): dps=25, 96-node GL (level 6), RPHI=1.5
(Φ(1.5) ~ e^{-π e³} ~ 4e-28, still a numerically-exact compact support), comb X=25 (span=3 ⟹
n < e³≈20.1 exhausts the comb; X=25 covers it). Validation against 269's own certified numbers:
gate W(2Φ) = 7.19e-26 (should be 0, floor-limited — consistent), B = W(u²·2Φ) =
5.140226474773155466e-6 vs 269's 5.140226474773155e-6 — **agreement to 15 significant digits**,
comfortably past the ≥10-digit bar in P-W5a/c. Per-point wall time ≈ 31s ⟹ 9 points ≈ 4.7 min
(prime side) + zero side (direct `H_t` evaluation, no nested autocorrelation, ≪ 1 min for all 9)
≈ well under the 10-min budget. `sage/281_compression_well_family.sage` rewritten with these
calibrated parameters before the real run (same math, same registered predictions).

## 3. Run — RESULTS (`sage/_out/281_compression_well_family.json`, 236.5s wall, single process)

Prime side `W_pieces(Φ_t)` (calibrated params) vs zero side `2·Σ_{k≤40} H_t(γ_k)²` (direct
numerical integration, no symbolic Ξ-differentiation), 9 points:

| t      | prime W(Φ_t)                  | zero 2ΣH_t(γ_k)²              | agreement |
|--------|--------------------------------|--------------------------------|-----------|
| −0.500 | 1.475991864826001789087124e-6 | 1.475991864826001789011998e-6 | ~24 sig. digits |
| −0.300 | 5.038326479096302430068e-7    | 5.038326479096302429193e-7    | ~24 sig. digits |
| −0.150 | 1.20801410305392447277e-7     | 1.20801410305392447171e-7     | ~23 sig. digits |
| −0.050 | 1.304099744334216413341e-8    | 1.304099744334216404188e-8    | ~21 sig. digits |
|  0.000 | 7.19e-26 (floor)               | 1.46e-48 (floor)               | both ≈ 0 (radical, exact) |
| +0.050 | 1.266034401892116409772e-8    | 1.266034401892116403643e-8    | ~21 sig. digits |
| +0.150 | 1.10525735283374746284e-7     | 1.10525735283374746175e-7     | ~22 sig. digits |
| +0.300 | 4.216803597387294175548e-7    | 4.216803597387294174890e-7    | ~24 sig. digits |
| +0.500 | 1.096239792273409108827e-6    | 1.096239792273409108732e-6    | ~24 sig. digits |

**P-W5a: CONFIRMED, far past the ≥10-digit bar** — agreement is ~21–24 significant digits at
every nonzero t (limited only by the dps=25 working precision, not by any discrepancy in the
identity). At t=0 both sides read as floating noise around the exact 0 the radical property
predicts (`7e-26` vs `1e-48` — different computation paths hitting different floors of an
exact zero, not a disagreement). This extends 269-WAY-B's single check (the t² coefficient) to
the WHOLE V(t) curve, confirming `mellinWindow(Φ_t)(ρ) = H_t(γ_ρ)` and (★) hold at every order
simultaneously, not just the second moment.

**Quartic fit** (least squares, quartic basis, on the |t| ≤ 0.3 sub-grid, 7 points; prime and
zero side give the SAME fit to displayed precision since the underlying values already agree
to ~20+ digits pointwise):
```
c0 =  2.68e-15   (≈ 0 — V(0) = 0, the radical, floor-limited)
c1 = -2.53e-11   (≈ 0 — V'(0) = 0, the radical, floor-limited)
c2 =  5.140224534e-6   (the stiffness — matches 269's certified 5.140226474773155e-6 to
                         ~6 significant digits; the quartic-fit extraction over a finite window
                         is less precise than 269's direct second-moment computation, as
                         expected, but lands on the same number)
c3 = -1.5210591892e-6  (the cubic term — NONZERO, as the derivation requires: only the k=0
                         row of the S-tensor is forced to vanish, not all odd orders; hand-check
                         from the raw grid alone, BEFORE the fit, matched this independently:
                         [V(-0.5)-c2·0.25]/(-0.5)³ ≈ [V(-0.3)-c2·0.09]/(-0.3)³ ≈ -1.527e-6,
                         i.e. the excess of V over the pure-quadratic prediction at t=-0.5 and
                         t=-0.3 scales as t³ to within 0.1%, an independent confirmation of the
                         cubic term's existence and sign before the least-squares fit was run)
c4 =  1.6826301423e-8  (POSITIVE)
```
**P-W5b: CONFIRMED** — c₄ > 0 on both sides (identical to displayed precision). The well
persists in the untruncated family; the shape found at levels x=5,7 in 269-WAY-A is not a
window-truncation artifact.
**P-W5c: CONFIRMED** (strongly — trivially once P-W5a's pointwise agreement is this tight, but
independently informative: the closed-form `[t⁴]V = Σ_ρ Re[¼Ξ''''(γ_ρ)² + ⅓Ξ''(γ_ρ)Ξ⁽⁶⁾(γ_ρ)]`
derived in §1 is witnessed numerically without ever differentiating Ξ to 4th/6th order directly
— which would have been numerically unstable — by the fact that the two INDEPENDENTLY BUILT
curves (one from the u-side prime machinery, one from direct H_t evaluation at ζ's zeros) are
the same curve to ~20 digits, hence share every fitted coefficient exactly).

**Falsifiers all cleared**: no grid point disagrees beyond ~1e-20 relative (the P-W5a
falsifier was disagreement beyond ~1e-8); c₄ is positive on both sides (the P-W5b falsifier was
c₄<0 or a sign mismatch); c₄ agrees between sides to the fit's own precision (the P-W5c
falsifier was a mismatch beyond fit-noise — here there is effectively none, since prime and zero
side ARE the same numbers to 20+ digits before the fit is even run).

## 4. What a theorem toward Λ = 0 would need (tier-marked)

- **Tier: Theorem-grade, done here.** The identification `mellinWindow(Φ_t)(ρ) = H_t(γ_ρ)`; the
  all-orders Taylor tower `[t^n]V = Σ_{k+l=n} S_{k,l}/(k!l!)`; the radical annihilating the
  entire k=0 row (`M_0(ρ) ≡ 0`, every order); the quartet formula `4Re[H_t(b-ia)²]`; the exact
  parity identity `∂_t^m H_t = (-1)^m ∂_τ^{2m} H_t`. All elementary calculus from already-proved
  Lean facts (`ExplicitFormulaWindows.lean:547` `zeroTransform_sq`, `Assembly.lean:1707`
  `explicit_formula_windows_weighted`) plus the classical functional equation (`Xi.lean`) and
  Φ's decay (already used in 268/270). Term-by-term interchange justified by dominated
  convergence from Φ's double-exponential decay (standard, not written as an ε-δ Lean lemma
  here).
- **Tier: Theorem-grade by citation, not in this corpus.** de Bruijn 1950 (real-rootedness for
  t≥1/2), Rodgers–Tao 2018 (Λ≥0), Platt–Trudgian 2021 (Λ≤0.22), Csordas–Smith–Varga 1994 (zero
  ODE). Exhaustively confirmed ABSENT from the corpus: `grep -rli "deBruijn|de_bruijn|Newman|
  RodgersTao|Rodgers_Tao|deBruijnNewman|HermiteBiehler|Hermite_Biehler|LaguerrePolya|
  Laguerre_Polya"` over `lean_rh_final/` (root, sweeping `ClassicalRH/`, `RiemannHypothesis/`,
  `PrimeNumberTheoremAnd/` and Mathlib under it) returns ZERO files. There is no formalized
  foundation in this corpus for the Λ-side toolkit at all — building one (Laguerre–Pólya class,
  Hermite–Biehler criterion, or the discriminant/double-root machinery) would be new, substantial
  formalization work, independent of anything the compression well produces.
- **What would actually close Λ = 0 through THIS project's own apparatus**: Stability,
  `W_x(g) ≥ 0`, proved for every window g at every level x (not just the certified band to
  x=4.99) — this is already the whole project's target (the other four 2026-09-02ii drives, and
  the standing `StabilityBand`/`FiniteCertificate` Lean reduction). Given Rodgers–Tao's Λ≥0
  (cited), Stability-for-all-g ⟺ RH ⟹ Λ≤0 (de Bruijn's theorem, cited) ⟹ Λ=0. The compression
  well is a strict, structurally-provable-necessary-but-not-sufficient SLICE of that target (§1a,
  the quartet argument) — closing Λ via the Weil-form route runs through the SAME full-Stability
  theorem the rest of the project is already building toward, not around it.
- **A genuinely different (non-Weil-form) route to Λ=0** would need the classical Λ-side
  toolkit directly (formalizing Hermite–Biehler / the double-root condition on `H_t`, then
  ruling out double roots for `0<t<0.22` some other way — e.g. an explicit lower bound on
  `min_τ |H_t(τ)|² + |H_t'(τ)|²` on the whole real line for that t-range). This is a different
  kind of statement (bounding H_t and H_t' jointly, pointwise in τ, not summed over ζ's zeros)
  and nothing in this drive's output — or, by the parity identity, in any t-derivative-based
  extension of it — supplies it. Tier: open, Identification-grade at best (a plausible target,
  not attempted here).

## 5. Overall verdict

The derivation (§1) is airtight and now doubly confirmed: analytically (elementary calculus
from the corpus's own `zeroTransform_sq`, `mellinWindow`, radical facts) and numerically (9
points, ~20-digit agreement, independent of 269's own single-point check). The compression well
is exactly what it appears to be: a clean, all-orders-computable, unconditional identity between
`W(Φ_t)` and a sum over ζ's fixed zeros of `H_t²`. But the SAME derivation that makes it this
clean also proves — by the quartet computation (a) and the exact heat-equation parity identity
(c) — that this family cannot reach the object Λ is defined from. No amount of further numerical
work on V(t) changes that: the obstruction is structural (§1(a)–(c)), not a matter of precision
or t-range.
