# exp_front_law — proposal (written 2026-10-26 before any run; only the coefficient arrays were inspected, by `peek.py`)

## The hint (register §C4, verbatim)
"LP §0.4 #1: 'Not written: the front as a function of p from the level's own data (the level error against the zero gaps,
the Gross weights, the Ward zeros) … Test: the collision condition on the cached levels, and the predicted front against the
measured one'. Tom: 'zeros moving to ½'; 'when the constraints tighen the zeros show up and its where nothing is'. Stitch (2):
HB + pinning 'the question is whether it constrains the growth of the front in p'."
QUESTION (register): is the front (5.2, 10.5, > 20 at p = 5003, 20021, 50021) predicted by the collision condition (a level zero
leaves the line at the first height where the level error |R_k − L_*|, rate e^{−4π√p/108}, exceeds half the gap between an
L(η₀) zero and the nearest Ward zero of E at 2 or 3), and does HB + pinning give the same growth in p?
Tom, this run: "run c4 and c5 something is missing".

## What I found in the record before designing (M3)
* The "measured front" 5.2 / 10.5 is not a measurement. It is the formula t_f = (2c/π)√p with c = 4π/108, i.e.
  t_f = 8√p/108 = 0.0741√p (5.24, 10.48, 16.57, 23.43), penciled 2026-10-20: transcript register l.133 ("Front t_f ≈
  0.074√p: 5.2, 10.5, 16.6, 23.4", transcript only) and `new-physics/openai-math/lean/OAI/Bridge/Front.lean` l.15–17
  (docstring; `zero_free_below_front` assumes `‖R − L‖ ≤ A·e^{−c√q + π|t|/2}` as a hypothesis `hrate`). The "> 20" at 50021
  is the top of the certificate box [0.3, 20] in `PHOTON_RESULTS.md` (16/16 on the line), not a front.
* `StrongFrontExp.lean` (Bridge, not sealed here) l.3–15: "the front is at |t| ≈ (c/(2π))√q", from `‖1/Γ‖ ≈ e^{π|t|/2}` times
  an exponentially small numerator.
* Three different "fronts" exist, on two different functions:
  (F1) register / §0.4 #1 / `Front.lean`: t_f = 8√p/108, the height where e^{π t/2}·e^{−4π√p/108} = 1; quoted against the
       symmetric photon level Ξ_p (trivial CM(−108) row, target L_* = L(η₀)·E, L(η₀) = ζ·L(χ₋₃)), whose collided pairs are
       L(χ₋₃) / E₂ pairs. A heuristic threshold, no tolerance, no prefactor.
  (F2) `forward_zeros` T3 (η row, target L(η) cubic, conductor 108): first height where |F_p − L(η)| ≥ ε on a vertical
       line, ε = 1e−6: empty / 3.11 / 9.71 at σ = ½ (5003 / 20021 / 50021). An absolute error of F = Λ_S/(6 X^s Γ(s)).
  (F3) `exp_sector_split` (η row): first sector zero on Re s = 1 farther than δ = 1e−6 from the zero predicted by the phase
       of Φ(s) = 6Γ(s)(√p/2π)^s L(η, s): Λ⁺ 0.69 / 6.50 / 14.53, Λ⁻ 5.77 / 19.11 / 38.29. A zero displacement.
  The register sentence "below the front the level's zeros are L(η)'s to 1e−7; above it collided pairs (an L zero next to a
  Ward zero of E)" joins (F2) (η row, L(η) cubic) and Ξ_p's collided pairs (photon row, L(η₀)·E): two functions.
* What the sealed Lean controls. `RH.CMStrip.F_sub_L_eq` is an exact identity: 6 X^s Γ(s)(F − L)(s) = E(s) with
  E(s) = −6∫₀¹ θ_a t^{s−1} + ∫₁^∞ θ_{S−6a} t^{s−1} − ∫₁^∞ θ_D t^{1−s} (three Mellin pieces). With the Fricke relations this is
  E = Mellin transform of the edge theta g(t) = θ_S(t) − 6θ_a(t) over (0, ∞). `norm_F_sub_L_le` bounds |F − L| by
  ‖1/Γ(s)‖·(C·2/(6√q) + 480 X³ e^{−N/(4X)}·tailConst): rate e^{−(π/2)√p/108}, one eighth of the measured exponent 4π√p/108,
  and with ‖1/Γ‖ ~ e^{π t/2} this proves a front only at t ≈ √p/108. `strip_tendsto` and `strip_zeros_light_up` are
  qualitative (no height). The sealed explicit formulas (`level_explicit_formula_edges*`, `Qlevel_edges`, `logDeriv_Lam_right`)
  count/weigh zeros; their archimedean term log(√q/2π) + ψ(s) is the phase velocity φ′(t) of the level's completed function,
  which enters the front below as the denominator. So (F2) and (F3) are both functionals of the one Lean quantity E; (F1)
  is not covered by any sealed node (Ξ_p lives in Bridge `PhotonRenorm`, `PhotonFrontAny`).

## The question, in my words
Is there an identity for where a finite level stops copying its limit, from the level's own data? Concretely: (a) an exact
formula for the displacement of each level zero from its limit position in terms of E; (b) a closed form for E itself
from the edge structure of the level (window N = ⌊p/108⌋, the coefficients past the window, the dual); (c) from these, the
front at any tolerance as a function of p, tested at levels not used to derive it. The register's collision condition for
Ξ_p is tested as stated, beside it.

## Derivation (done before the run; to be tested, not assumed)
D1 (first-order displacement, exact to O(|E/Φ|²)). On Re s = 1, Λ_S = Φ + E. Λ⁺ = Re Λ_S, Λ⁻ = i Im Λ_S (sector split §1.5).
  A zero t_k of Re Φ (resp. Im Φ) moves to t_k + Δt_k with
      Δt_k⁺ = −Re E(1+it_k) / ∂_t Re Φ(1+it_k),   Δt_k⁻ = −Im E(1+it_k) / ∂_t Im Φ(1+it_k),
  and |∂_t Re Φ| = |Φ|·φ′ at a zero of Re Φ (φ = arg Φ), so |Δt_k^±| = |Re or Im E| / (|Φ| φ′). Λ⁺ feels Re E, Λ⁻ feels Im E.
D2 (the edge theta). E(s) = ∫₀^∞ g(t) t^{s−1} dt, g = θ_S − 6θ_a, θ_c(t) = Σ c(n) e^{−λ n t}, λ = 2π/√p. For t ≥ 1 the S side
  gives g = Σ_{n≥n₀} (S − 6a)(n) e^{−λnt} = O(e^{−λNt}); for t ≤ 1 the two Fricke relations give g = t^{−2}[θ_D(1/t) −
  6εN Σ_m a(m) e^{−λ mN/t}] = O(e^{−λN/t}) (N here = p/108, L(η) root number ε = +1). If the level's edge is a product
  structure (CM direction × j direction, the Fricke involution swapping them), the natural closed form is
      g(t) ≈ C t^{−k} e^{−λN(t + 1/t)},  so  E(s) ≈ 2C K_{s−k}(2λN),  2λN = 4π√p/108 =: 2X,
  a K-Bessel function of imaginary order. This explains the measured rate e^{−4π√p/108} at small t (the saddle of
  e^{−λN(t+1/t)} at t = 1) and predicts what the record's e^{π t/2} heuristic misses: |K_{it}(2X)| e^{πt/2} grows like
  exp(−2X·G(t/2X)), G(u) = √(1−u²) − u·arccos u, and stops growing at t ≈ 2X, so the relative error saturates.
  The constants C, k are read from g at t = 1 only (value and log-derivative), not fitted to zeros or fronts.
D3 (front law). From D1 + D2: front(δ) = first t_k with |Re or Im (E/Φ)|(t_k)/φ′(t_k) > δ, with E the K-Bessel form;
  asymptotically t_f(δ) = 2X·u*, G(u*) = log(A/δ)/(2X), i.e. t_f → 2X = (4π/108)√p = 0.1164√p, not 0.0741√p, with an
  X^{1/3}(log)^{2/3} lag. If D2's product form fails, the front law is stated with the exact E (D1) only and the closed
  form is reported as not found.

## What will be computed
Levels: the cached η rows `new-physics/openai-math/research/sage_2026-10-24/brandt_rows/rows_{5003,20021,50021}.npz`
(read-only; Frobenius-fixed cell f = 0, 2, 2 from `fz_common.py`), the 167 / 1013 rows and the PARI table `leta.npz`
(L(η, 1+it), t ≤ 40.6, step 0.001) and zero lists `zeros_<p>.json` from today's
`scratchpad/exp_sector_split/` (read-only), and two new levels p = 10007 (N = 92) and p = 100019 (N = 926) built here in the
scratch folder by a copy of the `rows_data.sage` / `rows_identities.sage` recipe (Brandt module, CM cells, CM-pair theta
series, rows; W cell chosen by A-independence). For Ξ_p: the trivial row G₀ of the same npz files (photon constant kept),
`photon_renorm.sage`'s renormalised R and Ξ_p = ½[Λ_R(s) + Λ_R(1−s)], target L_* = L(η₀)(1 + 2·4^{−s})(1 − 3^{−s} + 3·9^{−s}).
Nothing from new-physics is copied into rh-lean; nothing in either tree is modified.

P1 (gate): E(1+it) two ways — Λ_S (rotated split quadrature, `fz_common.QR`) − Φ (PARI), and the Lean three-piece form
  (mpmath) — at ≥ 5 heights per level. Pass: relative agreement ≤ 1e−8 (1e−6 above t = 30).
P2 (D1): predicted Δt_k^± from the exact E against the measured sector-zero deviations (sector split zero lists at
  167…50021; recomputed zeros at the new levels). Pass: ratio predicted/measured in [0.9, 1.1] for every zero with
  1e−10 < |dev| < 1e−3; refuted if any such zero is off by more than a factor 2.
P3 (D2): g(t) on t ∈ [1/5, 5] at every level; read C, k at t = 1; residual r(t) = log|g(t)| − log|C t^{−k} e^{−λN(t+1/t)}|.
  Pass: |r| ≤ 0.5 on [1/3, 3] at every level (g of one sign there). Refuted if g changes sign on [1/2, 2] or |r| > 2.
P4 (D3): fronts predicted from the K-Bessel E (P3 constants) at δ = 1e−8, 1e−6, 1e−4, 1e−3 for Λ⁺ and Λ⁻, against the
  measured sector fronts, and the predicted (F2) front |F − L| = |E|/(6|X^sΓ(s)|) against `forward_zeros` T3 (σ = ½, 1).
  Pass: every predicted front within one mean zero spacing (π/φ′ ≈ 0.5–0.9) of the measured one at the five old levels
  AND at the two new levels; refuted if off by more than one spacing at either new level. The register's 0.0741√p and the
  sealed Lean bound's front are scored on the same table.
P5 (register hypothesis, Ξ_p): at 5003, 20021, 50021, 10007, 100019 on t ∈ [0.3, 20] (to 26 where cheap): every adjacent
  pair of zeros of Λ_*(½ + it) with gap g; level error e(t) = Ξ_p − Λ_* on the line; predicted off-line iff the error reaches
  the hump: |e| ≥ |Λ_*′|·g/4 at the pair with the sign that closes it (exact double-root criterion for locally constant e)
  and, as registered, the "half the gap" variant |e|/|Λ_*′| ≥ g/2. Measured: sign changes of Ξ_p(½+it) on a step-0.002 grid
  in each pair window against the Λ_* count. Pass (register's): the off-line pairs at 5003 / 20021 are exactly the pairs
  predicted, none missed, no false positive, and the same at the new levels. Refuted: an off-line pair with error below the
  threshold, or an on-line pair above it.
H2 (HB + pinning): stated analytically: on Re s = 1 HB is |Λ_D| = |Λ_S| (equality), right of it domination; whether it
  bounds the front's growth is answered by checking whether D3 uses anything HB supplies.
Verification: one level (5003) recomputed in mpmath (dps 30 + height) for E at 6 heights and for one Ξ_p pair window.
Budget: ≤ 2 h compute, ≤ 4 workers (another experiment shares the machine; load checked before each step, grids scaled
down rather than overrun).

## What refutes the "something missing" reading I am testing
If P3 fails (no single-saddle edge), the front is not a closed form of (N, λ) and the missing piece is not the K-Bessel
saturation; if P4 passes for 0.0741√p as well as for the Bessel law at the new levels, nothing is missing in the record's
form. Either outcome is recorded.
