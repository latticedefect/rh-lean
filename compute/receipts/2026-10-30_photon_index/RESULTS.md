# photon_index — RESULTS

VERDICT: POS — ζ's Weil window form is a Pontryagin Π₁ form plus the photon (pole) square, at every level tested, and the
controls behave as the Wick-rotation reading predicts. P1: index(`W_x − 2M₀M₀ᵀ`) = 1 at `x = 2.99, 4.48, 7.39, 12.2, 20.1,
33.1, 54.6` (negative eigenvalue −2.165, −3.099, −4.302, −5.663, −7.224, −9.048, −11.220; the next eigenvalue at the float
floor) and index(`W_x`) = 0 at all seven. P2: `L(s, χ₋₄)` (entire, no pole): index 0 at a = 1, 1.5, 2. P3: Davenport–Heilbronn
(entire, off-line zero at 0.8085 + 85.699i): index 0 at a = 1, 1.5 and exactly 1 at a = 2 (−0.703). P4: ζ with prime weights
scaled by λ at x = 20.1: index(`W_λ`) = 2, 2, 16, 17 and index(`W_λ − 2M₀M₀ᵀ`) = 3, 3, 16, 17 for λ = 1 − 1e−3, 1 − 1e−6,
1 + 1e−6, 1 + 1e−3.

## Reading
* On the line every angle is real (`2√q cos(t log q)`); the photon/pole (γ = ±i/2) is the one Wick-rotated (imaginary)
  angle. ζ's form = (one negative square) + (photon square), and the photon pays exactly: the shape of the Lean door
  `zeta_ne_zero_of_photon_double` (work_swing/Krein.lean, compiled).
* DH has the negative direction and no photon to pay for it (it is entire): index 1, negativity. L(χ₋₄) has neither.
* Off the arithmetic weights the single photon cannot pay: lowering the primes adds two negative directions, raising them by
  1e−6 tips the whole near-null pocket negative (16 directions — the pocket is the zeros' fingerprint).
* By the explicit formula, under RH `W_x − 2M₀M₀ᵀ` is (sum over zeros, PSD) − (rank one): index ≤ 1 is a consequence of RH;
  this run measures it with controls, it does not prove it. What remains for the door is the Π₁ split built arithmetically
  with the photon vector of norm ≤ 1.
