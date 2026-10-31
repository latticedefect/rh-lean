# photon_index — proposal (registered 2026-10-30; one unregistered probe preceded it, disclosed below)

Tom: "e8 magic angle and the wick rotation", then "register it". Reading: on the line every angle is real
(`q^s + q^{1−s} = 2√q cos(t log q)`, sealed `tree_on_line`); off the line the angle is Wick-rotated (cos → cosh). At finite
level exactly one angle is imaginary, the photon (`photon_outside_band`): a Pontryagin Π₁ structure. For ζ the photon is the
pole (s = 0, 1; γ = ±i/2). Claim: ζ's window form is a Π₁ form plus the photon square:
`W_x − 2·M₀M₀ᵀ` (the pole square removed) has exactly one negative direction at every level, and positivity of `W_x` is the
photon paying for it — the shape of the Lean door `zeta_ne_zero_of_photon_double` (work_swing/Krein.lean).

Disclosure: an unregistered probe (scratch, 2026-10-30 ~22:55) computed the ζ index at the seven levels below and found 1
at each (most negative −2.16 … −11.22). This registration adds the controls and the deformation test and re-runs ζ.

## Method
Smooth-window harness of `edge_scan.py` / `dh_window.py` (basis `(1−u²)⁴P^{(8,8)}_{2j}`, J = 40 + 30a, T = 300, float64;
clean to the float floor for a ≤ 2). Index = number of eigenvalues of the pencil `(form, Gram)` below `−1e−9`.
(Z) ζ: index of `W_x − 2M₀M₀ᵀ` and of `W_x`, `x ∈ {2.99, 4.48, 7.39, 12.2, 20.1, 33.1, 54.6}`.
(L4) `L(s, χ₋₄)` (entire, no pole): index of `W_x` at `a ∈ {1, 1.5, 2}`.
(DH) Davenport–Heilbronn (entire, zero at 0.8085 + 85.699i): index of `W_x` at `a ∈ {1, 1.5, 2}`.
(D) deformation of ζ's prime weights by `λ ∈ {1 − 1e−3, 1 − 1e−6, 1 + 1e−6, 1 + 1e−3}` at `x = 20.1`: index of
`W_λ − 2M₀M₀ᵀ` and of `W_λ`.

## Registered predictions
P1: ζ: index(`W_x − 2M₀M₀ᵀ`) = 1 and index(`W_x`) = 0 at all seven levels.
P2: L4: index(`W_x`) = 0 at all three supports (no photon, no negative direction).
P3: DH: index(`W_x`) = 0 at a = 1, 1.5 and ≥ 1 at a = 2 (a negative direction with no photon to pay for it).
P4: deformation: index(`W_λ`) ≥ 1 for every `λ ≠ 1` tested (the photon cannot pay), and index(`W_λ − 2M₀M₀ᵀ`) ≥ 2 for at
least two of the four (the extra negative direction is the one the arithmetic weights remove).
POS if P1–P3 hold and P4 holds; NEG if P1 fails at any level; MIXED otherwise. Cap 30 min; verdict in RESULTS.md; §8 if NEG.
