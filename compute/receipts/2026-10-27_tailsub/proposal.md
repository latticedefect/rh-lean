# tailsub -- proposal (written BEFORE any computation; branch exp/tailsub, worktree .worktrees/tailsub)

Question: does the numerics at the five cached photon levels (p = 5003, 10007, 20021, 50021, 100019) look like the statement
`TailSubordinate` (new-physics/openai-math/lean/OAI/Bridge/LeeYangPrimes.lean l.140-155; used by
`LevelTower.riemannHypothesis_of_level_boxes`, LevelTower.lean l.141-155)?

    for every omega in (0,1] there is one M >= 0 such that for every level k, 1/R_k extends analytically to
    box(1/2+omega, 0, sqrt(5 log N_k)) = [1/2+omega, 3] x [-Y_k, Y_k],  Y_k = sqrt(5 log N_k),
    agreeing with 1/R_k on Re w = 3, with |1/R_k(w)| <= M exp((Im w)^2 / 2).

(The extension, if it exists, is 1/R_k itself: R_k is meromorphic, the box is connected, Re w = 3 has accumulation points. So
"analytic extension" = R_k has no zero in the box; its simple pole at s = 1 (the photon) becomes the zero of 1/R_k.)

## What is evaluated (match to the Lean, and where it cannot be literal)

Lean (PhotonLevel.lean l.357-386): F = M/(6 X^s Gamma(s)), X = sqrt(q)/2pi, M(s) = int_1^oo (theta_S - S0)(t^{s-1} + t^{1-s}) dt
+ S0/(s-2) - S0/s; R = F - lam^{s-2} Lambda_b(2-s)/(X^s Gamma(s)), lam = sqrt(Q/q), Lambda_b = (sqrt(Q)/2pi)^s Gamma(s) L_b.
Using lam * scale q = scale Q this is  R(s) = [ M(s) - 6 X^{2-s} Gamma(2-s) L_b(2-s) ] / (6 X^s Gamma(s)).  N_k = window = p // 108 (46, 92,
185, 463, 926); q = p.

The cached levels (compute/sage/front_law, fl_xi_common.py `e_and_star`; rows from `build_level.sage`/brandt_rows, trivial CM(-108) row
G0, S0 = 9, eps = -1) are windowed on L_* = L(eta0) * E, NOT on L(eta0): `Lstar = zeta * L(chi_-3) * (1 + 2*4^-s) * (1 - 3^-s + 3*9^-s)`.
The Lean's E (LevelTower, `E s = heckePoly 0 2 s * heckePoly 1 3 s`) is exactly that factor, and the Lean tower is
`levelTower.R k = E * (levels k).R` -> `Lstar` (LevelTower l.109, `simpa [Lstar]`), i.e. in the Lean the level's R tends to L(eta0)=zeta*L(chi_-3)
and E * R is the thing that tends to L_*. Therefore:

* R_py(s) := [ M(s) - 6 X^{2-s} Gamma(2-s) L_*(2-s) ] / (6 X^s Gamma(s)), with M from S = G0 (this is `Lambda_R/(Y^s Gamma(s))` of
  fl_xi_common.py; identical in form to the Lean's R with L_b replaced by L_*). R_py -> L_* (target zeta*L(chi_-3)*E).
* **Primary reading (A, the Lean's `(levels k).R`):  R_k := R_py / E,  1/R_k = E / R_py,  target L(eta0) = zeta*L(chi_-3),**
  because levelTower pairs E * R_level with R_py. This is an identification of mine, not a theorem and not a Lean level: the Lean's hypothetical
  `levels : N -> PhotonLevel photonTargetEta0` are windowed on 6b = r(n) (the Z[omega] theta, S(0) = 1), the Brandt rows are windowed on L_*
  (S(0) = 9); there is no Brandt level windowed on L(eta0) here, and RESULTS.md says so.
* Secondary reading (B, the literal "zeta*L(chi_-3)*E"): 1/R_py, target 1/L_*. This has poles of the TARGET on Re s = 1/2 at the Ward
  zeros of E (heights 1.16, 2.27, 4.56, 6.80, 6.88, ...), at distance omega from the box, so M(omega) must grow like 1/omega there. Reported alongside.

Computation: double precision, theta_S on a log-t Gauss-Legendre grid (t in [1, 70X]), Lean's M as the sum w*(theta - S0)(e^{su}+e^{(2-s)u}),
Gamma by scipy loggamma (complex), zeta and L(.,chi_-3) by mpmath (dps 15) on the grid, once (level independent). Cross-checked at one
point per level with mpmath at 30 digits (incomplete-Gamma form of fl_xi_common.Lam_lev). Sanity checks before anything else: window
G0(n) = 6 b_*(n) for 1 <= n < N, Fricke theta(1/y) = y^2 theta(y), R_py - L_* tiny at moderate s.
Rows: 5003, 20021, 50021 read from new-physics brandt_rows (read only); 10007 and 100019 rebuilt with compute/sage/front_law/build_level.sage
(output under this folder, gitignored .npz, sha256 in RESULTS.md).

## Box and grid
Levels: p = 5003, 10007, 20021, 50021, 100019; N_k = 46, 92, 185, 463, 926; Y_k = 4.375, 4.755, 5.109, 5.540, 5.844.
omega in {0.05, 0.1, 0.25, 0.5} => left edges 0.55, 0.60, 0.75, 1.00 (nested boxes). One grid of the largest box, Re s in [0.55, 3]
(step 0.01 up to 1.5, 0.05 beyond), Im s in [0, Y_k] step 0.01 (R(conj s) = conj R(s), e^{-y^2/2} even); points lie on every
sub-box's boundary. Boundary and interior both scanned (|G| e^{-y^2/2} is log-superharmonic: the max need not sit on the boundary, so
the interior is scanned, not only the boundary); local maxima refined by Nelder-Mead on the continuous function. Zero count: winding
of R along the closed boundary of each sub-box (E has no zero in Re > 1/2), Z - P = winding with P = 1 (s = 1), plus min |R| over the box.
Target values: same box, 1/(zeta L(chi_-3)) [A] and 1/L_* [B]; s = 1 set to 0.

## Registered expectations (before the run)
(i) At every cached level R_k (both readings) has no zero in any of the four boxes (zeros of zeta*L(chi_-3): none below height 8.04, and all
    on Re = 1/2 anyway; the level's Ward-zero pairs sit within ~1e-6 of Re = 1/2 below the front 0.116*sqrt(p)); winding = -1 (one pole).
(ii) M_k(omega) := max over the box of |1/R_k(w)| e^{-(Im w)^2/2} is bounded in k, and approaches the target's value
    max |1/target| e^{-t^2/2} on the same box (A: 1/L(eta0); B: 1/L_*); the max sits at LOW height (the weight e^{-y^2/2} kills anything above
    y ~ 3), near the left edge for small omega; M_k(omega) grows as omega -> 0 (like 1/omega for B). Deviation of M_k from the target at p = 5003
    for omega = 0.05 is the thing most likely to be visible (smallest level). One M per omega is then visible numerically at these five levels.
(iii) Height needed: the box top Y_k = sqrt(5 log N_k) first passes height 8.0397 (first zero of L(chi_-3)) at N = 4.1e5, p ~ 4.4e7; passes
    14.1347 (first zero of zeta) at N = 2.3e17, p ~ 2.4e19; passes the E-Ward zero 6.80 (resp. 6.88) at N = 1.0e4, p ~ 1.1e6. These zeros lie on
    Re = 1/2, at distance omega to the LEFT of the box, so the box never contains them; what happens there is whether the level's error stays below
    an omega-dependent size. Because of the weight e^{y^2/2} (= N^{5/2} at the top edge) the statement is very slack at these heights: it allows
    |R_k| as small as N^{-5/2} up to the constant M. So the content of TailSubordinate lies at p far beyond computation; these five levels test only
    the low-height part (y <= 5.8), where the max of |1/R| e^{-y^2/2} lives.
Not claimed: nothing here says anything about p -> infinity, nor about RH.

Limits: about 30 min compute, nice 10, this folder only.
