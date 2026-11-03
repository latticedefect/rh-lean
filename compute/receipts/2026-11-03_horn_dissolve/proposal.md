# horn_dissolve -- proposal (registered 2026-11-03 12:10 EST, before any computation)

Tom: "sonnet for each of them ... this will work in lean ... trust me" (the horn attack, step 2: the dissolving spectrum).
Nothing below has been computed; no timing probe, no smoke test has been run. Scripts: `compute/sage/horn_dissolve/`.

## Question
As the (2,3,n) cone point opens into the PSL2(Z) cusp (n -> infinity), do the Laplace eigenvalues lambda = 1/4 + r^2 of the compact
orbifolds Delta(2,3,n)\H dissolve into PSL2(Z)'s continuous spectrum and resonances, in the quantitative sense of the trace-formula
bookkeeping of `intake/raw/plans_2026-11-03/triangle_geometric/NOTES.md` section 3.3 and `triangle_family/NOTES.md` section 5:
N_n(R) - N_disc^inf(R) ~ (R/pi) log(n/pi^2) + (1/pi) int_0^R Re psi(1+ir) dr + (2/pi) int_0^R Re zeta'/zeta(1+2ir) dr - c0,
the last-but-one term being the zeta part of the continuous density, with its bumps at r = gamma/2 (zeros' ordinates halved)?

## Conventions (from the two NOTES, all from memory of Hejhal / Iwaniec Thm 10.2; NOT re-checked against the books)
* eigenvalues of -Delta on the orbifold H/Delta(2,3,n), lambda_0 = 0 included (r_0 = i/2), counted once each; N_n(R) = #{j : lambda_j <= 1/4 + R^2}.
* spec(Delta(2,3,n)\H) = Neumann spectrum (N, "even") union Dirichlet spectrum (D, "odd") of the hyperbolic triangle with angles pi/2, pi/3, pi/n
  (the orbifold is the double of the triangle). Same for PSL2(Z) = (2,3,infinity): N = even Maass forms, D = odd.
* Smooth laws (all closed forms of `TriangleFamily.lean`, integrated here numerically with scipy):
  K_n(r) = (A_n/4pi) r tanh(pi r) + E_2 + E_3 + E_n, A_n = 2pi(1/6 - 1/n); K_inf with A = pi/3, no E_n;
  W_n(R) = 2 int_0^R K_n dr (so W_n -> (A/4pi)(R^2 - 1/12) + sum (m - 1/m)/12 for R >> n).
  M(R) = 2 int_0^R c(r) dr, c(r) = -(1/4pi) Re (phi'/phi)(1/2 + ir), phi(s) = Lambda(2s-1)/Lambda(2s), computed from mpmath's zeta directly and
  cross-checked against `cont_density_split` ((1/2pi)(Re psi(1/2+ir) - log pi) + (1/pi) Re zeta'/zeta(1+2ir)).
  Par(R) = -(R/pi) log 2 - (1/pi) int_0^R Re psi(1+ir) dr + c0, c0 = 1/2 (Iwaniec: (1/4) h(0) Tr(1 - Phi(1/2)), phi(1/2) = -1; recalled, not checked;
  c0 = 1/4 is the alternative and is reported alongside).
  PSL2(Z): N_disc^inf(R) = W_inf(R) - M(R) + Par(R) + S_inf(R), with S_inf the hyperbolic fluctuation (definition of S_inf).
  Compact: N_n(R) = W_n(R) + S_n(R) (definition of S_n).
* Model: B_n^ex(R) = [W_n - W_inf] + M - Par (exact bookkeeping at finite n); B_n^lim(R) = the closed form in the Question (n >> R).
  D_n(R) := N_n(R) - N_disc^inf(R) - B_n^ex(R) = S_n(R) - S_inf(R) identically. D_n^nozeta := D_n + (2/pi) int_0^R Re zeta'/zeta(1+2ir) dr
  (the model with only the Gamma part of the continuous density).
* Phillips-Sarnak (Fermi golden rule, cusp forms vs. deformation), Wolpert (disappearance of cusp forms), Judge (cone-angle families),
  Colin de Verdiere (degenerations to a cusp): I recall that a Maass cusp form generally does not survive a generic deformation of its
  surface unless it is protected (arithmetic symmetry / vanishing of the relevant L-value or of the coupling), and that the cone point -> cusp
  limit is spectrally a resolvent convergence with the box spectrum filling the continuous spectrum at density (1/pi) log(height). **These
  are recalled, not used as evidence, and not cited as checked.**

## Method
(1) Eigenvalues of Delta(2,3,n)\H: method of particular solutions (Betcke-Trefethen subspace-angle) for the triangle. Eigenfunctions of the orbifold
lift to smooth functions on H, so the polar (Fourier-Legendre) expansion about ONE vertex V of order m converges on the whole triangle:
u = sum_k a_k f_{mk}(rho) cos(mk theta) (N) or sin(mk theta) (D), f_mu the solution regular at 0 of f'' + coth(rho) f' + (lambda - mu^2/sinh^2 rho) f = 0.
In the conformal variable s = log tanh(rho/2) this is f_ss = (mu^2 - lambda sinh^2 rho) f, integrated by scipy DOP853 (rtol 1e-13, renormalised intervals)
vectorised over lambda. The boundary condition (Neumann or Dirichlet) is imposed on the side opposite V, sampled at Gauss-Legendre points; sigma(lambda) =
smallest singular value of the boundary block of the QR factor of [boundary rows; interior rows]; eigenvalues = zeros of sigma, located on a
grid in r of step 0.004 (lambda < 1/4 scanned in lambda) and refined by repeated zoom to 1e-9. Primary vertex: the cone point A (order n).
(2) PSL2(Z): Hejhal's algorithm (Fourier expansion at the cusp, K_{ir} by ODE from an integral start, pullback to the fundamental domain),
even and odd, giving the Maass spectrum with parity up to Rmax, as a reference for N_disc^inf (validated against r_1 = 9.5336952613535575...).
(3) Smooth laws and zeta/phi quantities: mpmath (zeta, digamma), scipy quad.
Ladder: n in {7, 8, 9, 10, 12, 16, 24, 32, 48, 64, 96, 128, 192, 256}, extended to 512, 1024 only if the solver passes V1 there. Rmax = 24
(eigenvalues r <= 24; Neumann and Dirichlet); Rmax raised to 30 if time permits (not for the verdict).

## Validation (before any scored number is read; failure of V1-V3 = "method error", nothing claimed)
* V1 (vertex independence): for n = 7 and n = 12, all eigenvalues r <= 12 computed three times, from the expansions about the vertices of order n, 2, 3
  (three unrelated bases, three different opposite sides): the three lists agree to <= 1e-6 in r, same multiplicities, in both sectors.
* V2 (Weyl / counting): lambda_0 = 0 is found in N and not in D; for every computed n and every R in [2, Rmax]: |N_n(R) - W_n(R)| <= 2.5.
  (Violation = missing or duplicated eigenvalue to be investigated, not a physics statement.)
* V3 (Hejhal): r_1 = 9.53369526135 to 1e-8; the other Maass values quoted from memory (12.1730, 13.7798, 14.3585, 16.1381, 16.6443, 17.7386, 18.1809,
  19.4235, 19.4847, 20.1055) to 2e-4; |N_disc^inf(R) - [W_inf - M + Par](R)| <= 2.5 on [2, Rmax]; cont_density_split numerically (mpmath phi vs split) to 1e-8.
* V4 (refinement stability): n = 7 and 24 recomputed with more modes and more boundary points: eigenvalues unchanged to 1e-8.

## Registered criteria (numeric; thresholds fixed now)
* C1 (counting stays on the smooth law): for every n in the ladder, max_{R in [2,Rmax]} |S_n(R)| <= 1.5 and |mean_R S_n(R)| <= 0.5.
  Refuted if the smooth law drifts (mean |S_n| >= 1) for n >= 64: then the hyperbolic term is not negligible in the dissolving regime and Hyp_n - Hyp_inf matters at
  fixed R.
* C2 (dissolution is the zeta-corrected box): RMS_{R in [6,Rmax]} D_n(R) <= 0.8 for all n >= 24 (D_n = S_n - S_inf, with Maass reference from step (2)).
* C3 (the zeta part is seen): for n >= 64, RMS(D_n) < RMS(D_n^nozeta) (ratio < 1) at least for 5 of the ladder's 7 values n in {64, 96, 128, 192, 256, 512, 1024}
  that were computed. Null expectation of the ratio when the zeta term is unrelated to the data: >= 1.
  Report also the zero-window excess E = sum_{k=1..13} [count of r_j^{(n)} in (gamma_k/2 - 0.3, gamma_k/2 + 0.3) minus count of Maass r in the window
  minus the no-zeta model count] against the model's zeta bump content (about +0.8 per zero), n >= 64.
* C4 (convergence of the remainder): B_n^ex(R) - B_n^lim(R) -> 0 as n grows (max over R <= Rmax below 0.05 at n >= 256; the Lean-proved kernel limit, numerical restatement),
  and RMS(D_n) at n = 256 is not larger than at n = 24 (no deterioration).
* Verdict: POS if V1-V4 pass and C1, C2, C3 all hold; NEG if V1-V4 pass and C1 holds and C3 fails with ratio >= 1 for at least 5 of the 7 n (the data show no zeta-structure
  beyond a hyperbolic-difference of the same size); MIXED otherwise (including C1 or C2 failing). If V1-V4 fail: method error.
* Exploratory, not scored: (E1) eigenvalue trajectories r_j(n); (E2) for each Maass r_M (with parity) the distance to the nearest eigenvalue of the same sector for each n
  (persistence or dissolution of cusp forms), and the same for the eigenvalue nearest to the zeros' halves; (E3) smallest nonzero r_1(n) against the box law
  (pi / log n scale); (E4) the sharp-cutoff identity N_n(R) vs W_n(R) at small R (R < 3) where the box states first appear.

## Not claimed
Any property of the hyperbolic terms; any identification of D_n's limit; Lean statements (none proved here). Numbers are float64; eigenvalues are certified only by
V1/V4 agreement, not by interval arithmetic. The Maass list used before V3 is memory; after V3 it is the Hejhal output.
