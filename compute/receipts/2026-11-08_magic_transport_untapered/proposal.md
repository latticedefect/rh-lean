# magic_transport_untapered — proposal (registered 2026-11-08, before any computation)

Tom: "run it" (the decisive test left open by thesis script 160, `intake/raw/thesis_rh/sage/160_profile_transport.sage`,
read in full; digest `intake/raw/thesis_rh/proof_digest.md` L275–345).

## Background (seen before this run)
Script 160 transported the dimension-8 magic function g (Viazovska; the sorry-free Math Inc port in
`intake/raw/plans_2026-11-02/sphere_packing_mathinc/port/SpherePacking/Dim8/`) into level-x windows,
h_e(w) = g(e^{|w|}) e^{|w|/4} on |w| ≤ L/2, L = log x, projected on the EVEN6 basis (k = 1,3,…,11) and paired with the
σ = ½ window matrix M = P − C + A of thesis script 158. It only had g for u = r² > 2 (the Laplace route
`gRadial_eq_integral_A`), so it multiplied h_e by a Hann taper that is 0 for |w| < log 2 + 0.02 (u < 2.04) and at |w| = L/2.
Its numbers: W = 0.639 (x = 5), 0.185 (x = 13); overlap with the certified minimiser v = 7.4e−5 (x = 5), 2.7e−3 (x = 13);
capture 0.22 (x = 5), 0.95 (x = 13). Two readings were registered and left open: an exact selection rule (g's image and v
in different sectors: the overlap stays ≈ 0 once the window is complete) or the taper confound (the overlap grows).

## What this run adds
g on 0 < u < 2 from the port's analytic continuation, proved in Lean (`AnotherIntegral/A/Representation.lean`
`aRadial_eq_another_integral_main`, `AnotherIntegral/B/AnotherIntegral.lean` `bRadial_eq_another_integral_main`, valid for
0 < u, u ≠ 2), with g = (πi/8640) a′ − (i/(240π)) b′ (`g/Basic.lean:31`), φ₀ = (E₂E₄ − E₆)²/Δ
(`ModularForms/EisensteinBase.lean:90`), ψI = 128((H₃ + H₄)/H₂² + (H₄ − H₂)/H₃²) (`b/Psi.lean:130`, `ψI_eq`).

## QUESTION
With the taper removed (h_e = g(e^{|w|}) e^{|w|/4} on all of |w| ≤ L/2), is the transported magic function's image orthogonal
to the certified minimiser v at x = 5 and x = 13?

## HYPOTHESIS (the selection-rule reading)
S: |⟨v_proj, v⟩| < 0.01 at both levels, untapered.

## WHAT WOULD REFUTE IT
- |⟨v_proj, v⟩| ≥ 0.1 at either level, untapered: the taper confound; no selection rule (verdict negative for S).
- 0.01 ≤ overlap < 0.1 at both levels with neither above: inconclusive.

## GATES (all must pass, else the run is void, verdict inconclusive)
- G1 control: the tapered transport, recomputed here with script 160's own route, reproduces 160's W and overlaps at
  x = 5, 13 to 2 significant digits.
- G2 continuation = Laplace route: |g_cont(u) − gRadial(u)| < 1e−10 at u ∈ {2.5, 3, 4.84, 6}.
- G3 g(0) = 1: |g_cont(10⁻⁴) − 1| < 1e−3 (g(u) = 1 + O(u)).
- G4 zeros: |g_cont(u)| < 1e−10 at u ∈ {4, 6}; g_cont continuous across u = 2 (|g(2 − 10⁻⁶) − g(2 + 10⁻⁶)| < 1e−4).

## Reported alongside (no verdict attached)
W(untapered), capture, overlap with m0 (the pole leg), per-mode overlaps, at both levels.

## NODES
RH_Hammer_WeilCohnElkies_riemannHypothesis_of_magicP (context only; no statement edited).

## Method (fixed before the run)
mpmath; profile work at mp.dps = 60 (the a′ and b′ integrands subtract e^{2πt}), window blocks at mp.dps = 25 as in 160;
continuation integrals ∫₀^{14} by mp.quad on [0, 0.1, 1, 3, 8, 14] (tail ≤ t² e^{−2πt} e^{−πut}, below 1e−30 past 14);
q-series as in 160 (24 terms, theta half-width 16, arguments moved to ≥ 1 by the S-transform, thetas by Jacobi);
48-node Gauss–Legendre on [0, L/2] (untapered) and on 160's band (control). Script: `compute/sage/magic_transport/magic_transport.py`.
