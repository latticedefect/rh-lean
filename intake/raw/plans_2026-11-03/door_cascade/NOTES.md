# door_cascade NOTES (2026-11-03): cascade / Hodge realisation door, curves source, Q^(X) reflection positivity

## Outcome in one paragraph
No `CascadeBridge`, no `HodgeRealisation`, no hypothesis-free `RiemannHypothesis`. `DoorCascade.lean` compiles with lean-lsp, no sorry or
axiom, and `lean_verify` prints `propext, Classical.choice, Quot.sound` for the theorems checked (curveTowerLimit_of_rh, rh_of_curveTowerLimit,
QX_self_nonneg_of_line, QX_prime_side, edge_odd_two_shell_ne_zero, quadNonneg_of_tendsto, weil_eq_reflection_form,
qHyp_isotropic_of_W_invariant). They are reductions and no-gos, not a closure.

## What was proved (names in `RH.DoorCascade`)
* A. `os_split`, `os_fixed`; `weil_eq_reflection_form`: for a natural Hodge realisation, `weilForm x g = -B(F(Ug), Ug)` because Fricke fixes `U g`
  (`F_U_fix`). Reflection positivity with theta = W is the identity on windows.
* B. `qHyp_Wswap`, `Wswap_Sgrade_anticomm`, `qHyp_isotropic_of_W_invariant`: on the rank-4 (2,2) Hom-lattice form `|a|^2 - |b|^2` the plane swap W
  (u -> 1/u) flips the sign; a W-invariant set on which the form is >= 0 is isotropic. The reflection that makes a Krein form positive on a half is
  the grading S, and W anticommutes with S.
* C. `QX` (= sealed `Qlevel` at a = 2 - X), `QX_prime_side` (prime side: level von Mangoldt series on the right, the dual row's `-(log Lam_D)'` on the left),
  `QX_eq_zero_sum`, `QX_self_nonneg_of_line` (zeros on Re s = 1 give Q^(X) >= 0).
* D. `quadNonneg_of_tendsto` (PSD is closed), `weyl_stability`.
* E. `iota_edge`, `iota_edge_sub`, `edge_odd_two_shell(_ne_zero)`: with the receipted `c41 = -c14/2` the edge is not invariant under u -> 1/u.
* F. `hodge_prim_nonpos`, `IsHodgeNeg`, `CurveTowerLimit`, `rh_of_curveTowerLimit`, `curveTowerLimit_of_rh`: the curve-tower statement (W(g) is a limit of
  Hodge negatives from curve levels) is equivalent to RH; the limit step is free.

## The best reduction reached
For the cascade/Hodge door and for the curves source alike, everything except one sign statement is free:
1. naturality (Fricke, Hecke, transition maps) is free or already proved (F = id; M7 gives Hecke self-adjointness); a converse RH -> NaturalHodgeRealisation
   looks provable on paper with N = all photon-free windows (x-independence of weilBilin on windows of level <= x) and was NOT built;
2. the limit/exhaustion step is free (`quadNonneg_of_tendsto`, `curveTowerLimit_of_rh`);
3. the Hodge index of a curve level gives a PSD primitive Gram for every class (`hodge_prim_nonpos`), so what is missing is a map from windows to classes whose
   primitive square is W(g): a construction, equivalent to RH once made (`CurveTowerLimit <-> RH`).
For Q^(X): reflection positivity on all spans of Q^(X) is equivalent to "every zero of the level function with Re s >= 2 - X lies on Re s = 1" (one direction proved,
`QX_self_nonneg_of_line`; the other is the visible-zeros argument), which the receipts show is false at fixed p on large spans (strip zeros, first failure a = 2.49 at 5003). So the
structure can only be a half-space (support-limited) one, with the limit step (`quadNonneg_of_tendsto`) doing the rest. The symmetry W cannot be the reflection (A, B, E).

## Why each lead fails (short)
* Fricke-dual / conductor lead: supplies the weight-1 arch term but the level's own zeros are off the line far left and in the shallow band (positive_chase (7)).
* Odd weight step-down (chi_-3, chi_-4): the Pochhammer steps subtract a positive-definite piece (weight 3 = weight 1 + 1/2 /(1/4+tau^2); weight 2 = weight 1 + a Polya-PD
  function), so a positive weight-2 or -3 form does not give a positive weight-1 form, and the arithmetic of a weight-3 CM form is L(psi^2), not zeta_K.
* Reflection positivity with W: vacuous on windows, anti-isometric on the (2,2) edge form, and the edge table is W-asymmetric.
* Curves: Hodge data of X(n) mod p gives local (per-prime) Deligne positivity, weight 2, no archimedean term; (2,3,n) off Takeuchi's list has no primes; towers give Plancherel.

## The single most promising next attempt
Build the converse `RiemannHypothesis -> NaturalHodgeRealisation` and `-> CascadeBridge` in Lean (entry 2 of ATTEMPTS.md; roughly 300-500 lines; inputs are all in the
repo: `weilBilin_heckeW_symm` from FillM3M7, `isWindow_heckeW_vendored`, `poleMoment_heckeW_eq_zero`, the independence of the prime comb of x on windows). It does not close RH, but it settles
the question the NaturalHodge notes leave open (whether the natural strengthening is equivalent to RH), which would say precisely that no extra structure (Fricke, Hecke, level 167, transitions)
is a constraint and that the entire door is the sign of `weilForm`. For actually closing: the only untested non-restatement route in the record that this work leaves standing is a
Pontryagin (Pi_1) OS structure on the pencil Krein-Langer space with the weight-1 term supplied by the D = 2 / Z[i] theta, in which the photon is the one negative direction and the positive half is
the CM-plane Gram; the Lean obstacle is the same as above: the archimedean term has no Gram on the weight-2 side, only (by Polya) a pointwise domination by it.
