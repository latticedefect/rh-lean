# Gain-1 photon probe in Lean (agent, 2026-10-24)

Files (new, uncommitted): `lean/OAI/Bridge/PhotonProbe.lean`, `lean/OAI/Bridge/PhotonProbeLow.lean`.
Both build (`lake build OAI.Bridge.PhotonProbe OAI.Bridge.PhotonProbeLow`, through lockrun). No existing file edited.
No new RH / zeta != 0 theorem added, so `wiring_report.sh` was not run (running it would rewrite the tracked
`wiring_report.txt`).

## Result
At gain 1 the photon rows carry `L(chi_S, z)` (pole at z = 1). Crossing both photon poles leaves OpenAI's signal at
offset `c1 = -l_x/2` plus a remainder. At `l_x = 1/4`, `l_y = 3/4`, z line `101/100`, `aw = az = 1/10`, the saving is
`sigma1 = 267/400`, and with `a = 22/25 > 41999/48000 >= beta` (OpenAI's `TailOpenAI.beta_le`) the remainder is
`O(Z^{7/80})`. That is far below the threshold `1/2 + c1 = 3/8`.
**So the low clause is equivalent to the signal bound.** For eta0 it is exactly PhotonSignal's open input, at every
offset. Proved in both directions, modulo two named analytic sorries. The untwisted rows lie on one fixed photon, so
Cauchy–Schwarz after the photon split is an equality. The finite-form low bound is the photon coefficient itself.

## Compiled (standard axioms)
- `PhotonProbe.gainMultiplier_sextic`: `gainMultiplier (1/6) = sourceMultiplier`.
- `principalRowIntegral_eq_gain`: OpenAI's principal row is `gainRowIntegral 6 (1/6)`.
- `photonPrincipal_eq_gain`: `ContractHigh.photonPrincipal = gainRowIntegral 6 (1/6)`.
- `photonPrincipalOne_eq`: the gain-1 photon row equals `gainRowIntegral 1 1`.
- `sourcePhotonPrincipal_eq_gain` (ContractSpine slot sum at gain 6); `sourcePhotonPrincipalOne` (gain-1 slot sum, defined).
- `photonRowIntegral_eq_photon`: the gain-1 row written through `photonTargetEta0.L(z)·E_S(z)`.
- `rowTerm_eq`, `rowSeries_eq`, `rowSeries_sextic`: the rows' Dirichlet series. The untwisted coefficient is 1 on
  every L coprime to ∏S. OpenAI's rows are the same series at 6z.
- `photon_ordered_double_shift`: OpenAI's `source_ordered_double_shift` with both poles at 1.
- `photon_double_residue`, `photon_residue_signal`: the x integral of the double residue is `N·signal(eta, H·B, -l_x/2)`.
- `signal_eq_line`: OpenAI's `contour_shift` for Z ≥ 1.
- `gainOffset_sextic` (equals `offsetAt`), `photonOffset_eq` (c1 = -l_x/2).
- `photonProbe_decomposition`: J = N·signal + remainder, given `PhotonContour`.
- `photonCorrection_clause`, `photon_residue_signal_openai`: OpenAI's correction at (w,z) = (1,1) satisfies OpenAI's
  Euler clause above 41999/48000.
- `coordR_photon`: R = A·Q^{-2-6x} at z = 1.
- `PhotonProbeLow.untwisted_cusp_zero`, `untwisted_split_exact`, `untwisted_rowPhoton_full` (rho = 1, kappa = 0),
  `untwisted_norm_eq`, `untwisted_split_attained`, `untwisted_lowClause_iff`, `untwisted_defect_zero`.
- `lowClause_iff_signal_of_high`, `signal_offset`, `photonSignalInput_iff` (offset independence).

## Compiled, with the two named sorries as their only sorry leaves (traced)
- `photon_high_clause`, `principal_one_at`, `principal_one`.
- `photon_low_iff_signal`: for every eta and every e ≥ 7/80, J1 = O(Z^e) iff signal(eta,1,-1/8) = O(Z^e).
- `photon_low_iff_photonSignal`: (∀ω>0, J1(eta0) = O(Z^{1/2-1/8+ω})) iff `PhotonSignalInput (-1/8)`.
- `primitiveContractAt_of_photonOne`: low clause → `ForceHalf.PrimitiveContractAt θ (-1/8) ω (267/800)`.
- `photonOne_low_iff_signal_all`: at 1/2, the low clause is exactly HalfFill's `probePair_of_signal_small` input.

## Named sorries (both true, standard analysis, not yet formalized)
1. `PhotonProbe.photonContour_holds`: the double shift's side conditions for H = B = 1. They come from:
   - Mellin decay of W1 and of paperRadialFourier W0;
   - polynomial strip growth of L(chi_S);
   - 1/L bounded on Re x = 3;
   - Gaussian decay.
2. `PhotonProbe.photon_remainder_isBigO`: remainder = O(Z^{a + c1 - sigma1}) for beta < a ≤ 3. Move x to a (needs
   beta < a and S5), then bound |X^{1/2-z} Z^{x+z-1} Y^{w-1}|.

## PhotonSplitAt at gain 1
- Euler: H = 1, `euler_one`.
- Free rows: none, `free_one`.
- Principal vs signal: `principal_one`, from the two sorries.
- Low: open. It is equivalent to the signal bound, which for eta0 is PhotonSignal's input.
