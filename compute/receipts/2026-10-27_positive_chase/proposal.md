# exp_positive — proposal (written before any computation; 2026-10-27, written 11:28 EDT)

Brief: make the positive side as strong, uniform and Brandt-free as the data allow; find whether the orchestrator's headline
holds or breaks under stress. Headline (orchestrator, before this run): every obstruction found 2026-10-26/27 is one explicit
object, the edge theta of the η row; with it removed, positivity holds everywhere tested.

## 0. Objects (centre ½; spans and normalisation exactly as exp_link5 `l5core.py`)
Spans: cos (16 cosines × bump) and thesis (6), support |w| < a; eigenvalues generalised against A0 (L²-orthonormal).
Default supports: the level's own L = log N (N = ⌊p/108⌋), a = L/2, L/4, L/8, and the link5 fixed supports a = log46/{2,4,8}.
- Q_level = arch_p − comb_S − log N₀·A0 − comb_D^rem (= Σ over all zeros of Λ_S of ĝĝ), arch_p = arch108 + log(p/108)A0 + Γcorr.
  For 2a ≥ log N₀ (part D) comb_S uses the level's own log-derivative coefficients c_S(n) (row S), not Λ_η.
- Q_η = arch108 − 2comb_η^{1s}. Q_lim40 = Q_η + Z_strip,level − Z_η (height cut ≈ 40): link5's limit-compatible form (iv).
- P_I5(w) = Σ_{N₀ ≤ n, 108n < 2p} 2·r_K(108n − p)·n^{−w} (ℤ[ω] ideal counts only). comb_I5 = the dual remainder of P_I5 in the
  same formal-log form as comb_D^rem (log-derivative of P_I5/(D(N₀)N₀^{−w}), frequencies log(n/N₀) < 2a, weight e^{−3λ/2}A(λ)).
  R_ideal := −comb_I5. **Q_corr := Q_level + comb_I5** (the level's form with the ideal-count dual remainder removed).
  Residual: Res := Q_corr − Q_lim40 = Γcorr + log(p/108N₀)A0 + comb_η^{1s} − (comb_D^rem − comb_I5) − (Z_strip − Z_η)
  + [Q_level − (Q_η + Z_strip − Z_η + Γcorr + …)]: the n ≥ 2N₀ part of D (unknown beyond I5), the Γ-shift, the conductor
  log(p/108N₀), and every level zero not in the strip box.
- Computation of Q_corr (contour shift, no binning): Q_corr = arch_p − comb_S − log N₀A0 − I_X[G_D − G_I5]
  + Σ_{zeros of P_D, Re w > X} H − Σ_{zeros of P_I5, Re w > X} H, with the zeros paired (Newton from each P_D zero on P_I5) and
  each pair's H_D − H_I5 computed as a difference (expm1 form), X = 8 (above which far_left_zeros found the I5 zeros within 0.025).
  At small p (part B), where float precision allows: X beyond the absolute zero-free bound of each series, no zero list at all.
- **Q^(X)** := arch_p − comb_S − log N₀·A0 − I_X[G_D] = Σ over the zeros of Λ_S with Re s > 2 − X of ĝĝ, all heights. Prime side,
  no zero list, no height cut; the level's form with every zero left of Re s = 2 − X (the dual side's zeros, Re w > X) removed.
  Q^(X)_I5 := the same with G_I5 in place of G_D (Brandt-free in the strong sense when 2a < log N₀, where comb_S = comb_η).
- "Brandt-free" has two senses, kept apart: strong = ℤ[ω] ideal counts and L(η) only; weak = the CM(−108) Hom-lattice thetas
  (quaternion arithmetic, no Brandt matrix), which is how every cached row was built (l5_extend_rows, sl_build).

## Pre-run estimate (mine, from prior receipts only, no new numbers)
far_left_zeros: I5 zeros match the true far-left zeros within 0.025 for Re w ≥ 8. At the dominant zero (−12.20 + 145.6i,
Re w = 14.2, weight 8.3e13 on cos L/2 at 5003) the n ≥ 2N₀ tail is ~2^{−14}·O(1) relative; with |P'| ~ 1/N₀ that displaces the
I5 zero by δ ~ 1e−3, and a pair's H_D − H_I5 ~ 2a·weight·δ ~ 1e11. **So I expect (A) to FAIL at a = L/2 at 5003** (residual
≫ Q_η's λ_min 3e−4, with negative squares), to be marginal at L/4 (weights 1e5), and to hold only where the weights of
moderately deep zeros are O(1) (a = L/8). The orchestrator's prediction is the opposite; both are registered.

## (A) The decomposition, Brandt-free
- Prediction (brief): Q_corr = Q_lim40 to small relative error on every span at 5003, 20021, 50021, and Q_corr is PD.
- Mine: fails at L/2 (5003), see above; holds at L/8.
- Refuted (brief's prediction) if Res carries a negative square of Q_corr, or ‖Res‖ is comparable to ‖Q_lim40‖.
- Headline wrong in its Brandt-free form if Q_corr is indefinite on any span where Q_lim40 is PD.
- Reported: ‖Res‖, inertia and λ_min of Q_level / Q_corr / Q_lim40 / Q_η, the pair-displacement part of Res and the I_X part.
  Levels: 5003 all six spans; 20021, 50021 on the fixed supports log46/8, log46/4 where the far_left_zeros boxes cover the
  weight-carrying zeros (L/2 there only if the located zeros' pair terms are resolved).

## (B) Uniformity across classes
- Levels: 167, 1013, 1019, 1049, 1061, 1091, 1097, 1103, 1109, 1151, 1163, 1181, 1187, 1193, 1283, 1361, 1889 (rows built here
  from the CM Hom-lattice thetas, the cached construction; W's fixed cell chosen by the theta functional equation
  θ_S(1/u) = u²θ_D(u); exactness gate: S(n) = 6a_η(n) for n < N₀ and I5 for 108n < 2p), plus 5003, 20021, 50021 (cached).
- Spans: own L, a = L/2 and L/4. Per level and span: inertia/λ_min of Q_level, Q_corr, Q^(3), Q_η.
- Prediction (brief): Q_corr PD at every level and class; λ_min(Q_corr) → λ_min(Q_η) as p grows.
- Mine: at small p (N₀ = 2…18) the I5 range is a handful of terms and the far-left zeros are shallow (Re w ~ few), so Q_corr
  and Q_level are both close to Q^(X); expected PD at most levels; no strong p-trend claim.
- Refuted by any negative square of Q_corr beyond its error bar (two contour abscissae / two grids).
- Headline wrong if one class has a negative square of Q_corr (or of Q^(3)) that Q_η does not have.

## (C) Beyond height 40
- Q^(X) for X = 2.5, 3, 4, 5, 8 at 5003, 20021, 50021 (fixed and own spans): prime side, all heights, no zero list.
- Prediction (brief): same inertia as Q_lim40 (PD). Mine: at X = 5 the cos L/2 span at 5003 keeps the −56.4 direction
  (dual_remainder: structure left of Re w = 5, captured by I_5), so κ(Q^(5)) = 1 there; X ≤ 3 should be PD if the
  band zeros carry it. Refuted if Q^(X) has a negative square at some X ≤ 3 on a span where Q_lim40 is PD.
- Headline wrong if no X > 2 makes Q^(X) PD on all spans (then the negativity is not confined to the far-left object).

## (D) Larger spans
- a = (L/2)·{1, 1.5, 2, 3} (5003; and 20021, 50021 if rows reach e^{2a}): Q^(X) (X = 2.5, 3) and Q_corr.
- Prediction (brief): corrected form stays PD; the failing support, if any, grows with p.
- Mine: Q^(X) fails at large a because the level's own strip zeros are off the line (|β − ½| ≤ 0.216 at 5003) and the zeros
  in 2 − X < Re s < 0 weigh e^{2a(X−1.5)}; the failing support grows with p only if those displacements shrink with p.
- Recorded: first failing a per level and X; whether it grows with p.

## (E) Controls
- (E1) Q_DH (dh_control zeros, zero side) on the same spans. Known (kappa_resonance): κ(Q_DH) = 0 on standard 16-cosine spans,
  DH's off-line zeros (85.70, 114.16) are out of reach. Prediction: κ(Q_DH) = 0 here too, i.e. this control CANNOT separate.
- (E2) Sensitivity: Q_η − Z_η + Z_η(displaced), each L(η) zero below height 40 moved to ½ + y (uniformly; and singly, lowest
  zeros), y ∈ {0.02, 0.05, 0.1, 0.2, 0.3, 0.5, 1}. Threshold y*(span) = smallest y with κ ≥ 1. Prediction: y* ≤ 0.2 on the
  L/2 spans (so the level's 0.216 displacements are within reach and Q_lim40's PD is informative), y* > 0.5 at L/8.
- Headline uninformative (not wrong) on a span where y* exceeds the level's displacements: PD there is "spans too short".

## (F) The 50021 weight 4.5e113
- Recompute max_V|ĝ(γ)|²/‖g‖² at w = 61.19632 + 4781.568i (s = −59.196), span and window as fl_weights_mp.py, in mpmath at
  dps 60 and 120, two quadrature resolutions. Prediction: 10^113.65 stands to 1e−3 in log10 (the receipt used mpmath, not
  float). Refuted if the two precisions or resolutions disagree by > 0.01 in log10 or differ from 113.65.

## Method rules
Scripts, logs and json only in this folder. nice 10; check load; scale down rather than overrun (~3 h). Floats checked in mpmath
at one point per level. Anything found after a result is labelled post-hoc.
