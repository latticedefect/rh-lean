"""
244_taper_decay_feasibility.sage (2026-08-31)

Companion to RiemannHypothesis/NarrowWindowWitness.lean. Tests, numerically,
whether the pointwise-decay strategy named by HeisenbergGate.lean's docstring
("a genuine POINTWISE decay bound on ghat^2, not a bulk moment lower bound")
can close NarrowWindowGate.stability_all_x_of_narrow_pos's hypothesis at x=2
for the ONE genuinely C^infty, closed-form window construction in the tree:
RiemannHypothesis/TaperWindow.lean's `taper`, built from Real.smoothTransition
(fixed transition width taperdelta = 3/20).

Route tested: split archIntegral(g) = int_0^inf ghat(tau)^2*archKernel(tau) dtau
at a point taus >= 1 into
  near band (0,taus]: flat sup bound M on ghat^2 (cosTransform_sq_le: M =
    L * int g^2 <= L^2), flat floor archKernel(0) (monotonicity) ->
    contribution >= -M*(-archKernel(0))*taus = -M*C*taus
  far band (taus,inf): pointwise decay ghat(tau)^2 <= C_dec/tau^4 (two
    integrations by parts, cosTransform_le_secondDeriv_L1, with C_dec =
    (int |taper''|)^2, bounded via taper's own explicit derivative bound,
    taper_iteratedDeriv_bounded, times the support width L) combined with
    archKernel's proven quadratic growth (archKernel_growth: |archKernel(tau)|
    <= C0 + C1*tau^2, C0 = |archKernel(1)|, C1 = 4*pi^2/3) ->
    |contribution| <= C_dec*(C0/(3*taus^3) + C1/taus)

Total loss(taus) := M*C*taus + C_dec*(C0/(3*taus^3) + C1/taus) is minimized
over taus >= 1 and compared against the budget 2*pi*P_lb^2, where
P_lb = 4*sinh(c/2) is NarrowWindowWitness.poleMoment_witness_ge's own proved
closed-form floor on the pole term (c = log(2)/2 - taperdelta).

sup|T'|, sup|T''| for T = Real.smoothTransition on (0,1) are estimated by
dense sampling + numerical differentiation (not a certified bound); the loss
computation pads each by a fixed safety margin before use, reported alongside
the raw sampled values.
"""
import json, os
import mpmath as mp
import numpy as np
mp.mp.dps = 30
os.makedirs("_out", exist_ok=True)

L = mp.log(2)
taperdelta = mp.mpf(3) / 20
c = L / 2 - taperdelta

P_lb = 4 * mp.sinh(c / 2)
target = 2 * mp.pi * P_lb ** 2


def expNegInvGlue(x):
    x = mp.mpf(x)
    return mp.mpf(0) if x <= 0 else mp.e ** (-1 / x)


def smoothTransition(x):
    x = mp.mpf(x)
    if x <= 0:
        return mp.mpf(0)
    if x >= 1:
        return mp.mpf(1)
    return expNegInvGlue(x) / (expNegInvGlue(x) + expNegInvGlue(1 - x))


def sample_sup_derivs(n_samples=400):
    ts = np.linspace(0.001, 0.999, n_samples)
    max_d1 = mp.mpf(0)
    max_d2 = mp.mpf(0)
    for t in ts:
        t = mp.mpf(float(t))
        d1 = mp.diff(smoothTransition, t, 1)
        d2 = mp.diff(smoothTransition, t, 2)
        max_d1 = max(max_d1, abs(d1))
        max_d2 = max(max_d2, abs(d2))
    return float(max_d1), float(max_d2)


def archKernel_scalar(tau):
    z = mp.mpc(0.25, float(tau) / 2.0)
    return float(mp.re(mp.digamma(z)) - mp.log(mp.pi))


def loss(taus, M, C, C_dec, C0, C1):
    taus = mp.mpf(taus)
    return M * C * taus + C_dec * (C0 / (3 * taus ** 3) + C1 / taus)


def minimize_loss(M, C, C_dec, C0, C1):
    # analytic minimizer of the dominant two-term approximation
    # M*C*taus + C_dec*C1/taus (the C0/taus^3 term is subleading at the
    # resulting scale), taus* = sqrt(C_dec*C1/(M*C)); refine on a fine grid
    # bracketing this estimate against the FULL loss (all three terms).
    taus_guess = float(mp.sqrt(C_dec * C1 / (M * C)))
    lo = max(1.0, taus_guess * 0.5)
    hi = taus_guess * 2.0
    best = None
    for t in np.linspace(lo, hi, 200000):
        v = loss(t, M, C, C_dec, C0, C1)
        if best is None or v < best[1]:
            best = (float(t), float(v))
    return best


if __name__ == "__main__":
    out = {}
    out["L"] = float(L)
    out["taperdelta"] = float(taperdelta)
    out["c"] = float(c)
    out["P_lb_poleMoment_floor"] = float(P_lb)
    out["target_2pi_P_lb_sq"] = float(target)

    sup_T1_raw, sup_T2_raw = sample_sup_derivs()
    safety = 1.05
    sup_T1 = sup_T1_raw * safety
    sup_T2 = sup_T2_raw * safety
    out["sup_T1_sampled"] = sup_T1_raw
    out["sup_T2_sampled"] = sup_T2_raw
    out["sup_T1_padded"] = sup_T1
    out["sup_T2_padded"] = sup_T2

    A1 = mp.mpf(sup_T1) / taperdelta
    A2 = mp.mpf(sup_T2) / taperdelta ** 2
    taper2_sup = 2 * A2 + 2 * A1 ** 2
    L1_taper2 = taper2_sup * L
    C_dec = L1_taper2 ** 2
    out["A1"] = float(A1)
    out["A2"] = float(A2)
    out["sup_taper_second_deriv"] = float(taper2_sup)
    out["L1_bound_taper_second_deriv"] = float(L1_taper2)
    out["C_dec"] = float(C_dec)

    M = L ** 2
    out["M_sup_ghat_sq"] = float(M)

    arch0 = archKernel_scalar(0.0)
    arch1 = archKernel_scalar(1.0)
    C = -arch0
    C0 = abs(arch1)
    C1 = float(4 * mp.pi ** 2 / 3)
    out["archKernel_0"] = arch0
    out["archKernel_1"] = arch1
    out["C_near_floor"] = C
    out["C0_growth"] = C0
    out["C1_growth"] = C1

    taus_star, loss_star = minimize_loss(M, C, C_dec, C0, C1)
    out["taus_star"] = taus_star
    out["loss_star"] = loss_star
    out["closes"] = bool(loss_star <= float(target))
    out["shortfall_ratio_loss_over_target"] = loss_star / float(target)

    with open("_out/244_taper_decay_feasibility.json", "w") as f:
        json.dump(out, f, indent=1)

    print(json.dumps(out, indent=1))
