"""
245_concentration_witness.sage (2026-08-31)

Companion to RiemannHypothesis/NarrowWindowClosed.lean. Sanity-checks, BEFORE
formalizing, the mechanism proposed to close NarrowWindowGate.stability_all_x_
of_narrow_pos's hypothesis at x=2 WITHOUT any pole-floor computation: shrink
the window's support to a tiny half-width eps (rIn=eps/2, rOut=eps bump), so
that its crude sup bound M := 4*eps^2 (from |ghat(tau)| <= int g <= 2*eps,
g>=0, |cos|<=1) and its crude mass floor S >= eps (from g=1 on the flat core
[-eps/2,eps/2]) push the bathtub split point tau_s := pi*S/M up past the point
tau_K where K(tau) := int_0^tau archKernel is permanently nonnegative
(TheSwingBathtub.antideriv_eventually_nonneg / archKernel_tendsto_atTop). Then
TheSwingBathtub.shifted_kernel_lower_bound gives archIntegral(g) >= M*K(tau_s)
>= 0 DIRECTLY -- no pole term needed at all (2*poleMoment^2 >= 0 is free).

This script (a) finds a concrete tau_K via direct search on K(tau), (b)
computes the eps this forces, (c) builds one concrete smooth-ish window of
that half-width (flat core + raised-cosine transition, NOT the literal Lean
ContDiffBump shape but geometrically identical: rIn=eps/2, rOut=eps, <=1,
>=0), and (d) computes the TRUE numbers -- S, the crude M, tau_s, K(tau_s),
and the actual archIntegral(g) -- to confirm archIntegral(g) is really >= 0
(and in fact >= M*K(tau_s)) at that eps, before any Lean is written.
"""
import json, os
import numpy as np
import mpmath as mp
mp.mp.dps = 30
os.makedirs("_out", exist_ok=True)


def archKernel_scalar(tau):
    z = mp.mpc(0.25, float(tau) / 2.0)
    return float(mp.re(mp.digamma(z)) - mp.log(mp.pi))


def K_antideriv(tau):
    if tau == 0:
        return 0.0
    return float(mp.quad(lambda t: mp.re(mp.digamma(mp.mpc(0.25, t / 2))) - mp.log(mp.pi), [0, tau]))


def find_tau_K(tau_grid):
    """Smallest grid point past which K(tau) stays >= 0 on the rest of the grid."""
    Kvals = [K_antideriv(t) for t in tau_grid]
    tau_K = None
    for i, t in enumerate(tau_grid):
        if all(v >= 0 for v in Kvals[i:]):
            tau_K = t
            break
    return tau_K, Kvals


def window_raised_cosine_flat(w, eps):
    """rIn = eps/2, rOut = eps: flat core value 1 on |w|<=eps/2, raised-cosine
    taper to 0 on eps/2 < |w| < eps, 0 beyond. C^1 (not C^infty) -- a numeric
    stand-in for the Lean ContDiffBump of the same (rIn, rOut); sup/mass
    behaviour is shape-insensitive to the crude bounds being tested."""
    aw = np.abs(w)
    out = np.zeros_like(w)
    core = aw <= eps / 2
    out[core] = 1.0
    trans = (aw > eps / 2) & (aw < eps)
    t = (aw[trans] - eps / 2) / (eps / 2)  # in (0,1)
    out[trans] = np.cos(np.pi * t / 2.0) ** 2
    return out


def compute_window_numbers(eps, nW=20000, tau_max=400.0, nT=40000):
    w = np.linspace(-eps, eps, nW)
    g = window_raised_cosine_flat(w, eps)
    dw = w[1] - w[0]
    S = float(np.trapezoid(g ** 2, w))
    mass1 = float(np.trapezoid(g, w))
    tau = np.linspace(1e-6, tau_max, nT)
    archK = np.array([archKernel_scalar(t) for t in tau])
    ghat = np.empty_like(tau)
    chunk = 500
    for i0 in range(0, len(tau), chunk):
        t = tau[i0:i0 + chunk]
        M = np.cos(np.outer(t, w))
        ghat[i0:i0 + chunk] = M.dot(g) * dw
    sup_ghat_sq_true = float(np.max(ghat ** 2))
    archIntegral = float(np.trapezoid(ghat ** 2 * archK, tau))
    return dict(eps=eps, S=S, mass1=mass1, sup_ghat_sq_true=sup_ghat_sq_true,
                archIntegral_true=archIntegral)


if __name__ == "__main__":
    out = {}

    # (a) tau_K: search a coarse-then-fine grid
    coarse = np.linspace(1.0, 60.0, 600)
    tau_K, Kvals = find_tau_K(coarse)
    out["tau_K_coarse_grid_search"] = tau_K
    out["K_at_grid"] = {"tau_min": float(coarse[0]), "tau_max": float(coarse[-1]),
                         "K_first_5": [float(v) for v in Kvals[:5]],
                         "K_last_5": [float(v) for v in Kvals[-5:]]}

    # (b) eps this forces: eps <= pi/(4*tau_K), take a safety factor of 2
    eps_bound = float(mp.pi) / (4.0 * tau_K)
    eps_used = eps_bound / 2.0
    out["tau_K"] = tau_K
    out["eps_bound_pi_over_4tauK"] = eps_bound
    out["eps_used"] = eps_used
    out["L_over_2_log2_half"] = float(np.log(2)) / 2.0
    out["eps_used_le_L_over_2"] = bool(eps_used <= float(np.log(2)) / 2.0)

    # (c)+(d) the concrete window's numbers
    nums = compute_window_numbers(eps_used)
    out["window_numbers"] = nums

    M_crude = 4.0 * eps_used ** 2
    S = nums["S"]
    P = float(mp.pi) * S
    tau_s = P / M_crude
    K_tau_s = K_antideriv(tau_s)
    out["M_crude_4eps2"] = M_crude
    out["S_ge_eps_check"] = bool(S >= eps_used)
    out["mass1_le_2eps_check"] = bool(nums["mass1"] <= 2 * eps_used)
    out["sup_ghat_sq_true_le_M_crude_check"] = bool(nums["sup_ghat_sq_true"] <= M_crude)
    out["tau_s"] = tau_s
    out["tau_s_ge_tau_K_check"] = bool(tau_s >= tau_K)
    out["K_tau_s"] = K_tau_s
    out["K_tau_s_nonneg_check"] = bool(K_tau_s >= 0)
    out["predicted_lower_bound_M_times_K_tau_s"] = M_crude * K_tau_s
    out["archIntegral_true"] = nums["archIntegral_true"]
    out["archIntegral_true_ge_predicted_check"] = bool(
        nums["archIntegral_true"] >= M_crude * K_tau_s - 1e-9)
    out["archIntegral_true_nonneg_check"] = bool(nums["archIntegral_true"] >= 0)

    with open("_out/245_concentration_witness.json", "w") as f:
        json.dump(out, f, indent=1)

    print(json.dumps(out, indent=1))
