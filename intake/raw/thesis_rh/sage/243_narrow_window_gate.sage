"""
243_narrow_window_gate.sage (2026-08-31)

Companion to RiemannHypothesis/NarrowWindowGate.lean (mandate: CROSS THE GATE
AT x=2). TheSwingBathtub's own exhaustion theorem shows the (sup M, mass P,
kernel-monotonicity)-only envelope for archIntegral(g) := int_0^inf ghat(tau)^2
* archKernel(tau) dtau cannot reach x=2 (M*K(pi/log2) ~ -4.71 < 0, receipt
241_bathtub_envelope.*). That bound discards the pole term entirely. This
script computes the ACTUAL joint quantity

    Psi(g) := 2*poleMoment(g)^2 + (1/pi)*archIntegral(g) - 2*comb(x,g)

for REAL window shapes g (not the crude worst-case profile), two ways:

(A) An ad hoc scan over a raised-cosine family g(w) = cos(pi w/L)^p on
    [-L/2,L/2] (L = log(x)), reporting the actual weilForm value.
(B) A generalized-eigenvalue (Rayleigh-Ritz) computation of the TRUE minimum
    of Psi(g)/int g^2 over an N-dimensional space spanned by
    taper(w)*LegendreOrthonormal_{2j}(w/a) (taper = cos(pi w/(2a))^4, a=L/2),
    for N up to the point where the basis's own conditioning (cond(G),
    reported alongside every value) makes the result numerically untrustworthy
    -- values at N where cond(G) exceeds ~1e12 are flagged unreliable and
    should not be read as certified.

Also computes, independently and in closed form: the Cauchy-Schwarz upper
bound on poleMoment(g)^2/int g^2 (= a + sinh(a), a=(log 2)/2) versus the
margin the exact worst-case archimedean floor M*K(pi/L) demands at x=2 for
the combined "generic envelope + best-possible pole term" strategy to close
Psi(g) >= 0 -- testing whether that specific combined (non-shape-aware)
strategy can succeed.
"""
import json, os
import numpy as np
import mpmath as mp
from numpy.polynomial import legendre as L_
mp.mp.dps = 30
os.makedirs("_out", exist_ok=True)


def archKernel_scalar(tau):
    z = mp.mpc(0.25, float(tau) / 2.0)
    return float(mp.re(mp.digamma(z)) - mp.log(mp.pi))


_cache = {}
def archKernel_np(tau_grid):
    key = tau_grid.tobytes()
    if key in _cache:
        return _cache[key]
    out = np.array([archKernel_scalar(t) for t in tau_grid])
    _cache[key] = out
    return out


def K_antideriv(tau):
    if tau == 0:
        return mp.mpf(0)
    return mp.quad(lambda t: mp.re(mp.digamma(mp.mpc(0.25, t / 2))) - mp.log(mp.pi), [0, tau])


def lambda_von_mangoldt(n):
    if n < 2:
        return 0.0
    m = n
    p = 2
    while p * p <= m:
        if m % p == 0:
            k = m
            while k % p == 0:
                k //= p
            return float(np.log(p)) if k == 1 else 0.0
        p += 1
    return float(np.log(m))


# ---------- (A) raised-cosine family scan ----------

def window_raised_cosine(w, L, p):
    return np.cos(np.pi * w / L) ** p


def compute_weilform_family(w, tau, g, L, archK, comb_coeffs):
    dw = w[1] - w[0]
    S = np.trapezoid(g ** 2, w)
    poleMoment = np.trapezoid(g * np.cosh(w / 2.0), w)
    ghat = np.empty_like(tau)
    chunk = 400
    for i0 in range(0, len(tau), chunk):
        t = tau[i0:i0 + chunk]
        M = np.cos(np.outer(t, w))
        ghat[i0:i0 + chunk] = M.dot(g) * dw
    archIntegral = np.trapezoid(ghat ** 2 * archK, tau)
    comb = 0.0
    for (n, coeff) in comb_coeffs:
        logn = float(np.log(n))
        w_shift = w + logn
        g_shift = np.interp(w_shift, w, g, left=0.0, right=0.0)
        Ag = np.trapezoid(g * g_shift, w)
        comb += coeff * Ag
    weil = 2 * poleMoment ** 2 + (1.0 / np.pi) * archIntegral - 2 * comb
    return dict(S=float(S), poleMoment=float(poleMoment), archIntegral=float(archIntegral),
                comb=float(comb), weil=float(weil))


def family_scan(x, p_list, nW=3000, tau_max=250.0, nT=6000):
    L = float(np.log(x))
    w = np.linspace(-L / 2, L / 2, nW)
    tau = np.linspace(1e-6, tau_max, nT)
    archK = archKernel_np(tau)
    primes_le = [n for n in range(2, int(np.floor(x)) + 1)]
    comb_coeffs = [(n, lambda_von_mangoldt(n) / np.sqrt(n)) for n in primes_le]
    rows = []
    for p in p_list:
        g = window_raised_cosine(w, L, p)
        r = compute_weilform_family(w, tau, g, L, archK, comb_coeffs)
        r["p"] = p
        rows.append(r)
    return L, rows


# ---------- (B) generalized eigenvalue (Rayleigh-Ritz), certified basis ----------

def legendre_orthonormal_even(n, x):
    c = np.zeros(2 * n + 1)
    c[2 * n] = 1.0
    return np.sqrt((4 * n + 1) / 2.0) * L_.legval(x, c)


def make_basis(N, a, taper_power=4):
    funcs = []
    for j in range(N):
        def f(w, j=j):
            w = np.asarray(w, dtype=float)
            out = np.zeros_like(w)
            mask = np.abs(w) < a
            wm = w[mask]
            out[mask] = (np.cos(np.pi * wm / (2 * a)) ** taper_power) * \
                legendre_orthonormal_even(j, wm / a) / np.sqrt(a)
            return out
        funcs.append(f)
    return funcs


def build_matrices(N, a, tau_max=150.0, nW=3000, nT=2000, comb_ns=()):
    w = np.linspace(-a, a, nW)
    dw = w[1] - w[0]
    tau = np.linspace(1e-6, tau_max, nT)
    dtau = tau[1] - tau[0]
    archK = archKernel_np(tau)
    funcs = make_basis(N, a)
    Phi = np.stack([f(w) for f in funcs], axis=1)
    G = Phi.T @ Phi * dw
    Pvec = (Phi.T @ np.cosh(w / 2.0)) * dw
    Ghat = np.empty((nT, N))
    chunk = 300
    for i0 in range(0, nT, chunk):
        t = tau[i0:i0 + chunk]
        Cmat = np.cos(np.outer(t, w))
        Ghat[i0:i0 + chunk, :] = (Cmat @ Phi) * dw
    wts = np.full(nT, dtau)
    wts[0] *= 0.5
    wts[-1] *= 0.5
    A = Ghat.T @ (Ghat * (archK * wts)[:, None])
    Cmats = {}
    for n in comb_ns:
        logn = float(np.log(n))
        Phi_shift = np.stack([f(w + logn) for f in funcs], axis=1)
        Cn = Phi.T @ Phi_shift * dw
        Cmats[n] = 0.5 * (Cn + Cn.T)
    return G, Pvec, A, Cmats


def min_ratio(Q, G):
    Lc = np.linalg.cholesky(G)
    Linv = np.linalg.inv(Lc)
    Qs = Linv @ Q @ Linv.T
    Qs = 0.5 * (Qs + Qs.T)
    evals = np.linalg.eigvalsh(Qs)
    return float(evals[0]), float(np.linalg.cond(G))


def ritz_scan(x, N_list):
    L = float(np.log(x))
    a = L / 2.0
    primes_le = [n for n in range(2, int(np.floor(x)) + 1)]
    rows = []
    for N in N_list:
        G, Pvec, A, Cmats = build_matrices(N, a, comb_ns=primes_le)
        Q = 2.0 * np.outer(Pvec, Pvec) + (1.0 / np.pi) * A
        combQ = np.zeros((N, N))
        for n in primes_le:
            lam = lambda_von_mangoldt(n)
            if lam == 0.0:
                continue
            combQ += (lam / np.sqrt(n)) * Cmats[n]
        Q = Q - 2.0 * combQ
        lam_min, cond = min_ratio(Q, G)
        rows.append(dict(N=N, cond_G=cond, lambda_min=lam_min,
                          reliable=bool(cond < 1e12)))
    return L, rows


# ---------- (C) generic-envelope + best-possible-pole: closed-form margin test ----------

def envelope_plus_pole_margin(x):
    L = float(np.log(x))
    a = L / 2.0
    # Cauchy-Schwarz upper bound: poleMoment(g)^2 / int g^2 <= a + sinh(a)
    cs_bound = a + float(np.sinh(a))
    tau_s = float(np.pi / L)
    MK = L * float(K_antideriv(tau_s))  # = M*K(tau_s) with S=1, M=L
    needed = -MK / (2 * np.pi)  # 2*poleMoment^2/S >= -M*K(tau_s)/pi  <=>  poleMoment^2/S >= needed
    return dict(x=x, L=L, cauchy_schwarz_bound_poleMoment2_over_S=cs_bound,
                bathtub_M_K_tau_s=MK, needed_poleMoment2_over_S=needed,
                margin_available_minus_needed=cs_bound - needed,
                strategy_succeeds=bool(cs_bound >= needed))


if __name__ == "__main__":
    out = {}

    out["envelope_plus_pole_margin_at_x2"] = envelope_plus_pole_margin(2.0)

    family_rows = {}
    for x in [2.0, 2.5, 3.0]:
        L, rows = family_scan(x, [2, 3, 4, 6, 8, 12])
        family_rows[str(x)] = dict(L=L, rows=rows)
    out["raised_cosine_family_scan"] = family_rows

    ritz_rows = {}
    for x in [2.0, 2.1, 2.2, 2.5, 3.0]:
        L, rows = ritz_scan(x, [6, 10, 14, 18])
        ritz_rows[str(x)] = dict(L=L, rows=rows)
    out["rayleigh_ritz_certified_scan"] = ritz_rows

    with open("_out/243_narrow_window_gate.json", "w") as f:
        json.dump(out, f, indent=1)

    print(json.dumps(out, indent=1))
