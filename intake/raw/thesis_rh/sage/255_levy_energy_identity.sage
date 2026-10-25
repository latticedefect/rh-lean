"""
255_levy_energy_identity.sage (2026-09-01)

The truncated Weil form on width-L windows, rewritten in w-space:
  arch(g) := (1/pi) int_0^inf ghat(tau)^2 k(tau) dtau
           = k(0) ||g||^2 + int_0^inf rho(u) (||g||^2 - A_g(u)) du
  rho(u) = 2 exp(-u/2) / (1 - exp(-2u)),   k(0) = psi(1/4) - log(pi)
  A_g(u) = int g(w) g(w+u) dw,   ||g||^2 - A_g(u) = (1/2) ||g(.+u) - g||^2
  comb: -2 sum_{n<=x} Lambda(n)/sqrt(n) A_g(log n)
      = 2 sum_{n<=x} Lambda(n)/sqrt(n) (||g||^2 - A_g(log n)) - 2 S_x ||g||^2
  S_x = sum_{n<=x} Lambda(n)/sqrt(n).
Computes: (A) identity check, tau-side digamma quadrature vs w-side rho
quadrature, on explicit windows; (B) c(L) = k(0) + int_L^inf rho and its root;
(C) Rayleigh-Ritz minimum of weilForm(x,g)/||g||^2 in the orthogonal even
cosine basis cos(j pi w / a) on [-a, a], a = log(x)/2, entirely in w-space
(closed-form autocorrelations, Gauss-Legendre in u = L s^2, no digamma),
with the comb, without the comb, and without pole and comb; the split of
the form at the minimizer.
Receipt: _out/255_levy_energy_identity.json
"""
import json, os, time
import numpy as np
import mpmath as mp
from numpy.polynomial.legendre import leggauss

os.makedirs("_out", exist_ok=True)
OUT = "_out/255_levy_energy_identity.json"
out = {}


def save():
    with open(OUT, "w") as f:
        json.dump(out, f, indent=1, default=float)


mp.mp.dps = 20
K0 = mp.digamma(mp.mpf(1) / 4) - mp.log(mp.pi)
K0f = float(K0)


def rho_mp(u):
    u = mp.mpf(u)
    return 2 * mp.exp(-u / 2) / (1 - mp.exp(-2 * u))


def rho_tail(L):
    return mp.quad(rho_mp, [mp.mpf(L), mp.inf])


def c_of_L(L):
    return K0 + rho_tail(L)


def archKernel(tau):
    return mp.re(mp.digamma(mp.mpc(mp.mpf(1) / 4, mp.mpf(tau) / 2))) - mp.log(mp.pi)


def vonMangoldt(n):
    if n < 2:
        return 0.0
    m, p = n, 2
    while p * p <= m:
        if m % p == 0:
            k = m
            while k % p == 0:
                k //= p
            return float(np.log(p)) if k == 1 else 0.0
        p += 1
    return float(np.log(m))


# ---------- (A) identity check on explicit windows (mpmath, independent) ----------

def raised_cosine(L, p):
    a = mp.mpf(L) / 2
    def g(w):
        w = mp.mpf(w)
        if abs(w) >= a:
            return mp.mpf(0)
        return mp.cos(mp.pi * w / L) ** p
    return g, a


def two_bump(L, eps):
    a = mp.mpf(L) / 2
    c = a - eps
    def g(w):
        w = mp.mpf(w)
        d = abs(abs(w) - c)
        if d >= eps:
            return mp.mpf(0)
        return mp.cos(mp.pi * d / (2 * eps)) ** 2
    return g, a


def identity_check(g, a, label):
    """tau-side (digamma, fixed Gauss-Legendre grids, truncated at TAU_MAX) vs
    w-side (rho, mpmath adaptive quadrature)."""
    L = 2 * a
    af = float(a)
    # w-side, mpmath
    norm2 = mp.quad(lambda w: g(w) ** 2, [-a, a])

    def A(u):
        u = mp.mpf(u)
        if u >= L:
            return mp.mpf(0)
        return mp.quad(lambda w: g(w) * g(w + u), [-a, a - u])

    energy = mp.quad(lambda u: rho_mp(u) * (norm2 - A(u)), [0, L / 4, L / 2, L])
    arch_w = K0 * norm2 + energy + norm2 * rho_tail(L)
    # tau-side, numpy GL grids; ghat exact for smooth g on 2000 nodes
    wn = af * _s
    ww = af * _ws
    gv = np.array([float(g(w)) for w in wn])
    pieces = [(0.0, 5.0), (5.0, 25.0), (25.0, 100.0), (100.0, 200.0), (200.0, 400.0)]
    arch_tau = 0.0
    piece_vals = []
    for (t0, t1) in pieces:
        tn = t0 + (t1 - t0) * _s
        tw = (t1 - t0) * _ws
        ghat = 2.0 * (np.cos(np.outer(tn, wn)) @ (gv * ww))
        kv = np.array([float(archKernel(t)) for t in tn])
        val = float(np.sum(tw * ghat ** 2 * kv)) / np.pi
        piece_vals.append(val)
        arch_tau += val
    return dict(label=label, L=float(L), norm2=float(norm2), arch_tau=float(arch_tau),
                arch_w=float(arch_w), energy_term=float(energy),
                tau_pieces=piece_vals, last_piece_rel=abs(piece_vals[-1] / arch_tau),
                rel_dev=float(abs(arch_tau - float(arch_w)) / abs(arch_tau)))


# ---------- (C) Rayleigh-Ritz in the even cosine basis, w-space, numpy ----------

NGL = 2000
_s, _ws = leggauss(NGL)
_s = 0.5 * (_s + 1.0)
_ws = 0.5 * _ws


def rho_np(u):
    return 2.0 * np.exp(-u / 2.0) / (-np.expm1(-2.0 * u))


def A_ij_np(i, j, u, a):
    """int_{-a}^{a-u} cos(i pi w/a) cos(j pi (w+u)/a) dw, vectorized in u (0 <= u < 2a)."""
    al = i * np.pi / a
    be = j * np.pi / a
    lo = -a
    hi = a - u
    if i == 0 and j == 0:
        I1 = hi - lo
    else:
        s = al + be
        I1 = (np.sin(s * hi + be * u) - np.sin(s * lo + be * u)) / s
    if i == j:
        I2 = (hi - lo) * np.cos(be * u)
    else:
        d = al - be
        I2 = (np.sin(d * hi - be * u) - np.sin(d * lo - be * u)) / d
    return 0.5 * (I1 + I2)


def gram_diag(N, a):
    return np.array([2 * a if j == 0 else a for j in range(N)])


def pole_vec(N, a):
    return np.array([(-1) ** j * np.sinh(a / 2) / ((j * np.pi / a) ** 2 + 0.25)
                     for j in range(N)])


def energy_matrix(N, a):
    L = 2 * a
    u = L * _s ** 2
    wu = _ws * 2 * L * _s
    r = rho_np(u) * wu
    tail = float(rho_tail(L))
    Gd = gram_diag(N, a)
    E = np.zeros((N, N))
    for i in range(N):
        for j in range(i, N):
            gij = Gd[i] if i == j else 0.0
            val = np.sum(r * (gij - A_ij_np(i, j, u, a))) + gij * tail
            E[i, j] = E[j, i] = val
    return E


def shift_matrix(N, a, t):
    Gd = gram_diag(N, a)
    C = np.zeros((N, N))
    if t >= 2 * a:
        return np.diag(Gd)
    tt = np.array([t])
    for i in range(N):
        for j in range(i, N):
            gij = Gd[i] if i == j else 0.0
            C[i, j] = C[j, i] = gij - A_ij_np(i, j, tt, a)[0]
    return C


def ritz(x, N):
    x = float(x)
    N = int(N)
    L = float(np.log(x))
    a = L / 2
    Gd = gram_diag(N, a)
    P = pole_vec(N, a)
    E = energy_matrix(N, a)
    ns = list(range(2, int(np.floor(x)) + 1))
    comb = np.zeros((N, N))
    Sx = 0.0
    for n in ns:
        lam = vonMangoldt(n)
        if lam == 0.0:
            continue
        Sx += lam / np.sqrt(n)
        comb += 2 * (lam / np.sqrt(n)) * shift_matrix(N, a, float(np.log(n)))
    G = np.diag(Gd)
    Ginvh = np.diag(1 / np.sqrt(Gd))
    pole = 2 * np.outer(P, P)
    Q_full = pole + E + comb + (K0f - 2 * Sx) * G
    Q_vac = pole + E + K0f * G
    Q_arch = E + K0f * G

    def lam_min(Q):
        M = Ginvh @ Q @ Ginvh
        M = 0.5 * (M + M.T)
        ev, vec = np.linalg.eigh(M)
        v = Ginvh @ vec[:, 0]
        return float(ev[0]), v

    lf, vf = lam_min(Q_full)
    lv, _ = lam_min(Q_vac)
    la, _ = lam_min(Q_arch)
    n2 = float(vf @ G @ vf)
    split = dict(pole=float(vf @ pole @ vf) / n2, energy_arch=float(vf @ E @ vf) / n2,
                 energy_comb=float(vf @ comb @ vf) / n2, scalar=float(K0f - 2 * Sx))
    return dict(x=float(x), L=L, N=N, S_x=float(Sx), kappa=float(2 * Sx - K0f),
                lam_min_full=lf, lam_min_vac=lv, lam_min_arch=la, split_at_min=split,
                c_of_L=float(c_of_L(L)), minimizer_coeffs=[float(c) for c in vf[:8]])


# ---------- (D) high-precision probe (mpmath), near-zero levels ----------

def A_ij_mp(i, j, u, a):
    u = mp.mpf(u)
    if u >= 2 * a:
        return mp.mpf(0)
    al = i * mp.pi / a
    be = j * mp.pi / a
    lo, hi = -a, a - u
    if i == 0 and j == 0:
        I1 = hi - lo
    else:
        s_ = al + be
        I1 = (mp.sin(s_ * hi + be * u) - mp.sin(s_ * lo + be * u)) / s_
    if i == j:
        I2 = (hi - lo) * mp.cos(be * u)
    else:
        d_ = al - be
        I2 = (mp.sin(d_ * hi - be * u) - mp.sin(d_ * lo - be * u)) / d_
    return (I1 + I2) / 2


def ritz_mp(x, N, dps=30):
    mp.mp.dps = dps
    x = mp.mpf(x)
    N = int(N)
    L = mp.log(x)
    a = L / 2
    K0h = mp.digamma(mp.mpf(1) / 4) - mp.log(mp.pi)
    tail = rho_tail(L)
    Gd = [2 * a if j == 0 else a for j in range(N)]
    P = [(-1) ** j * mp.sinh(a / 2) / ((j * mp.pi / a) ** 2 + mp.mpf(1) / 4) for j in range(N)]
    pts = [L * mp.mpf(k) / 16 for k in range(17)]
    Q = mp.matrix(N, N)
    ns = list(range(2, int(mp.floor(x)) + 1))
    Sx = mp.mpf(0)
    lams = {}
    for n in ns:
        lam = vonMangoldt(n)
        if lam == 0.0:
            continue
        lams[n] = mp.log(n) / mp.sqrt(n) if abs(lam - float(np.log(n))) < 1e-12 else mp.mpf(lam) / mp.sqrt(n)
        Sx += lams[n]
    for i in range(N):
        for j in range(i, N):
            gij = Gd[i] if i == j else mp.mpf(0)
            e = mp.quad(lambda u: rho_mp(u) * (gij - A_ij_mp(i, j, u, a)), pts) + gij * tail
            c = mp.mpf(0)
            for n, wn_ in lams.items():
                t = mp.log(n)
                c += 2 * wn_ * (gij - A_ij_mp(i, j, t, a))
            val = 2 * P[i] * P[j] + e + c + (K0h - 2 * Sx) * gij
            Q[i, j] = val
            Q[j, i] = val
    D = mp.diag([1 / mp.sqrt(Gd[j]) for j in range(N)])
    M = D * Q * D
    ev = mp.eigsy(M, eigvals_only=True)
    lam_min = min(ev)
    mp.mp.dps = 20
    return dict(x=float(x), N=N, dps=dps, lam_min_full=float(lam_min),
                lam_min_full_str=mp.nstr(lam_min, 12))


if __name__ == "__main__":
    t0 = time.time()
    out["constants"] = dict(k0=K0f, psi_quarter=float(mp.digamma(mp.mpf(1) / 4)),
                            log_pi=float(mp.log(mp.pi)), n_gl=NGL)

    # (B) the scalar threshold
    Lstar = mp.findroot(c_of_L, 0.1)
    out["scalar_threshold"] = dict(L_star=float(Lstar), X_star=float(mp.exp(Lstar)),
                                   c_at=[dict(L=float(L), c=float(c_of_L(L)))
                                         for L in [0.05, 0.1, 0.1761, 0.4, mp.log(2), 1.0,
                                                   mp.log(3), mp.log(5), 2.0, 3.0]])
    save()
    print(json.dumps(out["scalar_threshold"]))

    # (C) Rayleigh-Ritz scans (fast; run first)
    rows = []
    xs = [1.05, 1.1, 1.1925, 1.3, 1.5, 1.7, 1.9, 2.0, 2.1, 2.2, 2.3, 2.4, 2.5, 2.6,
          2.7, 2.8, 2.9, 3.0, 3.2, 3.5, 4.0, 4.5, 5.0]
    for x in xs:
        for N in [8, 16, 32, 48]:
            r = ritz(x, N)
            r["elapsed_s"] = time.time() - t0
            rows.append(r)
            out["ritz"] = rows
            save()
            print(json.dumps(r, default=float))

    # (A) identity checks (slow, mpmath, independent route)
    checks = []
    g, a = raised_cosine(mp.log(2), 2)
    checks.append(identity_check(g, a, "raised_cosine_p2_L_log2"))
    out["identity_checks"] = checks
    save()
    print(json.dumps(checks[-1], default=float))
    g, a = raised_cosine(mp.log(3), 4)
    checks.append(identity_check(g, a, "raised_cosine_p4_L_log3"))
    out["identity_checks"] = checks
    save()
    print(json.dumps(checks[-1], default=float))
    g, a = two_bump(mp.log(3), mp.mpf("0.12"))
    checks.append(identity_check(g, a, "two_bump_L_log3_eps0.12"))
    out["identity_checks"] = checks
    save()
    print(json.dumps(checks[-1], default=float))

    # (D) high-precision probe
    hp = []
    for x, N in [(2.0, 24), (3.0, 24), (4.0, 24), (5.0, 24), (5.0, 32)]:
        r = ritz_mp(x, N, dps=30)
        r["elapsed_s"] = time.time() - t0
        hp.append(r)
        out["ritz_mp"] = hp
        save()
        print(json.dumps(r, default=float))
    out["elapsed_s"] = time.time() - t0
    save()
