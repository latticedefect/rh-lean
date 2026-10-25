"""
257_legendre_head_certificate.sage (2026-09-01)

Finite certificate shape for Stability at level x (all windows at that
level), tau-side two-band split with the pole kept and the head as a
compact operator:
  weilForm(x,g) = 2 M0^2 + (1/pi) int_0^inf ghat^2 m_x,  m_x = k - 2 D_x
  >= 2 M0^2 + mu_T ||g||^2 + (1/pi) int_0^T ghat^2 (m_x - mu_T)  =: R(g),
  mu_T := k(T) - 2 S_x  (<= inf_{tau>=T} m_x by monotonicity of k, |D_x| <= S_x),
using (1/pi) int_T^inf ghat^2 = ||g||^2 - (1/pi) int_0^T ghat^2 (Plancherel).
Basis: even Legendre P_{2j}(w/a) on [-a,a], a = log(x)/2, Gram 2a/(4j+1).
Head-band transforms obey |P_hat_j(tau)| <= 2a (tau a/2)^{2j} / (2j)!, so
block-tail couplings are super-exponentially small. Computes, per (x, T):
mu_T, the block matrix R_J in the Gram-orthonormal metric, lambda_min(R_J)
vs the full-form lambda_min from 255, the rigorous tail budget for the
pole vector and the head block beyond J, and the 2x2 Schur certificate.
Receipt: _out/257_legendre_head_certificate.json
"""
import json, os, time
import numpy as np
import mpmath as mp
from numpy.polynomial.legendre import leggauss, legval
from math import factorial

os.makedirs("_out", exist_ok=True)
OUT = "_out/257_legendre_head_certificate.json"
out = {}


def save():
    with open(OUT, "w") as f:
        json.dump(out, f, indent=1, default=float)


mp.mp.dps = 20


def archKernel(tau):
    return float(mp.re(mp.digamma(mp.mpc(mp.mpf(1) / 4, mp.mpf(tau) / 2))) - mp.log(mp.pi))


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


NW = 1200
_sw, _ww = leggauss(NW)


def leg_even(j, s):
    c = np.zeros(2 * j + 1)
    c[2 * j] = 1.0
    return legval(s, c)


def tau_grid(T, per_piece=800):
    edges = [0.0, 2.0, 6.0, 12.0, 24.0, T]
    edges = [e for e in edges if e < T] + [T]
    ts, ws = [], []
    s, w = leggauss(per_piece)
    for t0, t1 in zip(edges[:-1], edges[1:]):
        ts.append(t0 + (t1 - t0) * 0.5 * (s + 1.0))
        ws.append((t1 - t0) * 0.5 * w)
    return np.concatenate(ts), np.concatenate(ws)


_kcache = {}
def k_on(tau):
    key = tau.tobytes()
    if key not in _kcache:
        _kcache[key] = np.array([archKernel(t) for t in tau])
    return _kcache[key]


def certificate(x, T, J):
    x = float(x); T = float(T); J = int(J)
    L = float(np.log(x))
    a = L / 2
    ns = [n for n in range(2, int(np.floor(x)) + 1) if vonMangoldt(n) > 0]
    wts = {n: vonMangoldt(n) / np.sqrt(n) for n in ns}
    Sx = sum(wts.values())
    mu = archKernel(T) - 2 * Sx
    # w-grid on [-a, a]
    w = a * _sw
    ww = a * _ww
    Phi = np.stack([leg_even(j, w / a) for j in range(J)], axis=1)  # NW x J
    Gd = np.array([2 * a / (4 * j + 1) for j in range(J)])
    P = Phi.T @ (np.cosh(w / 2) * ww)
    # tau-grid, head band
    tau, wt = tau_grid(T)
    kv = k_on(tau)
    Dx = np.zeros_like(tau)
    for n in ns:
        Dx += wts[n] * np.cos(tau * np.log(n))
    m = kv - 2 * Dx
    Phat = np.cos(np.outer(tau, w)) @ (Phi * ww[:, None])  # ntau x J
    B = (Phat.T * ((m - mu) * wt)[None, :]) @ Phat / np.pi
    Ginvh = np.diag(1 / np.sqrt(Gd))
    R = mu * np.diag(Gd) + 2 * np.outer(P, P) + B
    Rn = Ginvh @ R @ Ginvh
    Rn = 0.5 * (Rn + Rn.T)
    ev, vec = np.linalg.eigh(Rn)
    lam_R = float(ev[0])
    # reference: full form in the same basis (no split), for the loss check
    tauF, wtF = tau_grid(400.0, per_piece=1500)
    kF = k_on(tauF)
    DxF = np.zeros_like(tauF)
    for n in ns:
        DxF += wts[n] * np.cos(tauF * np.log(n))
    mF = kF - 2 * DxF
    PhatF = np.cos(np.outer(tauF, w)) @ (Phi * ww[:, None])
    AF = (PhatF.T * (mF * wtF)[None, :]) @ PhatF / np.pi
    QF = 2 * np.outer(P, P) + AF
    Qn = Ginvh @ QF @ Ginvh
    lam_Q = float(np.linalg.eigvalsh(0.5 * (Qn + Qn.T))[0])
    # rigorous tail budget (Gram-orthonormal metric): entries scale by sqrt((4j+1)/(2a))
    def phat_bound(j):
        return 2 * a * (T * a / 2) ** (2 * j) / factorial(2 * j)
    def pole_bound(j):  # |int P_{2j}(w/a) cosh(w/2) dw| <= 2a (a/2)^{2j} cosh(a/2)/(2j)!
        return 2 * a * (a / 2) ** (2 * j) * np.cosh(a / 2) / factorial(2 * j)
    mmax = float(np.max(np.abs(m - mu)))
    tail = []
    for j in [J, J + 1, J + 2, J + 5, J + 10]:
        sc = np.sqrt((4 * j + 1) / (2 * a))
        tail.append(dict(j=j, phat_bound=phat_bound(j), pole_bound_scaled=pole_bound(j) * sc,
                         head_row_bound_scaled=(mmax * T / np.pi) * phat_bound(j) * sc * np.sqrt((4 * 0 + 1) / (2 * a)) * 2 * a))
    # actual smallest-index quantities at the block edge
    edge = dict(P_last_scaled=float(abs(P[-1]) / np.sqrt(Gd[-1])),
                B_last_diag_scaled=float(B[-1, -1] / Gd[-1]),
                B_last_row_max_scaled=float(np.max(np.abs(Rn[-1, :-1]))))
    # 2x2 Schur certificate against the tail: tail floor mu (in orthonormal metric), coupling bound
    coup = 2 * float(np.linalg.norm(P / np.sqrt(Gd))) * pole_bound(J) * np.sqrt((4 * J + 1) / (2 * a)) * 2 \
        + (mmax * T / np.pi) * phat_bound(J) * np.sqrt((4 * J + 1) / (2 * a)) * 2 * a * np.sqrt(J) * 4
    tail_defect = (mmax * T / np.pi) * phat_bound(J) ** 2 * ((4 * J + 1) / (2 * a)) * 4 + 2 * (pole_bound(J) ** 2) * ((4 * J + 1) / (2 * a)) * 4
    ok = bool(lam_R > 0 and (mu - tail_defect) > 0 and lam_R * (mu - tail_defect) > coup ** 2)
    return dict(x=x, L=L, a=a, T=T, J=J, S_x=Sx, mu_T=mu, mmax=mmax, lam_min_R=lam_R,
                lam_min_Q_ref=lam_Q, loss=lam_Q - lam_R, tail=tail, edge=edge,
                coupling_bound=coup, tail_defect_bound=tail_defect, certificate_ok=ok,
                minimizer_first_coeffs=[float(c) for c in vec[:6, 0]])


if __name__ == "__main__":
    t0 = time.time()
    rows = []
    for x in [2.0, 2.2, 2.4, 2.6, 2.9]:
        for T in [30.0, 45.0, 70.0]:
            for J in [16, 24, 32]:
                r = certificate(x, T, J)
                r["elapsed_s"] = time.time() - t0
                rows.append(r)
                out["rows"] = rows
                save()
                print(json.dumps(dict(x=x, T=T, J=J, mu=r["mu_T"], lamR=r["lam_min_R"], lamQ=r["lam_min_Q_ref"],
                                      loss=r["loss"], coup=r["coupling_bound"], defect=r["tail_defect_bound"],
                                      ok=r["certificate_ok"], edge=r["edge"]), default=float))
    out["elapsed_s"] = time.time() - t0
    save()
