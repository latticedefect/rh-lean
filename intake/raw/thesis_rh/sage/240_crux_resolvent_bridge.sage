"""
240_crux_resolvent_bridge.sage (2026-08-31)

H-240 (registered in proof.md before this run): the crux bridge. Per (p, L):
F(t) = Tr(S2 (S2^2+t^2 I)^-1 Z^2); H-240a: (2/pi) int_0^inf F dt = Tr(J Z^2).
Moments M_j = Tr(S2^j Z^2), j <= 6; H-240b: spectral vs raw-Brandt weighted
walk expression, two ways. G(u) = Tr((I - u S2)^-1 Z^2); H-240c: contour
recovery of Tr(J Z^2) from G around the positive spectrum.
Machinery identical to 231.
"""
import json, os
import numpy as np
from math import log as mlog, sqrt as msqrt, sinh, cosh, exp, pi as mpi
os.makedirs("_out", exist_ok=True)
from mpmath import mp, mpc, digamma, quad as mpquad
mp.dps = 30

def Acorr(t, L):
    if t < 0: t = -t
    if t >= L: return 0.0
    return sinh((L - t) / 2.0) + ((L - t) / 2.0) * cosh(t / 2.0)

def ghat(tau, L):
    from mpmath import sin as msin, cos as mcos
    a = 0.5
    num = a * sinh(a * L / 2.0) * float(mcos(tau * L / 2.0)) + tau * cosh(a * L / 2.0) * float(msin(tau * L / 2.0))
    return 2.0 * num / (a * a + tau * tau)

def support(L):
    X = exp(L / 2.0)
    out = []
    n = 2
    while n <= X:
        f = factor(n)
        if len(f) == 1:
            out.append((int(n), float(mlog(int(f[0][0])))))
        n += 1
    return out

win = {}
for L in [4.0, 6.0]:
    sup = support(L)
    c = {m: lam * (1.0 + 1.0 / m) / 2.0 for m, lam in sup}
    e = sum(cm / msqrt(m) * float(sigma(m, 1)) for m, cm in c.items())
    win[L] = (c, e)
    print("L=%.0f nsup=%d e=%.4f" % (L, len(c), e), flush=True)

def balance_weights(B2):
    n = B2.nrows()
    w = [None] * n
    w[0] = 1.0
    queue = [0]
    while queue:
        i = queue.pop()
        for j in range(n):
            if w[j] is None and B2[i, j] != 0 and B2[j, i] != 0:
                w[j] = w[i] * float(B2[i, j]) / float(B2[j, i])
                queue.append(j)
    assert all(v is not None for v in w)
    return np.array(w, dtype=float)

res = {"cells": []}
for p in [101, 211, 499]:
    B = BrandtModule(p)
    B2raw = B.hecke_matrix(2)
    w = balance_weights(B2raw)
    d_half = np.sqrt(w); Dh = np.diag(d_half); Dhi = np.diag(1.0 / d_half)
    A2 = np.array(matrix(RDF, B2raw).numpy(), dtype=float)
    S2 = 0.5 * ((Dh @ A2 @ Dhi) + (Dh @ A2 @ Dhi).T)
    lam, U = np.linalg.eigh(S2)
    min_abs_eig = float(np.min(np.abs(lam)))
    J = U @ np.diag(np.sign(lam)) @ U.T
    dim = S2.shape[0]
    hraw = {}
    for m in set(m for L in [4.0, 6.0] for m in win[L][0]):
        hraw[m] = np.array(matrix(RDF, B.hecke_matrix(m)).numpy(), dtype=float)
    for L in [4.0, 6.0]:
        c, e = win[L]
        Zraw = None
        for m, cm in c.items():
            Am = hraw[m] * (cm / msqrt(m))
            Zraw = Am if Zraw is None else Zraw + Am
        Zs = 0.5 * ((Dh @ Zraw @ Dhi) + (Dh @ Zraw @ Dhi).T)
        Z2 = Zs @ Zs
        target = float(np.trace(J @ Z2))
        # --- H-240a: resolvent representation ---
        zi = U.T @ Z2 @ U
        diagz = np.diag(zi)
        def F(t):
            tt = float(t)
            return float(np.sum(lam / (lam * lam + tt * tt) * diagz))
        val_a = (2.0 / mpi) * float(mpquad(F, [0, 1, 3, 10, 100, 10000]))
        gate_a = abs(val_a - target)
        # --- H-240b: moments two ways ---
        gate_b = 0.0
        Mspec = []
        Mraw_acc = []
        # raw side: Tr_D( B2raw^j * Zraw * Zraw ) in the D-metric =
        # Tr( S2^j Zs Zs ) exactly when computed as Dh (...) Dhi similarity
        Sj = np.eye(dim)
        Braw_j = np.eye(dim)
        for j in range(0, 7):
            ms = float(np.trace(Sj @ Z2))
            # raw two-way: similarity-invariant trace of (B2raw^j Zraw Zraw)
            # computed in the D-symmetrized frame independently:
            Rj = Dh @ Braw_j @ (Zraw @ Zraw) @ Dhi
            mr = float(np.trace(Rj))
            Mspec.append(ms); Mraw_acc.append(mr)
            gate_b = max(gate_b, abs(ms - mr))
            Sj = Sj @ S2
            Braw_j = Braw_j @ A2
        # --- H-240c: contour recovery from G(u) = Tr((I-uS2)^-1 Z^2) ---
        # sgn via contour: Tr(J Z^2) = (1/pi) * Integral over vertical line
        # Re(u)=0? Use the spectral identity: sum sgn(l)*z = (1/2pi i) oint G'(...)...
        # Implement the registered discretized contour: a rectangle around the
        # POSITIVE spectrum in the eigenvalue plane for H(s)=Tr((sI-S2)^-1 Z^2):
        # sum_{l>0} z_l = (1/2pi i) oint_C H(s) ds, C enclosing (0, 3.1].
        smax = float(np.max(lam)) + 0.5
        eps = min_abs_eig * 0.5
        NN = 4000
        acc = 0.0 + 0.0j
        corners = [complex(eps, -1.0), complex(smax, -1.0), complex(smax, 1.0), complex(eps, 1.0)]
        for k in range(4):
            a0, b0 = corners[k], corners[(k + 1) % 4]
            for step in range(NN):
                s1 = a0 + (b0 - a0) * (step / NN)
                s2_ = a0 + (b0 - a0) * ((step + 1) / NN)
                sm = 0.5 * (s1 + s2_)
                Hs = np.sum(diagz / (sm - lam))
                acc += Hs * (s2_ - s1)
        pos_sum = (acc / (2.0j * mpi)).real
        neg_sum = float(np.trace(Z2)) - pos_sum
        val_c = pos_sum - neg_sum
        gate_c = abs(val_c - target)
        cell = {"p": int(p), "L": float(L), "dim": int(dim),
                "min_abs_eig": min_abs_eig,
                "target_TrJZ2": target,
                "resolvent_val": float(val_a), "gate_a": float(gate_a),
                "moments_spec": [float(x) for x in Mspec],
                "gate_b": float(gate_b),
                "contour_val": float(val_c), "gate_c": float(gate_c)}
        res["cells"].append(cell)
        with open("_out/240_cells.jsonl", "a") as f:
            f.write(json.dumps(cell) + "\n")
        print("p=%4d L=%.0f |mineig|=%.3e  TrJZ2=%10.4f  resolv=%10.4f (dA=%.1e)  M0..2=%s  (dB=%.1e)  contour=%10.4f (dC=%.1e)" %
              (p, L, min_abs_eig, target, val_a, gate_a,
               "[%.2f,%.2f,%.2f]" % (Mspec[0], Mspec[1], Mspec[2]), gate_b, val_c, gate_c), flush=True)

ga = max(cc["gate_a"] for cc in res["cells"])
gb = max(cc["gate_b"] for cc in res["cells"])
gc = max(cc["gate_c"] for cc in res["cells"])
res["verdicts"] = {"H240a_max": float(ga), "H240a": bool(ga <= 1e-8),
                   "H240b_max": float(gb), "H240b": bool(gb <= 1e-9),
                   "H240c_max": float(gc), "H240c": bool(gc <= 1e-6)}
json.dump(res, open("_out/240_crux_resolvent_bridge.json", "w"), indent=1)
print("VERDICTS a=%.2e(%s) b=%.2e(%s) c=%.2e(%s)" %
      (ga, res["verdicts"]["H240a"], gb, res["verdicts"]["H240b"], gc, res["verdicts"]["H240c"]), flush=True)
print("240 DONE", flush=True)
