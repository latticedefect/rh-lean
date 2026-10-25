"""
225_witness_design_equation.sage (2026-08-30)

H-225 (registered in proof.md before this run): witness design equation.
Per (L, p) cell: Q_p = (12/(p-1))(Tr(Z^2) - e^2), Z = sum c_m m^{-1/2} B_p(m);
D[c] = sum_{d} sum_{uv=square} c_{du} c_{dv} (uv)^{-1/2}; ||c||^2; P = 2 M0^2
+ (1/pi) int g^2 k; comb; W = P - 2 comb.  Design H-225a: c_m = Lambda(m)
m^{-1/2} g(log m), cosh carrier g(w) = cosh(w/2) on [-L/2, L/2].
Gates: closed-form ghat and A vs direct numerics; Q two-way (matrix vs
224-channel) at p=101, L=4.
"""
import json, os
from math import log as mlog, sqrt as msqrt, sinh, cosh, exp, pi as mpi
os.makedirs("_out", exist_ok=True)
from mpmath import mp, mpc, digamma, quad as mpquad, sin as msin, cos as mcos
mp.dps = 30
def ghat(tau, L):
    a = 0.5
    num = a*sinh(a*L/2.0)*float(mcos(tau*L/2.0)) + tau*cosh(a*L/2.0)*float(msin(tau*L/2.0))
    return 2.0*num/(a*a + tau*tau)
def Acorr(t, L):
    if t < 0: t = -t
    if t >= L: return 0.0
    return sinh((L-t)/2.0) + ((L-t)/2.0)*cosh(t/2.0)
def support(L):
    X = exp(L/2.0)
    out = []
    n = 2
    while n <= X:
        f = factor(n)
        if len(f) == 1: out.append((int(n), float(mlog(int(f[0][0])))))
        n += 1
    return out
res = {"gates": {}, "cells": []}
# --- gates: closed forms vs direct numerics (L=6) ---
L = 6.0
for tau in [0.3, 1.7]:
    direct = float(numerical_integral(lambda w: cosh(w/2.0)*cos(tau*w), -L/2, L/2)[0])
    res["gates"]["ghat_tau_%.1f" % tau] = [float(direct), float(ghat(tau, L)), float(abs(direct-ghat(tau, L)))]
for t in [1.3, 4.2]:
    direct = float(numerical_integral(lambda w: cosh(w/2.0)*cosh((w+t)/2.0), -L/2, L/2-t)[0])
    res["gates"]["A_t_%.1f" % t] = [float(direct), float(Acorr(t, L)), float(abs(direct-Acorr(t, L)))]
print("GATES:", {k: "%.3e" % v[2] for k, v in res["gates"].items()}, flush=True)
# --- per-window analytics ---
win = {}
for L in [4.0, 6.0]:
    X = exp(L)
    M0 = L/2.0 + sinh(L/2.0)
    def integrand(tau):
        tt = float(tau)
        k = float(digamma(mpc(0.25, tt/2.0)).real) - mlog(mpi)
        return ghat(tt, L)**2 * k
    arch = float(mpquad(integrand, [0, 2, 5, 20, 100, 1000, 10000, 100000]))/mpi
    tail = (2.0*cosh(L/4.0)**2/mpi)*(mlog(50000.0)+1.0)/100000.0
    P = 2.0*M0*M0 + arch
    comb = 0.0
    n = 2
    while n <= X:
        f = factor(n)
        if len(f) == 1:
            comb += float(mlog(int(f[0][0])))*Acorr(mlog(n), L)/msqrt(n)
        n += 1
    W = P - 2.0*comb
    sup = support(L)
    c = {m: lam*(1.0 + 1.0/m)/2.0 for m, lam in sup}   # Lambda(m) m^{-1/2} g(log m) = Lambda(m)(1+1/m)/2
    nrm = sum(v*v for v in c.values())
    # D[c]
    D = 0.0
    ms = sorted(c)
    for a in ms:
        for b in ms:
            for d in divisors(gcd(a, b)):
                u = a//d; v = b//d
                if ZZ(u*v).is_square():
                    D += c[a]*c[b]/msqrt(u*v)
    win[L] = (X, M0, arch, P, comb, W, c, nrm, D)
    print("L=%.0f  M0=%.4f arch=%.4f (tail~%.1e) P=%.4f comb=%.4f W=%.4f  |c|^2=%.4f D=%.4f" %
          (L, M0, arch, tail, P, comb, W, nrm, D), flush=True)
# --- Brandt cells ---
for p in [101, 211, 499, 1009, 2003]:
    B = BrandtModule(p)
    for L in [4.0, 6.0]:
        X, M0, arch, P, comb, W, c, nrm, D = win[L]
        e = sum(cm/msqrt(m)*float(sigma(m, 1)) for m, cm in c.items())
        Z = None
        for m, cm in c.items():
            M = B.hecke_matrix(m).change_ring(RDF)*(cm/msqrt(m))
            Z = M if Z is None else Z + M
        Q = 12.0*(float((Z*Z).trace()) - e*e)/(p-1)
        cell = {"p": int(p), "L": float(L), "Q": float(Q), "D": float(D),
                "norm_c2": float(nrm), "P": float(P), "comb": float(comb),
                "W": float(W), "Q_minus_D": float(Q-D),
                "D_minus_W_over_M02": float((D-W)/M0**2),
                "nc2_minus_P_over_M02": float((nrm-P)/M0**2)}
        res["cells"].append(cell)
        with open("_out/225_cells.jsonl", "a") as f: f.write(json.dumps(cell)+"\n")
        print("p=%5d L=%.0f  Q=%9.4f  D=%9.4f  Q-D=%9.4f  |c|^2=%8.4f  P=%9.4f  W=%9.4f" %
              (p, L, Q, D, Q-D, nrm, P, W), flush=True)
# --- two-way gate at p=101, L=4 ---
p = 101; L = 4.0
X, M0, arch, P, comb, W, c, nrm, D = win[L]
B = BrandtModule(p)
wdict = {}
for a in c:
    for b in c:
        for d in divisors(gcd(a, b)):
            n = (a//d)*(b//d)
            wdict[n] = wdict.get(n, 0.0) + c[a]*c[b]
Qchan = 0.0
for n, wn in sorted(wdict.items()):
    if n == 1:
        Qchan += wn*12.0*float(B.dimension()-1)/(p-1)  # Tr B(1) - sigma1(1) = dim - 1
    else:
        tr = float(B.hecke_matrix(n).trace()) - float(sigma(n, 1))
        Qchan += wn*12.0*tr/((p-1)*msqrt(n))
Qmat = [cc for cc in res["cells"] if cc["p"] == 101 and cc["L"] == 4.0][0]["Q"]
res["gates"]["two_way_Q_p101_L4"] = [float(Qmat), float(Qchan), abs(Qmat-Qchan)]
print("TWO-WAY GATE p=101 L=4: matrix=%.6f channel=%.6f diff=%.2e" % (Qmat, Qchan, abs(Qmat-Qchan)), flush=True)
json.dump(res, open("_out/225_witness_design_equation.json", "w"), indent=1)
print("225 DONE", flush=True)
