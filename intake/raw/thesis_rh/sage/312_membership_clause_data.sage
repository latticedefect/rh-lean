"""
312_membership_clause_data.sage — 2026-09-11

Drives clause (M) of `multiplicative_rv_statement.md` -- the one load-bearing open clause,
since (P) reduces to it and the death clause is now BRS Cor 1.1 (cited, proved).

(M) Membership: the certified window minimizers converge as x -> inf to an object in H_1
with VANISHING DATA; then BRS Cor 1.1 kills it and the margin's death is forced.

Matching BRS coordinates to the thesis's (h = g * g~):
    prime-node data  f^(log n / 4 pi)  <->  A_g(log n)        (the autocorrelation)
    zero-node data   f((rho-1/2)/i)    <->  ghat(gamma)^2     (transform at the zeta zeros)

So (M)'s data is measurable on objects we already build. Machinery COPIED from script 112
(even sine modes k = 1,3,5,7,9,11, normalized; closed-form correlations; u-form
archimedean matrix; dps 30), with 112's own self-gate:
    qmin(zeta, x = 5) =?= 4.805644784236e-13   (receipts 100/91/92)

Computed per x in the certified ladder {3, 5, 13, 20, 30}:
  A. qmin and the bottom eigenvector c (the minimizer), ||c|| = 1 so ||g_c||^2 = 1.
  B. ZERO-NODE DATA: |Ghat_c(gamma_k)| for the first 6 zeta zeros, and the same at
     control points midway between consecutive zeros (to show it is the zeros, not smallness
     everywhere).
  C. PRIME-NODE DATA: A_{g_c}(log n) for every prime power n <= x.
  D. trends in x for both data sets.

Outputs: _out/312_membership_clause_data.json
"""
import json, os, time
from mpmath import mp, mpf, mpc, pi as mpi, log as mlog, exp as mexp, \
    sqrt as msqrt, sin as msin, cos as mcos, zetazero

OUT = os.path.join(os.path.dirname(os.path.abspath(__file__)), "_out")
os.makedirs(OUT, exist_ok=True)
mp.dps = 30
EULER = mp.euler
KS = [1, 3, 5, 7, 9, 11]
NM = len(KS)
rec = {"script": 312, "date": "2026-09-11", "gate": {}, "ladder": {}}

def corr_entry(ai, aj, u, L):
    if u >= L: return mpf(0)
    M = L - u
    if ai == aj:
        return (M * mcos(ai * u) + msin(ai * u) / ai) / L
    t1 = (msin(aj * u) - msin(ai * u)) / (ai - aj)
    t2 = (msin(ai * u) + msin(aj * u)) / (ai + aj)
    return (t1 + t2) / L

def pole_vec(avals, L):
    return [mp.quad(lambda w, a=a: msqrt(2 / L) * msin(a * (w + L / 2)) * mexp(-w / 2),
                    [-L / 2, L / 2]) for a in avals]

def arch_matrix(avals, L):
    n = len(avals); A0 = mp.eye(n); ARCH = mp.zeros(n, n)
    const = -EULER - mlog(mpi); tail = -mlog(1 - mexp(-2 * L))
    for i in range(n):
        for j in range(i, n):
            d0 = A0[i, j]
            fint = (lambda ai, aj, dd: (lambda u:
                    (mexp(-2 * u) * dd - mexp(-u / 2) * corr_entry(ai, aj, u, L)) /
                    (1 - mexp(-2 * u))))(avals[i], avals[j], d0)
            I = mp.quad(fint, [0, L])
            ARCH[i, j] = const * d0 + 2 * I + d0 * tail
            ARCH[j, i] = ARCH[i, j]
    return ARCH

def comb_weights(x):
    out = []
    for p in prime_range(2, int(x) + 1):
        m = 1
        while p ** m <= x:
            out.append((int(p ** m), mlog(mpf(int(p))))); m += 1
    return out

def comb_matrix(avals, L, teeth):
    n = len(avals); C = mp.zeros(n, n)
    for (nn, w) in teeth:
        u = mlog(mpf(nn))
        if u >= L: continue
        for i in range(n):
            for j in range(i, n):
                c = corr_entry(avals[i], avals[j], u, L)
                C[i, j] += 2 * w / msqrt(mpf(nn)) * c
                C[j, i] = C[i, j]
    return C

def build_M(x):
    L = mlog(mpf(x)); avals = [k * mpi / L for k in KS]
    m = pole_vec(avals, L)
    POLE = mp.zeros(NM, NM)
    for i in range(NM):
        for j in range(NM):
            POLE[i, j] = 2 * m[i] * m[j]
    ARCH = arch_matrix(avals, L)
    teeth = comb_weights(x)
    COMB = comb_matrix(avals, L, teeth)
    return POLE + ARCH - COMB, m, teeth, L, avals

def ghat_mode(a, L, tau):
    return mp.quad(lambda w: msqrt(2 / L) * msin(a * (w + L / 2)) * mcos(tau * w),
                   [-L / 2, L / 2])

print("GATE: qmin(zeta, x=5) vs certified 4.805644784236e-13", flush=True)
M5, _, _, _, _ = build_M(5)
E5 = mp.eigsy(M5, eigvals_only=True)
q5 = min([E5[i] for i in range(NM)])
ref5 = mpf("4.805644784236e-13")
print("   computed %s   rel err %s" % (mp.nstr(q5, 13), mp.nstr(abs(q5 - ref5) / ref5, 4)), flush=True)
rec["gate"] = {"qmin_x5": mp.nstr(q5, 20), "ref": mp.nstr(ref5, 20),
               "rel_err": float(abs(q5 - ref5) / ref5)}

GAM = [zetazero(k).imag for k in range(1, 7)]
print("\nzeta zeros: " + ", ".join(mp.nstr(g, 10) for g in GAM), flush=True)

for x in [3, 5, 13, 20, 30]:
    M, mvec, teeth, L, avals = build_M(x)
    E, V = mp.eigsy(M)
    evs = [E[i] for i in range(NM)]
    i0 = min(range(NM), key=lambda i: evs[i])
    qmin = evs[i0]
    c = [V[r, i0] for r in range(NM)]
    nrm = msqrt(sum(ci ** 2 for ci in c))
    c = [ci / nrm for ci in c]
    # zero-node data
    zdat = []
    for g in GAM:
        val = sum(c[i] * ghat_mode(avals[i], L, g) for i in range(NM))
        zdat.append(abs(val))
    # control points midway between zeros
    ctrl = []
    for k in range(len(GAM) - 1):
        t = (GAM[k] + GAM[k + 1]) / 2
        val = sum(c[i] * ghat_mode(avals[i], L, t) for i in range(NM))
        ctrl.append(abs(val))
    # prime-node data: A_{g_c}(log n) = c^T A(log n) c
    pdat = []
    for (nn, w) in teeth:
        u = mlog(mpf(nn))
        if u >= L: continue
        s = mpf(0)
        for i in range(NM):
            for j in range(NM):
                s += c[i] * c[j] * corr_entry(avals[i], avals[j], u, L)
        pdat.append((nn, s))
    print("\nx = %-3d  L = %-8s  qmin = %s" % (x, mp.nstr(L, 6), mp.nstr(qmin, 8)), flush=True)
    print("   ZERO-NODE |Ghat_c(gamma_k)|: " +
          ", ".join(mp.nstr(z, 5) for z in zdat), flush=True)
    print("   controls (midway)          : " +
          ", ".join(mp.nstr(z, 5) for z in ctrl), flush=True)
    print("   PRIME-NODE A_g(log n)      : " +
          ", ".join("%d:%s" % (nn, mp.nstr(s, 5)) for nn, s in pdat[:8]), flush=True)
    # --- the pole-orthogonal residual r = c - <c, mhat> mhat  (the near-annihilator)
    mn = msqrt(sum(mi ** 2 for mi in mvec))
    mh = [mi / mn for mi in mvec]
    ip = sum(c[i] * mh[i] for i in range(NM))
    r = [c[i] - ip * mh[i] for i in range(NM)]
    rn = msqrt(sum(ri ** 2 for ri in r))
    rr = [ri / rn for ri in r] if rn > 0 else r
    rz = [abs(sum(rr[i] * ghat_mode(avals[i], L, g) for i in range(NM))) for g in GAM]
    rp = []
    for (nn2, w2) in teeth:
        u2 = mlog(mpf(nn2))
        if u2 >= L: continue
        s2 = mpf(0)
        for i in range(NM):
            for j in range(NM):
                s2 += rr[i] * rr[j] * corr_entry(avals[i], avals[j], u2, L)
        rp.append((nn2, s2))
    print("   align(c, pole leg) = %s    ||residual|| = %s"
          % (mp.nstr(abs(ip), 10), mp.nstr(rn, 8)), flush=True)
    print("   RESIDUAL zero-node : " + ", ".join(mp.nstr(z, 5) for z in rz), flush=True)
    print("   RESIDUAL prime-node: " +
          ", ".join("%d:%s" % (a, mp.nstr(b, 5)) for a, b in rp[:6]), flush=True)
    print("   residual max zero = %s   max prime = %s"
          % (mp.nstr(max(rz), 6),
             mp.nstr(max(abs(b) for _, b in rp) if rp else mpf(0), 6)), flush=True)
    print("   max|zero data| = %s   max|prime data| = %s"
          % (mp.nstr(max(zdat), 6), mp.nstr(max(abs(s) for _, s in pdat) if pdat else mpf(0), 6)),
          flush=True)
    rec["ladder"][str(x)] = {
        "L": mp.nstr(L, 20), "qmin": mp.nstr(qmin, 20),
        "c": [mp.nstr(ci, 20) for ci in c],
        "zero_data": [mp.nstr(z, 20) for z in zdat],
        "control_data": [mp.nstr(z, 20) for z in ctrl],
        "prime_data": [[int(nn), mp.nstr(s, 20)] for nn, s in pdat],
        "max_zero_data": float(max(zdat)),
        "max_prime_data": float(max(abs(s) for _, s in pdat)) if pdat else 0.0,
        "align_pole": float(abs(ip)), "residual_norm": float(rn),
        "residual_zero": [float(z) for z in rz],
        "residual_prime": [[int(a), float(b)] for a, b in rp],
        "residual_max_zero": float(max(rz)),
        "residual_max_prime": float(max(abs(b) for _, b in rp)) if rp else 0.0}

with open(os.path.join(OUT, "312_membership_clause_data.json"), "w") as f:
    json.dump(rec, f, indent=1, default=lambda z: int(z) if hasattr(z,'is_integer') or str(type(z)).find('Integer')>=0 else str(z))
print("\nwrote _out/312_membership_clause_data.json", flush=True)
