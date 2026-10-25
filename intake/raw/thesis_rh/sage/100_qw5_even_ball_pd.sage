"""
100_qw5_even_ball_pd.sage
Ball-arithmetic (Arb/RBF-CBF, 256-bit) evaluation of the x = 5 even-sector truncated
Weil form (conventions of 90: NB = 12 sine basis on [0, L], L = log 5, even modes
k in {1,3,5,7,9,11}) and a certified positive-definiteness test.
  Terms: pole (M01 closed form) and primes (corr closed form) exact in balls;
  archimedean via the tower identity (91, verified 1.15e-18):
    Arch = (-gamma - ln pi) A(0) + sum_{m>=0} [ A(0)/(m+1) - 2 LA(2m+1/2) ],
  with LA(s) = int_0^L e^{-su} A(u) du in exact closed form (complex-ball
  primitives), partial sum m < M, and the m >= M remainder summed EXACTLY by
  digamma/Hurwitz-zeta at complex argument (partial fractions); the e^{-sL}
  boundary parts of the remainder bounded by a geometric series and added as a
  ball radius.
  Certificates: interval Cholesky on M - q*I (all pivot balls > 0 => PD certified);
  bisection on q for a certified lower bound on the bottom eigenvalue; ball
  Rayleigh quotient on a float eigenvector for a certified upper bound.
  Internal gates: simplified corr form vs 90's general form (ball overlap);
  tower partial+tail at two M values agree; center-matrix eigenvalues vs 90's
  receipt.
OUTPUT: data only. Date 2026-07-02.
"""
from sage.all import (RealBallField, ComplexBallField, pi, euler_gamma,
                      prime_powers, Integer)
import json, os
import numpy as np

PREC = 256
RBF = RealBallField(PREC)
CBF = ComplexBallField(PREC)

try:
    BASE = os.path.dirname(os.path.abspath(__file__))
except NameError:
    BASE = os.getcwd()
OUTDIR = os.path.join(BASE, "_out")

checks = {}
data = {}

X = 5
L = RBF(X).log()
EVEN = [1, 3, 5, 7, 9, 11]
NE = len(EVEN)
PI = RBF(pi)
GAMMA = RBF(euler_gamma)
M_TOWER = 64

def a_k(k):
    return PI * k / L

# ---------- closed forms (90's conventions) ----------
def M01(k, c):
    a = a_k(k)
    c = RBF(c)
    return (RBF(2) / L).sqrt() * (-c * L / 2).exp() * a * \
        (1 - RBF(-1) ** k * (c * L).exp()) / (a * a + c * c)

def corr_general(i, j, t):
    """90's corr, ball version; exact branch at i == j."""
    ai, aj = a_k(i), a_k(j)
    U = L - t
    d, ss = ai - aj, ai + aj
    ph = aj * t
    def C(w, phase, wzero):
        if wzero:
            return U * phase.cos()
        return ((w * U + phase).sin() - phase.sin()) / w
    return (1 / L) * (C(d, -ph, i == j) - C(ss, ph, False))

def corr_simple(i, j, t):
    """Simplified exact form for odd i, j (sin(pi k) = 0 identities)."""
    ai, aj = a_k(i), a_k(j)
    if i == j:
        return (1 / L) * ((L - t) * (ai * t).cos() + (ai * t).sin() / ai)
    d, ss = ai - aj, ai + aj
    return (1 / L) * (((aj * t).sin() - (ai * t).sin()) / d
                      + ((ai * t).sin() + (aj * t).sin()) / ss)

def A_sym(i, j, t):
    return (corr_general(i, j, t) + corr_general(j, i, t)) / 2

# gate: simplified == general (both exact; balls must overlap) at sample points
gate_dev = RBF(0)
for (i, j) in [(1, 1), (1, 3), (3, 5), (5, 11), (9, 11)]:
    for tt in [L / 7, L / 3, 2 * L / 3]:
        g1 = A_sym(i, j, tt)
        g2 = (corr_simple(i, j, tt) + corr_simple(j, i, tt)) / 2
        gate_dev = gate_dev.max((g1 - g2).abs())
data['gate_simple_vs_general_maxdev'] = float(gate_dev.upper())
checks['G1 simplified corr form == general form (ball dev < 1e-60)'] = bool(
    gate_dev.upper() < 1e-60)

# ---------- LA(s) = int_0^L e^{-su} A(u) du, exact ----------
def I_sin(s, a):
    """int_0^L e^{-su} sin(au) du = Im[(e^{zL}-1)/z], z = -s+ia."""
    z = CBF(-s, a)
    return ((z * CBF(L)).exp() - 1) / z

def I_ucos(s, a):
    """int_0^L u e^{-su} cos(au) du = Re[(e^{zL}(zL-1)+1)/z^2], z = -s+ia."""
    z = CBF(-s, a)
    zL = z * CBF(L)
    return (zL.exp() * (zL - 1) + 1) / (z * z)

def LA(i, j, s):
    """int_0^L e^{-su} A_sym(i,j,u) du via the simplified exact form."""
    ai, aj = a_k(i), a_k(j)
    if i == j:
        Jc = I_sin(s, ai).real() * 0  # placeholder, computed below
        # (L-u)cos(au): L*int e^{-su}cos - int u e^{-su}cos
        z = CBF(-s, ai)
        Jcos = (((z * CBF(L)).exp() - 1) / z).real()
        Ku = I_ucos(s, ai).real()
        Isn = I_sin(s, ai).imag()
        return (1 / L) * (L * Jcos - Ku + Isn / ai)
    d, ss = ai - aj, ai + aj
    ci = (1 / L) * (1 / ss - 1 / d)
    cj = (1 / L) * (1 / d + 1 / ss)
    return ci * I_sin(s, ai).imag() + cj * I_sin(s, aj).imag()

# ---------- tower tail, exact (m >= M) ----------
def tail_exact(i, j, M):
    """sum_{m>=M} [ A0/(m+1) - 2 LA(2m+1/2) ]: rational parts EXACT via
    psi / Hurwitz zeta at complex argument; e^{-sL} boundary parts bounded
    geometrically and returned as a zero-centered ball radius."""
    Mb = RBF(M)
    smin = 2 * Mb + RBF(1) / 2
    ai, aj = a_k(i), a_k(j)
    # geometric bound for all e^{-sL}-carrying pieces of -2*LA
    #   |Isin exp part| <= e^{-sL} * (1)/|z| ... bound crudely and validly:
    #   each primitive's exp piece <= e^{-sL} * (L*|z|+2)/|z|^2 with |z|>=s.
    def geo_bound(coefabs):
        C = coefabs * (L * smin + 2) / (smin * smin)
        return C * (-smin * L).exp() / (1 - (-2 * L).exp())
    if i == j:
        a = ai
        alpha = CBF(RBF(1) / 4, a / 2)
        psiA = CBF(Mb + alpha.real(), alpha.imag()).psi()
        psi1 = RBF(Mb + 1).psi()
        z2A = CBF(2).zeta(CBF(Mb) + alpha)
        S1 = psiA.real() - psi1
        S2 = z2A.real() / (2 * L)
        S3 = -psiA.imag() / (L * a)
        rat = S1 + S2 + S3
        # exp-part magnitude coefficients of 2*LA: (1/L)*(L*1 + 1 + 1/a) ~ crude
        gb = geo_bound(2 * (1 / L) * (L + 1 + 1 / a) * (1 + smin * L))
    else:
        d, ss = ai - aj, ai + aj
        ci = (1 / L) * (1 / ss - 1 / d)
        cj = (1 / L) * (1 / d + 1 / ss)
        rat = RBF(0)
        for (c, a) in [(ci, ai), (cj, aj)]:
            alpha = CBF(RBF(1) / 4, a / 2)
            psiA = CBF(Mb + alpha.real(), alpha.imag()).psi()
            # sum_{m>=M} a/(s^2+a^2) = Im psi(M + 1/4 + i a/2) / 2
            rat += -2 * c * (psiA.imag() / 2)
        gb = geo_bound(2 * (abs(ci) + abs(cj)))
    return rat.add_error(gb.upper())

def arch_tower(i, j, M):
    A0 = A_sym(i, j, RBF(0))
    acc = (-GAMMA - PI.log()) * A0
    for m in range(M):
        s = RBF(2 * m) + RBF(1) / 2
        acc += A0 / (m + 1) - 2 * LA(i, j, s)
    acc += tail_exact(i, j, M)
    return acc

# gate: tower at two M values agrees (tail exactness)
t64 = arch_tower(1, 1, 64)
t96 = arch_tower(1, 1, 96)
data['gate_M64_vs_M96_dev'] = float((t64 - t96).abs().upper())
checks['G2 tower value independent of M (64 vs 96, dev < 1e-55)'] = bool(
    (t64 - t96).abs().upper() < 1e-55)

# ---------- assemble the even-sector matrix ----------
M0 = {k: M01(k, RBF(-1) / 2) for k in EVEN}
M1 = {k: M01(k, RBF(1) / 2) for k in EVEN}
MB = [[RBF(0)] * NE for _ in range(NE)]
for I, ki in enumerate(EVEN):
    for J, kj in enumerate(EVEN):
        MB[I][J] = M0[ki] * M1[kj] + M1[ki] * M0[kj]
for n in prime_powers(2, X + 1):
    n = int(n)
    ln = RBF(n).log()
    if not (ln < L):
        continue
    lam = RBF(int(Integer(n).prime_factors()[0])).log()
    wgt = 2 * lam / RBF(n).sqrt()
    for I, ki in enumerate(EVEN):
        for J, kj in enumerate(EVEN):
            if J >= I:
                c = A_sym(ki, kj, ln)
                MB[I][J] -= wgt * c
                if I != J:
                    MB[J][I] -= wgt * c
for I, ki in enumerate(EVEN):
    for J, kj in enumerate(EVEN):
        if J >= I:
            v = arch_tower(ki, kj, M_TOWER)
            MB[I][J] += v
            if I != J:
                MB[J][I] += v

maxrad = max(MB[I][J].rad() for I in range(NE) for J in range(NE))
data['max_entry_radius'] = float(RBF(maxrad).upper())
data['entries_mid'] = [[float(MB[I][J].mid()) for J in range(NE)] for I in range(NE)]
checks['E1 all 36 entry radii < 1e-40'] = bool(RBF(maxrad).upper() < 1e-40)

# ---------- center eigenvalues vs 90's receipt ----------
Mc = np.array(data['entries_mid'])
ev_c = sorted(np.linalg.eigvalsh(Mc).tolist())
data['center_eigenvalues'] = ev_c
ref = None
try:
    with open(os.path.join(OUTDIR, "90_certified_pinning_p1_uform.json")) as f:
        ref = json.load(f)['data']['even_sector_eigenvalues_x5']
except Exception:
    pass
data['eigenvalues_90'] = ref
if ref:
    checks['E2 center bottom eigenvalue within 1e-13 of 90 (u-form dps30)'] = bool(
        abs(ev_c[0] - ref[0]) < 1e-13)

# ---------- certified PD: interval Cholesky ----------
def ball_cholesky_pd(q):
    """True iff M - q*I is certified PD (all pivot balls strictly positive)."""
    A = [[MB[I][J] - (RBF(q) if I == J else RBF(0)) for J in range(NE)]
         for I in range(NE)]
    Lo = [[RBF(0)] * NE for _ in range(NE)]
    for k in range(NE):
        piv = A[k][k] - sum((Lo[k][r] * Lo[k][r] for r in range(k)), RBF(0))
        if not (piv > 0):
            return False
        Lo[k][k] = piv.sqrt()
        for i2 in range(k + 1, NE):
            Lo[i2][k] = (A[i2][k] - sum((Lo[i2][r] * Lo[k][r] for r in range(k)),
                                        RBF(0))) / Lo[k][k]
    return True

pd0 = ball_cholesky_pd(RBF(0))
checks['C1 M certified positive definite (interval Cholesky at q = 0)'] = bool(pd0)

# certified lower bound on lambda_min by bisection on Cholesky success
lo, hi = RBF(0), RBF(1e-11)
if pd0:
    for _ in range(80):
        mid = (lo + hi) / 2
        if ball_cholesky_pd(mid):
            lo = mid
        else:
            hi = mid
data['qmin_certified_lower_bound'] = float(lo.lower())

# certified upper bound: ball Rayleigh quotient on float bottom eigenvector
w, V = np.linalg.eigh(Mc)
v0 = V[:, 0].tolist()
vb = [RBF(x) for x in v0]
num = sum(vb[I] * MB[I][J] * vb[J] for I in range(NE) for J in range(NE))
den = sum(vb[I] * vb[I] for I in range(NE))
ray = num / den
data['qmin_certified_upper_bound'] = float(ray.upper())
checks['C2 certified bracket nonempty: lower bound < Rayleigh upper bound'] = bool(
    lo.lower() < ray.upper())
checks['C3 certified lower bound > 4e-13'] = bool(lo.lower() > 4e-13)

# ---------- report ----------
print("=" * 76)
print(" 100_qw5_even_ball_pd -- x = 5 even-sector ball evaluation + PD certificate")
print("=" * 76)
nfail = 0
for k, v in checks.items():
    print("  [%s] %s" % ("PASS" if v else "FAIL", k))
    nfail += 0 if v else 1
print("-" * 76)
print("  max entry radius       : %.3e" % data['max_entry_radius'])
print("  center eigenvalues     :", ["%.6e" % e for e in ev_c])
print("  qmin certified bracket : [%.6e, %.6e]" % (
    data['qmin_certified_lower_bound'], data['qmin_certified_upper_bound']))
print("  PD certified at q = 0  :", pd0)
print("-" * 76)
print("  %d/%d checks pass" % (len(checks) - nfail, len(checks)))

with open(os.path.join(OUTDIR, "100_qw5_even_ball_pd.json"), "w") as f:
    json.dump({"checks": {c: bool(v) for c, v in checks.items()},
               "data": data,
               "params": {"prec_bits": PREC, "M_tower": M_TOWER, "X": X,
                          "modes": EVEN},
               "all_pass": bool(all(checks.values()))}, f, indent=2, default=float)
print("saved -> _out/100_qw5_even_ball_pd.json")
