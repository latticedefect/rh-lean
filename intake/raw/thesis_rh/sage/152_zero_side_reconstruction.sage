"""
152_zero_side_reconstruction.sage
The Weil form computed twice, independently, at x = 5: SIDE A (prime
side) W_A = 2 M0^2 + (1/pi) int_0^Tarch ghat(tau)^2 k(tau) dtau
- 2 sum_{n<x} Lambda(n) n^{-1/2} A_g(log n), k(tau) =
Re psi(1/4 + i tau/2) - log pi; SIDE B (zero side) W_B(K) =
2 sum_{k<=K} ghat(gamma_k)^2 over the first K = 1000 nontrivial
zeros (mp.zetazero, computed once, cached to _out and reused).
Three windows: (W1) smooth bump exp(-1/(1-(2w/L)^2)); (W2) the 142
winner g+ = cosh(w/2) + kappa cos(tau_c w) (tau_c from receipt 98,
kappa from m0 kill); (W3) the certified 6-mode minimizer c_min of M5
(receipts 104/123; W_A = qmin ~ 4.8e-13). REGISTERED PREDICTIONS:
(P-152a gate) W1: |W_A - W_B(1000)| within the declared tail budget
(Guinand-Weil consistency; a FAIL localizes normalization error, not
discovery). (P-152b data) W2: top-10 per-zero payments recorded raw
(which gammas the near-radical direction couples to vs tau_c and
2pi/L) - no forced verdict. (P-152c data) W3: partial sums climb
toward qmin; N* = first K within 10% recorded; if 1000 zeros do not
suffice, the shortfall is the datum. (P-152d convention) with the
pole INSIDE side A as +2 M0^2, which bookkeeping balances W1:
W_B alone / W_B + 2M0^2 / W_B - 2M0^2 (adjudicates the W2 Lean
axiom text; differences ~ 2 M0^2 >> tolerances). Per-zero payments
appended flushed+fsynced to _out/152_cells/. dps 30; W1 cross-check
of W_B(100) at dps 40 recorded. Date 2026-07-03.
"""
from sage.all import prime_powers, Integer
import mpmath as mp
import json, os, time

mp.mp.dps = 30
T0 = time.time()
try:
    BASE = os.path.dirname(os.path.abspath(__file__))
except NameError:
    BASE = os.getcwd()
OUTDIR = os.path.join(BASE, "_out")
CELLS = os.path.join(OUTDIR, "152_cells")
os.makedirs(CELLS, exist_ok=True)

checks = {}
data = {}

X = 5
L = mp.log(X)
NZEROS = 1000     # cached
KUSE = 500        # payments: gamma <= ~811 (plain-quad-validated range)
TARCH = mp.mpf(200)

# ---- zeros: compute once, cache to disk ----
zpath = os.path.join(OUTDIR, "152_zeros_cache.json")
if os.path.exists(zpath):
    with open(zpath) as f:
        gammas = [mp.mpf(s) for s in json.load(f)]
    print("zeros: loaded %d from cache (%.0fs)" % (len(gammas),
                                                   time.time() - T0),
          flush=True)
else:
    gammas = []
    for k in range(1, NZEROS + 1):
        gammas.append(mp.im(mp.zetazero(k)))
        if k % 100 == 0:
            with open(zpath + ".tmp", "w") as f:
                json.dump([mp.nstr(g, 25) for g in gammas], f)
                f.flush()
                os.fsync(f.fileno())
            os.replace(zpath + ".tmp", zpath)
            print("  zeros: %d (%.0fs)" % (k, time.time() - T0), flush=True)
    with open(zpath + ".tmp", "w") as f:
        json.dump([mp.nstr(g, 25) for g in gammas], f)
        f.flush()
        os.fsync(f.fileno())
    os.replace(zpath + ".tmp", zpath)
gammas = gammas[:NZEROS]

# ---- window definitions ----
with open(os.path.join(OUTDIR, "98_delta_cell_ghost_kappa.json")) as f:
    r98 = json.load(f)
TAU_C = mp.mpf(repr([r for r in r98['data']['rows'] if r['x'] == 5][0]['tau_c']))
HALF = mp.mpf(1) / 2


def bump(w):
    u = 2 * w / L
    if abs(u) >= 1:
        return mp.mpf(0)
    return mp.e**(-1 / (1 - u * u))


# g+ = R + kappa*Q with kappa from m0 kill (142)
def _m0(f):
    return mp.quad(lambda w: f(w) * mp.e**(-w / 2), [-L / 2, 0, L / 2])


KAPPA = _m0(lambda w: mp.cosh(w / 2)) / _m0(lambda w: mp.cos(TAU_C * w))


def gplus(w):
    if abs(w) > L / 2:
        return mp.mpf(0)
    return mp.cosh(w / 2) + KAPPA * mp.cos(TAU_C * w)


# certified minimizer: 6-mode M5 at sigma = 1/2 (95's machinery, inline)
EVEN6 = [1, 3, 5, 7, 9, 11]


def a_k(k):
    return mp.pi * k / L


def M01(k, c):
    a = a_k(k)
    return mp.sqrt(2 / L) * mp.e**(-c * L / 2) * a * \
        (1 - (-1)**k * mp.e**(c * L)) / (a * a + c * c)


def corr95(i, j, t):
    ai, aj = a_k(i), a_k(j)
    U = L - t
    d, s = ai - aj, ai + aj
    ph = aj * t

    def C(w, phase):
        if abs(w) < mp.mpf('1e-30'):
            return U * mp.cos(phase)
        return (mp.sin(w * U + phase) - mp.sin(phase)) / w
    return (1 / L) * (C(d, -ph) - C(s, ph))


def A_sym95(i, j, u):
    return (corr95(i, j, u) + corr95(j, i, u)) / 2


def arch95(i, j):
    A0 = A_sym95(i, j, mp.mpf(0))

    def f(u):
        K = mp.e**(-u / 2)
        return (mp.e**(-2 * u) * A0 - K * A_sym95(i, j, u)) / (1 - mp.e**(-2 * u))
    core = mp.quad(f, [mp.mpf('1e-10'), L])
    patch = f(mp.mpf('1e-10')) * mp.mpf('1e-10')
    tail = -A0 * mp.log(1 - mp.e**(-2 * L))
    return (-mp.euler - mp.log(mp.pi)) * A0 + 2 * (core + patch) + tail


M5 = mp.zeros(int(6), int(6))
for I in range(6):
    for J in range(6):
        M5[I, J] = M01(EVEN6[I], -HALF) * M01(EVEN6[J], -HALF) * 2
for n in (2, 3, 4):
    ln = mp.log(n)
    lam = mp.log(int(Integer(n).prime_factors()[0]))
    wgt = lam * 2 * mp.mpf(n)**(-HALF)
    for I in range(6):
        for J in range(6):
            M5[I, J] -= wgt * A_sym95(EVEN6[I], EVEN6[J], ln)
for I in range(6):
    for J in range(6):
        M5[I, J] += arch95(EVEN6[I], EVEN6[J])
EV, VV = mp.eigsy(mp.matrix([[M5[i, j] for j in range(6)] for i in range(6)]))
imin = min(range(6), key=lambda i: mp.mpf(EV[i]))
QMIN = mp.mpf(EV[imin])
CMIN = [VV[r, imin] for r in range(6)]


def gmin(w):
    if abs(w) > L / 2:
        return mp.mpf(0)
    return sum(CMIN[i] * mp.sqrt(2 / L) * mp.sin(a_k(EVEN6[i]) * (w + L / 2))
               for i in range(6))


WINDOWS = [("W1_bump", bump, None),
           ("W2_gplus", gplus, mp.mpf('0.1503338')),
           ("W3_minimizer", gmin, QMIN)]


def k_arch(tau):
    return mp.re(mp.psi(0, mp.mpf('0.25') + mp.mpc(0, 1) * tau / 2)) \
        - mp.log(mp.pi)


results = {}
for name, g, anchor in WINDOWS:
    t0 = time.time()

    def ghat(tau):
        # plain quad is accurate for the arch range (tau <= ~200)
        return mp.quad(lambda w: g(w) * mp.cos(tau * w), [-L / 2, 0, L / 2])

    def ghat_osc(tau):
        # one segment per period of cos(tau w); Gauss handles the rest
        nseg = max(2, int(abs(tau) * L / (2 * mp.pi)) + 2)
        pts = [-L / 2 + L * i / nseg for i in range(nseg + 1)]
        return mp.quad(lambda w: g(w) * mp.cos(tau * w), pts)

    M0 = mp.quad(lambda w: g(w) * mp.e**(-w / 2), [-L / 2, 0, L / 2])
    arch = mp.quad(lambda t: ghat(t)**2 * k_arch(t),
                   [0, 5, 20, 60, TARCH]) / mp.pi
    comb = mp.mpf(0)
    for n in (2, 3, 4):
        ln = mp.log(n)
        lam = mp.log(int(Integer(n).prime_factors()[0]))
        Ag = mp.quad(lambda w: g(w) * g(w + ln), [-L / 2, 0, L / 2 - ln])
        comb += lam * 2 * mp.mpf(n)**(-HALF) * Ag
    W_A = 2 * M0**2 + arch - comb
    if name == "W3_minimizer":
        W_A_used = QMIN
    else:
        W_A_used = W_A

    # zero side with flushed incremental cells
    cell = os.path.join(CELLS, name + ".jsonl")
    WB = mp.mpf(0)
    curve = {}
    payments = []
    with open(cell, "w") as f:
        for k, gam in enumerate(gammas[:KUSE], start=1):
            p = 2 * ghat_osc(gam)**2
            WB += p
            payments.append((float(gam), float(p)))
            f.write(json.dumps({"k": k, "gamma": float(gam),
                                "payment": float(p)}) + "\n")
            if k % 10 == 0:
                f.flush()
                os.fsync(f.fileno())
            if k in (10, 50, 100, 250, 500):
                curve[k] = float(WB)
        f.flush()
        os.fsync(f.fileno())
    top10 = sorted(payments, key=lambda t: -t[1])[:10]
    results[name] = {
        "W_A_direct": float(W_A), "W_A_used": float(W_A_used),
        "anchor": float(anchor) if anchor is not None else None,
        "M0": float(M0), "two_M0_sq": float(2 * M0**2),
        "arch": float(arch), "comb": float(comb),
        "W_B_curve": curve, "W_B_final": float(WB),
        "resid_WB": float(W_A_used - WB),
        "resid_WB_plus_pole": float(W_A_used - (WB + 2 * M0**2)),
        "resid_WB_minus_pole": float(W_A_used - (WB - 2 * M0**2)),
        "top10_payments": top10,
        "runtime_s": float(time.time() - t0)}
    print("%s: W_A=%.6e W_B(1000)=%.6e resid=%.2e 2M0^2=%.3e (%.0fs)"
          % (name, float(W_A_used), float(WB),
             results[name]["resid_WB"], float(2 * M0**2),
             time.time() - T0), flush=True)

# dps-40 cross-check: W1's W_B(100)
mp.mp.dps = 40
g = bump


def _osc40(gam):
    nseg = max(2, int(abs(gam) * L / mp.pi) + 1)
    pts = [-L / 2 + L * i / nseg for i in range(nseg + 1)]
    return mp.quad(lambda w: g(w) * mp.cos(gam * w), pts)


wb100 = 2 * sum(_osc40(gam)**2 for gam in gammas[:100])
mp.mp.dps = 30
data['dps40_crosscheck_W1_WB100'] = float(wb100)
data['dps30_W1_WB100'] = results['W1_bump']['W_B_curve'][100]
drift = abs(float(wb100) - results['W1_bump']['W_B_curve'][100])
data['dps_drift'] = drift

r1 = results['W1_bump']
plateau = abs(r1['W_B_curve'][500] - r1['W_B_curve'][250])
checks['P-152a W1 gate: zero side plateaued and matches W_A to 1e-3 rel'] = bool(
    plateau <= abs(r1['W_A_direct']) * mp.mpf('1e-3') and
    abs(r1['resid_WB']) <= abs(r1['W_A_direct']) * mp.mpf('1e-3'))
data['W1_plateau_250_to_500'] = float(plateau)
res3 = {'WB': abs(r1['resid_WB']), 'WB+pole': abs(r1['resid_WB_plus_pole']),
        'WB-pole': abs(r1['resid_WB_minus_pole'])}
data['P152d_convention_residuals_W1'] = res3
data['P152d_winner'] = min(res3, key=res3.get)
r3 = results['W3_minimizer']
nstar = None
for k in (10, 50, 100, 250, 500):
    if abs(r3['W_B_curve'][int(k)] - r3['W_A_used']) <= abs(r3['W_A_used']) * mp.mpf('0.1'):
        nstar = int(k)
        break
data['P152c_Nstar'] = nstar
data['kappa'] = float(KAPPA)
data['tau_c'] = float(TAU_C)
data['qmin'] = float(QMIN)
data['results'] = results
data['runtime_seconds'] = float(time.time() - T0)

print("=" * 78)
nfail = 0
for k, v in checks.items():
    print("  [%s] %s" % ("PASS" if v else "FAIL", k))
    nfail += 0 if v else 1
print("  P-152d residuals (W1):", {k: "%.3e" % v for k, v in res3.items()},
      "winner:", data['P152d_winner'])
print("  W3 N* =", nstar, "  qmin = %.4e  W_B(1000) = %.4e"
      % (float(QMIN), r3['W_B_final']))
print("  dps drift (W1, K=100): %.2e" % drift)
print("  %d/%d checks  (%.0fs)" % (len(checks) - nfail, len(checks),
                                   data['runtime_seconds']))
with open(os.path.join(OUTDIR, "152_zero_side_reconstruction.json"),
          "w") as f:
    json.dump({"checks": {c: bool(v) for c, v in checks.items()},
               "data": data}, f, indent=2, default=float)
    f.flush()
    os.fsync(f.fileno())
print("saved -> _out/152_zero_side_reconstruction.json")
