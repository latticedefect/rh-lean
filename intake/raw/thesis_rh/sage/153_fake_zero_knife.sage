"""
153_fake_zero_knife.sage
The knife measured from the zero side: displace ONE conjugate zero
pair {1/2 +- i gamma_j} to {beta +- i gamma_j} (beta != 1/2) in the
zero-side sum and record the response of the reconstructed Weil form.
Payment of a displaced pair (real window g): 2 Re[(mellinWindow g
(beta + i gamma_j))^2] where mellinWindow g rho = int g(w)
e^{(rho-1/2)w} dw (the PROVED square's root, ExplicitFormulaWindows);
at beta = 1/2 this reduces continuously to the on-line payment
2 ghat(gamma_j)^2. Convention stated: PAIR displacement (the
functional's response probe); the FE-mirror quartet variant is
recorded as a secondary column (payment 4 Re[mw^2], reflection-equal
by the proved identity). Windows from 152: bump, g+ (142 winner),
certified 6-mode minimizer. Zeros from the 152 cache. W baselines
from receipt 152. REGISTERED PREDICTIONS: (P-153a, the knife) for
the certified minimizer, some tested displacement beta in {0.45,
0.40, 0.30} at some j in 1..10 drives W' < 0 — the certified minimum
detects any off-line zero; NOT forced (payments could grow instead)
— a fail is a registered negative against the knife reading.
(P-153b data) the response profile DeltaW(j, beta) for all three
windows, raw. (P-153c gate) DeltaW even under beta -> 1-beta (forced
by the proved reflection — consistency gate only). (P-153d data) the
minimal |beta - 1/2| driving W' < 0 for the minimizer, per j — the
measured thickness of the critical line at x = 5. Conventions:
boundary casts everywhere, per-stage receipt saves, DRYRUN=1 env
runs j in {1,2}, beta in {0.45} only. dps 30. Date 2026-07-03.
"""
from sage.all import Integer, prime_factors
import mpmath as mp
import json, os, time

mp.mp.dps = 30
T0 = time.time()
DRY = os.environ.get("DRYRUN", "0") == "1"
try:
    BASE = os.path.dirname(os.path.abspath(__file__))
except NameError:
    BASE = os.getcwd()
OUTDIR = os.path.join(BASE, "_out")

checks = {}
data = {"dry_run": bool(DRY)}

X = 5
L = mp.log(X)

# ---- zeros from 152's cache ----
with open(os.path.join(OUTDIR, "152_zeros_cache.json")) as f:
    gammas = [mp.mpf(s) for s in json.load(f)]

# ---- baselines from receipt 152 ----
with open(os.path.join(OUTDIR, "152_zero_side_reconstruction.json")) as f:
    r152 = json.load(f)["data"]["results"]
W_BASE = {"W1_bump": mp.mpf(repr(r152["W1_bump"]["W_A_used"])),
          "W2_gplus": mp.mpf(repr(r152["W2_gplus"]["W_A_used"])),
          "W3_minimizer": mp.mpf(repr(r152["W3_minimizer"]["W_A_used"]))}

# ---- windows (identical construction to 152) ----
with open(os.path.join(OUTDIR, "98_delta_cell_ghost_kappa.json")) as f:
    r98 = json.load(f)
TAU_C = mp.mpf(repr([r for r in r98['data']['rows'] if r['x'] == 5][0]['tau_c']))
HALF = mp.mpf(1) / 2


def bump(w):
    u = 2 * w / L
    if abs(u) >= 1:
        return mp.mpf(0)
    return mp.e**(-1 / (1 - u * u))


def _m0(f):
    return mp.quad(lambda w: f(w) * mp.e**(-w / 2), [-L / 2, 0, L / 2])


KAPPA = _m0(lambda w: mp.cosh(w / 2)) / _m0(lambda w: mp.cos(TAU_C * w))


def gplus(w):
    if abs(w) > L / 2:
        return mp.mpf(0)
    return mp.cosh(w / 2) + KAPPA * mp.cos(TAU_C * w)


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
for I in range(int(6)):
    for J in range(int(6)):
        M5[I, J] = M01(EVEN6[I], -HALF) * M01(EVEN6[J], -HALF) * 2
for n in (2, 3, 4):
    n = int(n)
    ln = mp.log(n)
    lam = mp.log(int(prime_factors(n)[0]))
    wgt = lam * 2 * mp.mpf(n)**(-HALF)
    for I in range(int(6)):
        for J in range(int(6)):
            M5[I, J] -= wgt * A_sym95(EVEN6[I], EVEN6[J], ln)
for I in range(int(6)):
    for J in range(int(6)):
        M5[I, J] += arch95(EVEN6[I], EVEN6[J])
EV, VV = mp.eigsy(mp.matrix([[M5[i, j] for j in range(int(6))]
                             for i in range(int(6))]))
imin = min(range(int(6)), key=lambda i: mp.mpf(EV[i]))
CMIN = [VV[r, imin] for r in range(int(6))]


def gmin(w):
    if abs(w) > L / 2:
        return mp.mpf(0)
    return sum(CMIN[i] * mp.sqrt(2 / L) * mp.sin(a_k(EVEN6[i]) * (w + L / 2))
               for i in range(int(6)))


WINDOWS = [("W1_bump", bump), ("W2_gplus", gplus), ("W3_minimizer", gmin)]

JS = [1, 2] if DRY else list(range(1, 11))
BETAS = [mp.mpf('0.45')] if DRY else [mp.mpf('0.45'), mp.mpf('0.40'),
                                      mp.mpf('0.30')]


def mellin_window(g, rho, gam):
    # int g(w) e^{(rho-1/2) w} dw, subdivided against the oscillation
    nseg = max(2, int(abs(gam) * L / (2 * mp.pi)) + 2)
    pts = [-L / 2 + L * i / nseg for i in range(int(nseg) + 1)]
    c = rho - HALF
    return mp.quad(lambda w: g(w) * mp.e**(c * w), pts)


def onl_payment(g, gam):
    return 2 * mellin_window(g, HALF + mp.mpc(0, 1) * gam, gam)**2


stage_path = os.path.join(OUTDIR, "153_stage.json")
table = {}
for name, g in WINDOWS:
    rows = []
    for j in JS:
        gam = gammas[int(j) - 1]
        p_on = mp.re(onl_payment(g, gam))
        for beta in BETAS:
            rho = beta + mp.mpc(0, 1) * gam
            mw = mellin_window(g, rho, gam)
            p_pair = 2 * mp.re(mw**2)
            p_quartet = 4 * mp.re(mw**2)
            dW_pair = p_pair - p_on
            Wp = W_BASE[name] + dW_pair
            rows.append({"j": int(j), "gamma": float(gam),
                         "beta": float(beta),
                         "payment_online": float(p_on),
                         "payment_pair": float(p_pair),
                         "payment_quartet": float(p_quartet),
                         "delta_W_pair": float(dW_pair),
                         "W_perturbed": float(Wp),
                         "W_neg": bool(Wp < 0)})
        # reflection gate at one (j, beta): beta -> 1 - beta
        b = BETAS[0]
        mw_r = mellin_window(g, (1 - b) + mp.mpc(0, 1) * gam, gam)
        rows.append({"j": int(j), "reflection_gate_dev": float(
            abs(2 * mp.re(mw_r**2)
                - 2 * mp.re(mellin_window(g, b + mp.mpc(0, 1) * gam,
                                          gam)**2)))})
    table[name] = rows
    with open(stage_path + ".tmp", "w") as f:
        json.dump(table, f, indent=1, default=float)
        f.flush()
        os.fsync(f.fileno())
    os.replace(stage_path + ".tmp", stage_path)
    print("%s done (%.0fs)" % (name, time.time() - T0), flush=True)

# checks
r3 = [r for r in table["W3_minimizer"] if "beta" in r]
checks['P-153a knife: some displacement drives the minimizer W below 0'] = \
    bool(any(r["W_neg"] for r in r3))
refl_devs = [r["reflection_gate_dev"] for rows in table.values()
             for r in rows if "reflection_gate_dev" in r]
checks['P-153c reflection gate: beta <-> 1-beta payments equal (< 1e-20)'] = \
    bool(max(refl_devs) < 1e-20)

# P-153d: minimal displacement per j (from the tested grid)
thickness = {}
for j in JS:
    hits = [r for r in r3 if r["j"] == int(j) and r["W_neg"]]
    if hits:
        thickness[int(j)] = float(min(abs(r["beta"] - 0.5) for r in hits))
data['P153d_min_displacement_grid'] = thickness
data['betas'] = [float(b) for b in BETAS]
data['js'] = [int(j) for j in JS]
data['table'] = table
data['runtime_seconds'] = float(time.time() - T0)

print("=" * 78)
nfail = 0
for k, v in checks.items():
    print("  [%s] %s" % ("PASS" if v else "FAIL", k))
    nfail += 0 if v else 1
neg3 = [(r["j"], r["beta"], "%.3e" % r["W_perturbed"])
        for r in r3 if r["W_neg"]]
print("  minimizer negatives (j, beta, W'):", neg3[:12])
print("  %d/%d checks  (%.0fs)" % (len(checks) - nfail, len(checks),
                                   data['runtime_seconds']))
with open(os.path.join(OUTDIR, "153_fake_zero_knife.json"), "w") as f:
    json.dump({"checks": {c: bool(v) for c, v in checks.items()},
               "data": data}, f, indent=2, default=float)
    f.flush()
    os.fsync(f.fileno())
print("saved -> _out/153_fake_zero_knife.json")
