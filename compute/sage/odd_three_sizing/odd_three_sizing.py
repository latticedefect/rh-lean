"""odd_three_sizing: does the level-2 odd-sector method (RH.DoorH3.oddBound_two) reach level 3, and with how many modes?
Proposal: compute/receipts/2026-11-16_odd_three_sizing/proposal.md (registered before the run, commit a6030543; addendum A ad9e9bd9).
Usage: sage -python odd_three_sizing.py <outdir> [--smoke]

Objects (the proposal's): for level x, L = log x, k >= 1,
  d_k = c_L + W_k/2 + p_k - sum_{2 <= n < x} Lambda(n) n^(-1/2) cos(pi k log n / L),
  c_L = (k(0) + int_L^inf w)/2, w(y) = 2 e^(-y/2)/(1 - e^(-2y)), W_k = Cin(pi k) + A0 - C_k,
  A0 = int_0^L (w - 1/y), C_k = int_0^L (w - 1/y) cos(pi k y/L), p_k = 4 sinh(L/2)(-1)^k/(1 + 4(pi k/L)^2).
The level-2 method at cutoff K: beta(K) = 2(delta_t - lam'), delta_t = inf_{k>=K} d_k, m_k = delta_t - d_k (k < K),
lam' = lam_max(G^1/2 diag(m) G^1/2), G = I/2 + B/pi (DoorH3's gram). Variant: beta'(K) = delta_o + delta_e - 2 lam''.
mu_odd: least value of R(h) = (2/L) sum d_k a_k^2 / int h^2 in the basis sqrt(2/L) cos((2j-1) pi y/L)."""
import sys, os, json, math, time
import numpy as np
import mpmath as mp
from scipy.fft import dct
from scipy.special import sici

OUT = sys.argv[1]
SMOKE = "--smoke" in sys.argv
os.makedirs(OUT, exist_ok=True)
T0 = time.time()
LOG = open(os.path.join(OUT, "log.txt"), "w")
def say(*a):
    s = " ".join(str(t) for t in a); print(s, flush=True); LOG.write(s + "\n"); LOG.flush()

LEVELS = [2.0, 2.25, 2.5, 2.75, 3.0]
NGRID = 2 ** (16 if SMOKE else 21)        # DCT-I points on [0, L]
KD = 2000 if SMOKE else 10 ** 5           # d_k by the DCT for k <= KD
KMAX = 60 if SMOKE else 200               # cutoffs K = 2 .. KMAX
JS = (40, 60) if SMOKE else (400, 500, 600)              # addendum A.3
MSIN = 2 * 10 ** 5 if SMOKE else 4 * 10 ** 6
CHUNK = 40000
GAMMA = float(np.euler_gamma)
mp.mp.dps = 30

def vonmangoldt(n):
    for p in range(2, n + 1):
        if n % p == 0:
            m = n
            while m % p == 0: m //= p
            return math.log(p) if m == 1 else 0.0
    return 0.0

# ---------------------------------------------------------------- the pieces of d_k
K0 = -GAMMA - math.pi / 2 - 3 * math.log(2) - math.log(math.pi)          # Re psi(1/4) - log pi
K0_MP = float(mp.re(mp.digamma(mp.mpf(1) / 4)) - mp.log(mp.pi))

def g_np(y):
    """w(y) - 1/y, by its Taylor series below 1e-2 (1/(2 sinh(y/2)) - 1/y + 1/(2 cosh(y/2)))."""
    y = np.asarray(y, dtype=float); out = np.empty_like(y)
    s = y < 1e-2; t = y[s]
    out[s] = 0.5 - t / 24 - t ** 2 / 16 + 7 * t ** 3 / 5760 + 5 * t ** 4 / 768
    u = y[~s]
    out[~s] = 2 * np.exp(-u / 2) / (-np.expm1(-2 * u)) - 1 / u
    return out

def g_mp(y):
    y = mp.mpf(y)
    if y == 0: return mp.mpf(1) / 2
    return 2 * mp.exp(-y / 2) / (1 - mp.exp(-2 * y)) - 1 / y

def w_mp(y):
    y = mp.mpf(y)
    return 2 * mp.exp(-y / 2) / (1 - mp.exp(-2 * y))

def int_tail_w(L):
    s = 0.0; j = 0
    while True:
        t = 2 * math.exp(-(2 * j + 0.5) * L) / (2 * j + 0.5)
        s += t; j += 1
        if t < 1e-20: return s

def cin(z):
    si, ci = sici(z)
    return GAMMA + np.log(z) - ci

class Level:
    def __init__(self, x):
        self.x = x; L = self.L = math.log(x)
        self.cL = (K0 + int_tail_w(L)) / 2
        self.A0 = float(mp.quad(g_mp, [0, L]))
        self.gp0 = -1.0 / 24
        self.gpL = float(mp.diff(g_mp, L))
        self.intabs_g2 = float(mp.quad(lambda y: abs(mp.diff(g_mp, y, 2)), [0, L / 4, L / 2, L]))
        self.primes = [(n, vonmangoldt(n)) for n in range(2, int(math.ceil(x))) if n < x and vonmangoldt(n) > 0]
        # C_k by DCT-I with the trapezoid's endpoint correction
        N = NGRID; h = L / N
        f = g_np(np.arange(N + 1) * h); f[0] = 0.5
        yk = dct(f, type=1)
        k = np.arange(KD + 1)
        sign = np.where(k % 2 == 0, 1.0, -1.0)
        self.C = (h / 2) * yk[:KD + 1] - (h ** 2 / 12) * (self.gpL * sign - self.gp0)
        self.d = self.dk(np.arange(1, KD + 1), self.C[1:])            # d[0] is d_1
    def comb(self, k):
        k = np.asarray(k, dtype=float); s = np.zeros_like(k)
        for n, lam in self.primes:
            s += lam / math.sqrt(n) * np.cos(math.pi * k * math.log(n) / self.L)
        return s
    def pk(self, k):
        k = np.asarray(k, dtype=float)
        return 4 * math.sinh(self.L / 2) * np.where(k % 2 == 0, 1.0, -1.0) / (1 + 4 * (math.pi * k / self.L) ** 2)
    def dk(self, k, C):
        k = np.asarray(k, dtype=float)
        return self.cL + (cin(math.pi * k) + self.A0 - C) / 2 + self.pk(k) - self.comb(k)
    def C_lead(self, k):
        """C_k for large k: the two boundary terms of two integrations by parts (error O(1/k^4))."""
        k = np.asarray(k, dtype=float); om = math.pi * k / self.L
        return (self.gpL * np.where(k % 2 == 0, 1.0, -1.0) - self.gp0) / om ** 2
    def envelope(self, k):
        """a lower bound of d_k for every k' >= k (each term is monotone in k)"""
        om = math.pi * k / self.L
        cb = (abs(self.gp0) + abs(self.gpL) + self.intabs_g2) / om ** 2
        amp = sum(lam / math.sqrt(n) for n, lam in self.primes)
        return self.cL + (cin(math.pi * k) + self.A0 - cb) / 2 - 4 * math.sinh(self.L / 2) / (1 + 4 * om ** 2) - amp

def gram(n):
    G = 0.5 * np.eye(n)
    for a in range(1, n + 1):
        for b in range(1, n + 1):
            if (a + b) % 2 == 1:
                G[a - 1, b - 1] = (2 * b / (b * b - a * a) if a % 2 == 1 else 2 * a / (a * a - b * b)) / math.pi
    return G

GFULL = gram(KMAX)
def lam_max(m):
    n = len(m); G = GFULL[:n, :n]
    s, U = np.linalg.eigh(G)
    Gh = (U * np.sqrt(np.clip(s, 0, None))) @ U.T                  # G is a Gram matrix: its tiny eigenvalues are clipped at 0
    # sup_h a.diag(m)a / (L int h^2): functions with no low-mode component exist, so it is never below 0 (addendum A.2)
    return max(float(np.linalg.eigvalsh(Gh @ np.diag(m) @ Gh).max()), 0.0), float(s.max())

def bounds(lv):
    d = lv.d; out = []
    suf = np.minimum.accumulate(d[::-1])[::-1]                       # suf[i] = min_{k >= i+1} d_k (to KD)
    odd = d.copy(); odd[1::2] = np.inf; eve = d.copy(); eve[0::2] = np.inf
    sufo = np.minimum.accumulate(odd[::-1])[::-1]; sufe = np.minimum.accumulate(eve[::-1])[::-1]
    for K in range(2, KMAX + 1):
        dt = float(suf[K - 1]); argk = int(np.argmin(d[K - 1:]) + K)
        lp, gmax = lam_max(dt - d[:K - 1])
        do, de = float(sufo[K - 1]), float(sufe[K - 1])
        par = np.array([do if k % 2 == 1 else de for k in range(1, K)])
        lpp, _ = lam_max(par - d[:K - 1])
        out.append({"K": K, "delta_t": dt, "argmin_k": argk, "lam1": lp, "beta": 2 * (dt - lp),
                    "delta_o": do, "delta_e": de, "lam2": lpp, "beta_par": do + de - 2 * lpp, "gram_max": gmax})
    return out

def mu_odd(lv):
    """lam_min of diag(d_{2j-1}) + sum_m d_{2m} s_m s_m^T, s_m[j] = (8m/pi)/(4m^2 - (2j-1)^2), j <= max(JS)."""
    J = max(JS); jj = 2 * np.arange(1, J + 1) - 1.0
    Q = np.diag(lv.d[(2 * np.arange(1, J + 1) - 1) - 1])
    F = np.zeros((J, J))                                              # the frame check: sum s s^T -> I
    for a in range(1, MSIN + 1, CHUNK):
        m = np.arange(a, min(a + CHUNK, MSIN + 1), dtype=float)
        k = 2 * m
        C = np.where(k <= KD, lv.C[np.minimum(k, KD).astype(int)], lv.C_lead(k))
        dm = lv.dk(k, C)
        S = (8 * m[:, None] / math.pi) / (4 * m[:, None] ** 2 - jj[None, :] ** 2)
        Q += (S * dm[:, None]).T @ S
        F += S.T @ S
    M = float(MSIN)
    a1 = lv.cL + (GAMMA + math.log(2 * math.pi) + lv.A0) / 2
    tail_d = (4 / math.pi ** 2) * ((a1 + 0.5 * math.log(M)) / M + 1 / (2 * M) - (a1 + 0.5 * math.log(M)) / (2 * M ** 2))
    tail_1 = (4 / math.pi ** 2) * (1 / M - 1 / (2 * M ** 2))
    Q += tail_d; F += tail_1
    res = {}
    for Jn in JS:
        res[str(Jn)] = float(np.linalg.eigvalsh(Q[:Jn, :Jn]).min())
    res["frame_dev"] = float(np.abs(F - np.eye(J)).max())
    return res

def W_mp(lv, k):
    L = lv.L
    f = lambda y: w_mp(y) * (1 - mp.cos(mp.pi * k * y / L))
    return float(mp.quad(f, mp.linspace(0, L, 2 * k + 2)))

def recorded():
    """door_ground_states' rung-1 odd least values (J = 80 where present, else J = 64)."""
    base = "compute/receipts/2026-11-12_door_ground_states/data/"
    rec = {}
    for name in ("ladder.jsonl", "conv.jsonl"):
        for l in open(base + name):
            r = json.loads(l)
            if r.get("rung") != 1: continue
            x = float(r["x"])
            if any(abs(x - X) < 1e-9 for X in LEVELS):
                if str(x) not in rec or r["J"] > rec[str(x)][1]:
                    rec[str(x)] = (float(r["odd"]["mu"][0]), r["J"])
    return rec

def cert_rationals():
    from fractions import Fraction as Fr
    txt = open("intake/raw/plans_2026-11-12/door_h3_level_two/cert_data.txt").read().split("\n")
    dl = {}
    for t in txt:
        if t.startswith("-- k="):
            parts = t.split(); k = int(parts[1][2:-1]); dl[k] = float(Fr(parts[7]))
    dt = float(Fr(txt[0].split("dt = ")[1].split(",")[0]))
    return dl, dt

# ---------------------------------------------------------------- run
say(f"odd_three_sizing {'SMOKE ' if SMOKE else ''}start; NGRID {NGRID}, KD {KD}, KMAX {KMAX}, JS {JS}, MSIN {MSIN}")
say(f"k(0) closed {K0:.15f}, mpmath {K0_MP:.15f}")
REC = recorded()
R = {"params": {"NGRID": NGRID, "KD": KD, "KMAX": KMAX, "JS": JS, "MSIN": MSIN, "levels": LEVELS}, "levels": {}}
LV = {}
for x in LEVELS:
    t1 = time.time()
    lv = LV[x] = Level(x)
    b = bounds(lv)
    mu = mu_odd(lv)
    c2 = [abs(W_mp(lv, k) - (float(cin(math.pi * k)) + lv.A0 - float(lv.C[k]))) for k in range(1, 41)] if not SMOKE else \
         [abs(W_mp(lv, k) - (float(cin(math.pi * k)) + lv.A0 - float(lv.C[k]))) for k in (1, 7, 20)]
    env = lv.envelope(KD)
    K0s = next((r["K"] for r in b if r["beta"] > 0), None)
    K0p = next((r["K"] for r in b if r["beta_par"] > 0), None)
    R["levels"][str(x)] = {"L": lv.L, "cL": lv.cL, "A0": lv.A0, "gpL": lv.gpL, "intabs_g2": lv.intabs_g2,
                           "primes": lv.primes, "d_first": [float(t) for t in lv.d[:400]], "bounds": b, "mu_odd": mu,
                           "C2_max": max(c2), "envelope_KD": env, "K0_beta": K0s, "K0_beta_par": K0p,
                           "recorded_odd": REC.get(str(x))}
    best = max(b, key=lambda r: r["beta"])
    say(f"x={x}: mu_odd {mu}  recorded {REC.get(str(x))}  K0(beta) {K0s}  K0(beta') {K0p}  "
        f"beta(KMAX) {b[-1]['beta']:.6e}  beta'(KMAX) {b[-1]['beta_par']:.6e}  C2 {max(c2):.1e}  env(KD) {env:.3f}  "
        f"{time.time() - t1:.0f}s")
    for r in b:
        if r["K"] in (2, 3, 4, 5, 6, 7, 8, 10, 12, 15, 20, 25, 30, 40, 50, 60, 80, 100, 120, 150, 200):
            say(f"   K={r['K']:3d} delta_t {r['delta_t']:.6f} (k={r['argmin_k']}) lam' {r['lam1']:.6f} beta {r['beta']:+.6e} | "
                f"delta_o {r['delta_o']:.6f} delta_e {r['delta_e']:.6f} lam'' {r['lam2']:.6f} beta' {r['beta_par']:+.6e}")

# ---------------------------------------------------------------- controls
L2, L3 = R["levels"]["2.0"], R["levels"]["3.0"]
b2 = {r["K"]: r for r in L2["bounds"]}
dl, dtq = cert_rationals()
d2 = L2["d_first"]
C1 = (abs(b2[6]["beta"] - 0.0568) <= 2e-4                       # addendum A.1: five low modes and b2[7]["beta"] >= 0.0488544
      and all(dl[k] <= d2[k - 1] for k in dl) and dtq <= b2[7]["delta_t"])
C2 = all(R["levels"][k]["C2_max"] <= 1e-12 for k in R["levels"])
mu2 = {J: L2["mu_odd"][str(J)] for J in JS}; mu3 = {J: L3["mu_odd"][str(J)] for J in JS}
Jb, Jp = JS[-1], JS[-2]
C3 = (abs(mu2[Jb] / 0.0731039 - 1) <= 1e-4 and abs(mu2[Jp] / mu2[Jb] - 1) <= 1e-4
      and abs(mu3[Jb] / 1.4928e-5 - 1) <= 1e-2 and abs(mu3[Jp] / mu3[Jb] - 1) <= 1e-2)
C4 = all(r["beta"] <= R["levels"][k]["mu_odd"][str(Jb)] * (1 + 1e-9) + 1e-12 and
         r["beta_par"] <= R["levels"][k]["mu_odd"][str(Jb)] * (1 + 1e-9) + 1e-12
         for k in R["levels"] for r in R["levels"][k]["bounds"])
C5 = all(r["argmin_k"] < KD and R["levels"][k]["envelope_KD"] > r["delta_t"]
         for k in R["levels"] for r in R["levels"][k]["bounds"])
ctrl = {"C1_level_two": C1, "C2_Wk": C2, "C3_truth": C3, "C4_below_truth": C4, "C5_tail": C5}
ctrl_vals = {"C1": {"beta6": b2[6]["beta"], "beta7": b2[7]["beta"], "cert_delta": dl, "cert_dt": dtq,
                    "d_1_6": d2[:6], "inf_d_ge7": b2[7]["delta_t"]},
             "C2": {k: R["levels"][k]["C2_max"] for k in R["levels"]},
             "C3": {"x2": mu2, "x3": mu3, "frame_dev": {k: R["levels"][k]["mu_odd"]["frame_dev"] for k in R["levels"]}},
             "C5": {k: R["levels"][k]["envelope_KD"] for k in R["levels"]}}
R["controls"] = ctrl; R["control_values"] = ctrl_vals
say("controls", ctrl); say("control values", json.dumps(ctrl_vals, default=str)[:2000])

# ---------------------------------------------------------------- verdict and sizes
b3 = L3["bounds"]
first = next((r for r in b3 if r["beta"] > 0 or r["beta_par"] > 0), None)
if not all(ctrl.values()): V = "inconclusive (a control failed)"
elif first is not None and first["K"] <= 30: V = "positive"
elif first is None: V = "negative"
else: V = "inconclusive (first K between 31 and 200)"
R["verdict"] = V
sizes = []
if first is not None:
    lv3 = LV[3.0]
    amp = sum(lam / math.sqrt(n) for n, lam in lv3.primes)
    kk = np.arange(1, KD + 1)
    e_amp = lv3.cL + (cin(math.pi * kk) + lv3.A0 - lv3.C[1:]) / 2 - np.abs(lv3.pk(kk)) - amp   # the prime term by its amplitude
    for K in (first["K"], first["K"] + 5, first["K"] + 10):
        r = next((q for q in b3 if q["K"] == K), None)
        if r is None: continue
        par = r["beta_par"] > r["beta"]
        marg = (r["beta_par"] if par else r["beta"]) / 2
        dt = min(r["delta_o"], r["delta_e"]) if par else r["delta_t"]
        bad = np.nonzero(e_amp[K - 1:] < dt)[0]
        ktail = int(K + bad[-1] + 1) if len(bad) else K                 # e_amp >= dt for every k in [ktail, KD]
        gmax = r["gram_max"]
        digits = math.ceil(math.log10((2 + gmax) / marg)) if marg > 0 else None
        sizes.append({"K": K, "low_modes": K - 1, "uses_parity_tails": par, "margin": marg, "K_tail": ktail, "digits": digits})
R["sizes"] = sizes
say("VERDICT", V); say("sizes", sizes)
json.dump(R, open(os.path.join(OUT, "results.json"), "w"), default=str, indent=1)

# ---------------------------------------------------------------- RESULTS.md
lines = ["# odd_three_sizing — results (2026-11-16)", "", f"VERDICT: {V}", "",
         "Controls: " + ", ".join(f"{k} {'PASS' if v else 'FAIL'}" for k, v in ctrl.items()), ""]
lines += ["## The odd sector's least value (`μ_odd`) and the method's first positive cutoff", "",
          "| x | μ_odd (J = " + ", ".join(str(J) for J in JS) + ") | recorded (door_ground_states, J) | first K with β > 0 | first K with β′ > 0 | β(200) | β′(200) |",
          "|---|---|---|---|---|---|---|"]
for k in R["levels"]:
    q = R["levels"][k]
    lines.append(f"| {k} | " + ", ".join(f"{q['mu_odd'][str(J)]:.6e}" for J in JS) + f" | {q['recorded_odd']} | {q['K0_beta']} | "
                 f"{q['K0_beta_par']} | {q['bounds'][-1]['beta']:.4e} | {q['bounds'][-1]['beta_par']:.4e} |")
lines += ["", "## β(K) and β′(K) at x = 3", "", "| K | δ_t (at k) | λ′ | β | δ_o | δ_e | λ″ | β′ |", "|---|---|---|---|---|---|---|---|"]
for r in b3:
    if r["K"] in (2, 3, 4, 5, 6, 7, 8, 10, 12, 15, 20, 25, 30, 40, 50, 60, 80, 100, 120, 150, 200):
        lines.append(f"| {r['K']} | {r['delta_t']:.6f} ({r['argmin_k']}) | {r['lam1']:.6f} | {r['beta']:+.4e} | {r['delta_o']:.6f} | "
                     f"{r['delta_e']:.6f} | {r['lam2']:.6f} | {r['beta_par']:+.4e} |")
lines += ["", "## Sizes at the first positive cutoff", ""]
lines += ["none: no cutoff K ≤ 200 gives a positive bound at x = 3"] if not sizes else \
         ["| K | low modes | parity tails | margin (δ − λ) | K_tail | digits |", "|---|---|---|---|---|---|"] + \
         [f"| {s['K']} | {s['low_modes']} | {s['uses_parity_tails']} | {s['margin']:.3e} | {s['K_tail']} | {s['digits']} |" for s in sizes]
lines += ["", "## Control values", "", "```", json.dumps(ctrl_vals, default=str, indent=1), "```", "",
          f"Wall time {time.time() - T0:.0f} s."]
open(os.path.join(OUT, "RESULTS.md"), "w").write("\n".join(lines) + "\n")
say(f"done {time.time() - T0:.0f}s")
