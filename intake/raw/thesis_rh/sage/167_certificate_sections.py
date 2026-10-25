"""
167_certificate_sections.py
The certificate exhibited numerically at small window sections
(registration in proof.md, 2026-07-04, BEFORE this run): at 6 modes,
x = 5 and x = 12 (the 161/165 pipeline), (i) W's Gram by polarization
of 165's weil_pieces; (ii) eigendecomposition — P-167a: all eigenvalues
>= 0 (tol-scaled); (iii) P-167b: sectors reported raw — per-eigenvector
pieces (pole/near/far/comb) and mirror-mode overlap (data, no
threshold registered).
Run: sage 167_certificate_sections.py   Data only. 2026-07-04.
"""
import numpy as np
import mpmath as mp
import json, os, time

T0 = time.time()
try:
    BASE = os.path.dirname(os.path.abspath(__file__))
except NameError:
    BASE = os.getcwd()
OUTDIR = os.path.join(BASE, "_out")
mp.mp.dps = 30

TAU0 = 6.289835988836902


def digamma_c(z):
    return complex(mp.digamma(z))


def arch_k(tau):
    return (digamma_c(0.25 + 0.5j * tau)).real - float(mp.log(mp.pi))


def smooth_transition(t):
    t = np.clip(t, 0.0, 1.0)
    a = np.exp(-1.0 / np.maximum(t, 1e-300))
    b = np.exp(-1.0 / np.maximum(1.0 - t, 1e-300))
    return a / (a + b)


def contdiff_bump(L, w):
    delta = min(L / 4.0, 0.25)
    aw = np.abs(w)
    inner = L / 2.0 - delta
    t = (L / 2.0 - aw) / delta
    out = np.where(aw <= inner, 1.0, smooth_transition(t))
    return np.where(aw >= L / 2.0, 0.0, out)


def primes_upto(N):
    sieve = np.ones(N + 1, dtype=bool)
    sieve[:2] = False
    for p in range(2, int(N ** 0.5) + 1):
        if sieve[p]:
            sieve[p * p::p] = False
    return np.nonzero(sieve)[0]


def weil_pieces(L, g):
    """weilForm's pieces for window g on [-L/2, L/2], level x = e^L."""
    NW = 4001
    ws = np.linspace(-L / 2.0, L / 2.0, NW)
    gv = g(ws)
    dw = ws[1] - ws[0]
    pole = float(np.trapz(gv * np.exp(-ws / 2.0), dx=dw))

    def ghat(tau):
        return float(np.trapz(gv * np.cos(tau * ws), dx=dw))

    def band(ts):
        vals = np.array([ghat(t) ** 2 * arch_k(t) for t in ts])
        return float(np.trapz(vals, ts))

    near = (1.0 / np.pi) * band(np.linspace(1e-6, TAU0, 400))
    far = (1.0 / np.pi) * band(np.linspace(TAU0, 200.0, 1200))
    comb = 0.0
    x = float(np.exp(L))
    for p in primes_upto(int(x) + 1):
        pk = p
        while pk <= x:
            lam = float(np.log(p))
            ln = float(np.log(pk))
            mask = (ws + ln >= -L / 2.0) & (ws + ln <= L / 2.0)
            if mask.any():
                A = float(np.trapz(gv[mask] * g(ws[mask] + ln), dx=dw))
            else:
                A = 0.0
            comb += lam / np.sqrt(float(pk)) * A
            pk *= p
    W = 2.0 * pole ** 2 + near + far - 2.0 * comb
    return {"pole": pole, "near": near, "far": far, "comb": comb, "W": W}


def make_modes(L):
    """mode 0 = mirror (cosh(w/2) x bump); modes 1..5 = bump x cos(tau_j w)."""
    modes = [lambda w, L=L: np.cosh(w / 2.0) * contdiff_bump(L, w)]
    for j in range(1, 6):
        tau_j = 2.0 * j
        modes.append(lambda w, tau_j=tau_j, L=L:
                     np.cos(tau_j * w) * contdiff_bump(L, w))
    return modes


def combo(modes, v):
    return lambda w: sum(float(v[i]) * modes[i](w) for i in range(len(modes)))


checks = {}
data = {"TAU0": TAU0, "levels": {}}

for x_level in [5.0, 12.0]:
    L = float(np.log(x_level))
    modes = make_modes(L)
    n = len(modes)
    Wcache = {}

    def W_of(v):
        key = tuple(np.round(v, 12))
        if key not in Wcache:
            Wcache[key] = weil_pieces(L, combo(modes, v))["W"]
        return Wcache[key]

    G = np.zeros((n, n))
    for i in range(n):
        for j in range(i, n):
            ei = np.eye(n)[i]
            ej = np.eye(n)[j]
            G[i, j] = 0.25 * (W_of(ei + ej) - W_of(ei - ej))
            G[j, i] = G[i, j]
    evals, evecs = np.linalg.eigh(G)
    scale = float(np.max(np.abs(G)))
    lvl = {"L": L, "x": x_level, "gram": G.tolist(),
           "eigenvalues": evals.tolist(), "scale": scale, "sectors": []}
    mirror_v = np.eye(n)[0]
    for k in range(n):
        v = evecs[:, k]
        pieces = weil_pieces(L, combo(modes, v))
        gnorm = float(np.sqrt(np.dot(v, G @ v))) if np.dot(v, G @ v) > 0 else 0.0
        lvl["sectors"].append({
            "eigenvalue": float(evals[k]),
            "coeffs": v.tolist(),
            "pieces": pieces,
            "mirror_coeff": float(v[0]),
            "near_over_far": (pieces["near"] / pieces["far"]
                               if pieces["far"] != 0 else None),
            "gram_norm": gnorm})
    data["levels"]["%g" % x_level] = lvl
    print("  x=%g: eigenvalues %s" % (x_level,
          ["%.4e" % e for e in evals]), flush=True)

min_eig = min(min(lv["eigenvalues"]) for lv in data["levels"].values())
max_scale = max(lv["scale"] for lv in data["levels"].values())
checks["P-167a all Gram eigenvalues >= -1e-8*scale"] = \
    bool(min_eig >= -1e-8 * max_scale)
checks["P-167b sectors reported raw (data present)"] = \
    bool(all(len(lv["sectors"]) == 6 for lv in data["levels"].values()))
data["runtime_seconds"] = float(time.time() - T0)

print("=" * 70)
nfail = 0
for kk, val in checks.items():
    print("  [%s] %s" % ("PASS" if val else "FAIL", kk))
    nfail += 0 if val else 1
print("  %d/%d checks  (%.0fs)" % (len(checks) - nfail, len(checks),
                                   data["runtime_seconds"]))
os.makedirs(OUTDIR, exist_ok=True)
with open(os.path.join(OUTDIR, "167_certificate_sections.json"), "w") as f:
    json.dump({"checks": checks, "data": data,
               "all_pass": bool(all(checks.values()))}, f, indent=2,
              default=float)
    f.flush()
    os.fsync(f.fileno())
print("saved -> _out/167_certificate_sections.json")
