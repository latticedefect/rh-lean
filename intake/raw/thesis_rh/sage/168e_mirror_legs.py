"""
168e_mirror_legs.py
Bench 168e (registration in proof.md 2026-07-04, BEFORE this run; the
capstone-architecture instrument, replacing raw-m_x): on the axis at
x = 5, 12, (i) the two legs of the collapsed form measured separately —
k(tau) (the arch/Gamma leg) and 2*D_x(tau) (the prime leg,
D_x = sum Lambda(n) n^{-1/2} cos(tau log n)) — signs raw over tau in
(0, 50]; (ii) their ratio against the balance constant
2 + gamma - ln(4 pi); (iii) the seam split at tau0: per-regime mins/
maxes/crossings. Data only. 2026-07-04.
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
BALANCE = float(2 + mp.euler - mp.log(4 * mp.pi))


def arch_k(tau):
    return float((mp.digamma(mp.mpc(0.25, 0.5 * tau))).real - mp.log(mp.pi))


def primes_upto(N):
    sieve = np.ones(N + 1, dtype=bool)
    sieve[:2] = False
    for p in range(2, int(N ** 0.5) + 1):
        if sieve[p]:
            sieve[p * p::p] = False
    return np.nonzero(sieve)[0]


taus = np.linspace(0.02, 50.0, 5000)
kv = np.array([arch_k(t) for t in taus])

data = {"TAU0": TAU0, "balance_constant": BALANCE, "tau_grid": [0.02, 50.0, 5000],
        "levels": {}}
for x_level in [5.0, 12.0]:
    pps = []
    for p in primes_upto(int(x_level) + 1):
        pk = p
        while pk <= x_level:
            pps.append((pk, float(np.log(p))))
            pk *= p
    Dx = np.zeros_like(taus)
    for (pk, lam) in pps:
        Dx += lam / np.sqrt(float(pk)) * np.cos(taus * np.log(pk))
    two_Dx = 2.0 * Dx
    m_x = kv - two_Dx
    near = taus <= TAU0
    far = taus > TAU0
    # sign structure, raw
    def sign_stats(v, mask):
        vv = v[mask]
        crossings = int(np.sum(np.abs(np.diff(np.sign(vv))) > 0))
        return {"min": float(vv.min()), "max": float(vv.max()),
                "frac_negative": float(np.mean(vv < 0)), "crossings": crossings}
    lvl = {
        "x": x_level,
        "prime_powers": [pp[0] for pp in pps],
        "Dx_at_0": float(2.0 * sum(l / np.sqrt(float(pk)) for pk, l in pps)),
        "k_near": sign_stats(kv, near), "k_far": sign_stats(kv, far),
        "twoDx_near": sign_stats(two_Dx, near), "twoDx_far": sign_stats(two_Dx, far),
        "mx_near": sign_stats(m_x, near), "mx_far": sign_stats(m_x, far),
        "mx_global_min": float(m_x.min()),
        "mx_global_min_tau": float(taus[np.argmin(m_x)]),
        "mx_last_negative_tau": (float(taus[m_x < 0][-1]) if np.any(m_x < 0) else None),
        # the ratio leg (where two_Dx != 0 meaningfully): k / (2Dx)
        "ratio_at_seam": float(kv[np.argmin(np.abs(taus - TAU0))] /
                                two_Dx[np.argmin(np.abs(taus - TAU0))]),
        # m_x against the balance constant at large tau: (m_x - k) -> 0? report tail means
        "mx_far_tail_mean_last_decade": float(np.mean(m_x[taus > 40.0])),
        "k_far_tail_mean_last_decade": float(np.mean(kv[taus > 40.0])),
        "twoDx_far_tail_mean_last_decade": float(np.mean(two_Dx[taus > 40.0])),
    }
    data["levels"]["%g" % x_level] = lvl
    print("  x=%g: m_x min %.4f @ tau=%.3f | last neg tau %.3f | "
          "near frac_neg %.2f | far frac_neg %.2f | 2Dx tail mean %.4f"
          % (x_level, lvl["mx_global_min"], lvl["mx_global_min_tau"],
             lvl["mx_last_negative_tau"] or -1,
             lvl["mx_near"]["frac_negative"], lvl["mx_far"]["frac_negative"],
             lvl["twoDx_far_tail_mean_last_decade"]), flush=True)

data["runtime_seconds"] = float(time.time() - T0)
os.makedirs(OUTDIR, exist_ok=True)
with open(os.path.join(OUTDIR, "168e_mirror_legs.json"), "w") as f:
    json.dump({"data": data}, f, indent=2, default=float)
    f.flush()
    os.fsync(f.fileno())
print("  balance constant = %.6f" % BALANCE)
print("saved -> _out/168e_mirror_legs.json  (%.0fs)" % data["runtime_seconds"])
