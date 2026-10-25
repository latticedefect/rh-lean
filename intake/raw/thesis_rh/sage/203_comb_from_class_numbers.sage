"""
203_comb_from_class_numbers.sage — 2026-07-10

Stage 1 of the unfolding bridge: the comb's von Mangoldt weights at x = 5
reconstructed from Hurwitz class numbers alone, exact arithmetic.
(a) Hurwitz table H(0..20), KH identity 2*sigma_1(n) = Sum_{t^2<=4n}
    H(4n-t^2) + lambda(n) verified at n <= 5;
(b) Lambda(n) from {H, lambda} via KH + the Dirichlet log-derivative
    recursion on sigma_1 (receipts 118 + 135a, composed);
(c) the per-tooth (n, t) angle/weight table (theta = arccos(t/2 sqrt n),
    weight H(4n-t^2)) beside the Kesten-McKay density at q = 2.

Output: _out/203_comb_from_class_numbers.json
"""
import json, os, math

OUTDIR = os.path.join(os.path.dirname(__file__), "_out")
os.makedirs(OUTDIR, exist_ok=True)

# (a) Hurwitz class numbers H(N) for N <= 20 (classical table;
# H(0) = -1/12, H(N) = 0 for N = 1, 2 mod 4 handled by absence)
H = {0: QQ(-1) / 12, 3: QQ(1) / 3, 4: QQ(1) / 2, 7: QQ(1), 8: QQ(1),
     11: QQ(1), 12: QQ(4) / 3, 15: QQ(2), 16: QQ(3) / 2, 19: QQ(1),
     20: QQ(2)}


def lam(n):
    return sum(min(d, n // d) for d in divisors(n))


def sigma1_from_KH(n):
    tot = QQ(0)
    t = -int(2 * math.isqrt(4 * n))  # bound below
    for t in range(-int(math.isqrt(4 * n)), int(math.isqrt(4 * n)) + 1):
        N = 4 * n - t * t
        if N in H:
            tot += H[N]
        elif N % 4 in (1, 2):
            pass  # H = 0
        else:
            raise ValueError("missing H(%d)" % N)
    return (tot + lam(n)) / 2


# KH gate at n <= 5
kh_gate = {}
for n in range(1, 6):
    s_kh = sigma1_from_KH(n)
    s_true = sigma(n, 1)
    kh_gate[n] = {"sigma1_KH": str(s_kh), "sigma1_true": int(s_true),
                  "ok": bool(s_kh == s_true)}

# (b) Lambda from {H, lambda} alone: sigma_1 via KH, then the Dirichlet
# log-derivative recursion for F(s) = sum sigma_1(n) n^{-s} = zeta(s)zeta(s-1):
# Lambda_F(n) = sigma_1(n) log n - sum_{d|n, d<n} Lambda_F(d) sigma_1(n/d),
# Lambda(n) = Lambda_F(n)/(n+1). Symbolic in log 2, log 3, log 5.
var_logs = {2: var('L2'), 3: var('L3'), 5: var('L5')}


def log_symbolic(n):
    f = factor(n)
    return sum(e * var_logs[p] for p, e in f)


s1 = {n: sigma1_from_KH(n) for n in range(1, 6)}
LamF = {}
for n in range(2, 6):
    tot = s1[n] * log_symbolic(n)
    for d in divisors(n):
        if d < n and d >= 2:
            tot -= LamF[d] * s1[n // d]
    LamF[n] = tot.expand()
Lam_rec = {n: (LamF[n] / (n + 1)).expand().simplify_full()
           for n in range(2, 6)}
Lam_true = {2: var_logs[2], 3: var_logs[3], 4: var_logs[2], 5: var_logs[5]}
lam_gate = {n: {"reconstructed": str(Lam_rec[n]),
                "true": str(Lam_true[n]),
                "ok": bool((Lam_rec[n] - Lam_true[n]).simplify_full() == 0)}
            for n in range(2, 6)}

# (c) the per-tooth angle/weight table + KM density at q = 2
q = 2.0
rows = []
for n in range(2, 6):
    for t in range(-int(math.isqrt(4 * n)), int(math.isqrt(4 * n)) + 1):
        N = 4 * n - t * t
        w = H.get(N, QQ(0)) if (N == 0 or N % 4 in (0, 3)) else QQ(0)
        if N != 0 and w == 0:
            continue
        theta = math.acos(max(-1.0, min(1.0, t / (2 * math.sqrt(n)))))
        # Kesten-McKay density at q=2 (angle form), up to normalization:
        km = (q + 1) * (math.sin(theta) ** 2) / \
             (math.pi * ((q + 1) ** 2 / (4 * q) - math.cos(theta) ** 2)) \
             / (2 * math.sqrt(q)) if ((q + 1) ** 2 / (4 * q)
                                      - math.cos(theta) ** 2) != 0 else None
        rows.append({"n": int(n), "t": int(t), "N": int(N),
                     "H": str(w), "theta": float("%.6f" % theta),
                     "km_density": float("%.6f" % km) if km else None})

out = {"kh_gate": kh_gate, "lambda_gate": lam_gate, "angle_table": rows}
print(json.dumps({"kh_gate": kh_gate, "lambda_gate": lam_gate}, indent=1))
print("angle table rows:", len(rows))
for r in rows:
    print(r)
with open(os.path.join(OUTDIR, "203_comb_from_class_numbers.json"), "w") as fh:
    json.dump(out, fh, indent=1)
