# Quick test (scratch, not a receipt): how fast can the crush go to zero while the error still falls, whatever the page?
# Tom 2026-11-22: "Yes, test it" (after drh_crush.py: a fixed crush is Re s > 1/2, i.e. RH; deep RH is the zero-crush limit).
# Pages 2..5 of the icosian tower, q = 4, probe angle phi. Clocks w_j = e^{i(theta_j - phi)}, e^{-i(theta_j + phi)} (2h of them);
# the line's limit L = -sum log(1 - w_j) (deep RH's value). With a crush eps (nats per step, kappa = e^{-eps}, Re s - 1/2 =
# eps / log 4) the truncated sum C(N, eps) = sum_{n<=N} sum_j (kappa w_j)^n / n has two errors against L:
#   truncation  C(N, eps) - L(eps),  about h kappa^N / (N max(eps, gap))   (falls fast once eps >> log h / N)
#   bias        L(eps) - L,          what the crush itself moves the limit (Jensen: zero on average over uniform clocks).
# Part 1: the bias B(eps) for eps = 1e-4 .. 1 on each page, its size against h, and what is left after subtracting h times
#   the bias of the Kesten-McKay (Plancherel) measure of the 5-regular tree, which needs only the number of clocks h.
# Part 2: vanishing crush schedules eps_N = 2 log N / N, 1/sqrt N, 1/log N; total error |C(N, eps_N) - L| at N = 10 .. 1e5,
#   raw and with the Kesten-McKay main term subtracted; and the line itself (eps = 0) for comparison.
import json, os, math
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__))
d = json.load(open(os.path.join(HERE, 'tower_graphs.json')))
pages = [(p['page'], np.array(p['spectrum'])) for p in d['pages'][1:]] + [(5, np.array(d['page5_spectrum']))]
PHI = 1.0


def clocks(lam):
    lam = lam[np.abs(lam) < 4 - 1e-9]
    th = np.arccos(np.clip(lam / 4, -1, 1))
    return len(lam), np.concatenate([np.exp(1j * (th - PHI)), np.exp(-1j * (th + PHI))])


# Kesten-McKay for degree 5 in theta (lambda = 4 cos theta): density 5 * 16 sin^2 / (2 pi (25 - 16 cos^2))
M = 2_000_000
tg = (np.arange(M) + 0.5) * np.pi / M
km = 5 * 16 * np.sin(tg) ** 2 / (2 * np.pi * (25 - 16 * np.cos(tg) ** 2))
km /= km.sum()
wg = np.concatenate([np.exp(1j * (tg - PHI)), np.exp(-1j * (tg + PHI))])
kmw = np.concatenate([km, km])


def km_bias(eps):  # per clock pair (one theta), the Kesten-McKay average of L(eps) - L
    k = math.exp(-eps)
    return np.sum(kmw * (-np.log(1 - k * wg) + np.log(1 - wg)))


print("Part 1: the bias of a crush, B(eps) = L(eps) - L, against the number of clocks h")
epss = [1e-4, 1e-3, 1e-2, 1e-1, 1.0]
kmb = {e: km_bias(e) for e in epss}
tab = []
for pg, lam in pages:
    h, w = clocks(lam)
    L = -np.sum(np.log(1 - w))
    row = []
    for e in epss:
        B = -np.sum(np.log(1 - math.exp(-e) * w)) - L
        row.append((abs(B), abs(B - h * kmb[e])))
    tab.append((pg, h, row))
    print(f"  page {pg} h={h:4d}: " + "; ".join(f"eps {e:g}: |B| {a:.3e}, minus KM {b:.3e}" for e, (a, b) in zip(epss, row)))
hs = np.array([t[1] for t in tab[1:]])
for k, e in enumerate(epss):
    a = np.array([t[2][k][0] for t in tab[1:]]); b = np.array([t[2][k][1] for t in tab[1:]])
    print(f"  eps {e:g}: |B| grows like h^{np.polyfit(np.log(hs), np.log(a), 1)[0]:.2f}; after the KM term h^{np.polyfit(np.log(hs), np.log(b), 1)[0]:.2f}"
          f"   (KM bias per clock {abs(kmb[e]):.3e})")

print("\nPart 2: vanishing crush, total error |C(N, eps_N) - L| (raw / after the KM term)")
checks = [10, 100, 1000, 10000, 100000]
scheds = [("line, eps = 0", lambda N: 0.0), ("eps = 2 log N / N", lambda N: 2 * math.log(N) / N),
          ("eps = 1/sqrt N", lambda N: 1 / math.sqrt(N)), ("eps = 1/log N", lambda N: 1 / math.log(N))]
for name, f in scheds:
    print(f"  {name}:")
    for pg, lam in pages:
        h, w = clocks(lam)
        L = -np.sum(np.log(1 - w))
        out = []
        for N in checks:
            e = f(N); k = math.exp(-e)
            z = k * w; S = np.zeros_like(z); zn = np.ones_like(z)
            for n in range(1, N + 1):
                zn = zn * z; S += zn / n
            C = S.sum()
            corr = h * km_bias(e) if e > 0 else 0.0
            out.append((abs(C - L), abs(C - L - corr)))
        print(f"    page {pg} h={h:4d}: " + "; ".join(f"N={N}: {a:.2e} / {b:.2e}" for N, (a, b) in zip(checks, out)))
