"""Lepton mass ratios against invariant gaps (vacuum minus matter) of Brandt Hecke operators and of the shtuka's rungs.

Proposal and grammar: compute/receipts/2026-12-14_lepton_invariant_gaps/RUN.md (fixed before the run).
Run: sage -python compute/sage/lepton_invariant_gaps/lepton_invariant_gaps.py
"""
import itertools, math, time
from sage.all import BrandtModule, prime_range, RealField

R = RealField(80)
t0 = time.time()
TARGETS = {'mu/e': (206.7682830, 'mu', 'e'), 'tau/e': (3477.23, 'tau', 'e'), 'tau/mu': (16.8170, 'tau', 'mu')}
LEVELS = {'e': 197, 'mu': 263, 'tau': 349}
QS = (2, 3)
KS = (0.5, 1.0, 2.0, -0.5, -1.0, -2.0)
STATS = ('min', 'max', 'mean', 'geomean', 'prod', 'min_norm')


def gaps(N, q):
    """Invariant gaps q + 1 - lambda over the cusp eigenvalues of T_q at prime level N."""
    T = BrandtModule(N).hecke_matrix(q)
    # the eigenvalues: the characteristic polynomial's real roots, with multiplicity
    cp = T.charpoly()
    roots = []
    for r, m in cp.roots(ring=R):
        roots += [r] * m
    assert len(roots) == T.nrows(), (N, q, len(roots), T.nrows())
    roots.sort(reverse=True)
    assert abs(roots[0] - (q + 1)) < 1e-20, (N, q, roots[0])
    cusp = roots[1:]
    return [R(q + 1) - lam for lam in cusp]


def stats(g, q):
    n = len(g)
    return {
        'min': min(g), 'max': max(g), 'mean': sum(g) / n,
        'geomean': R(math.e) ** (sum(x.log() for x in g) / n),
        'prod': R(1) * math.prod(g), 'min_norm': min(g) / (q + 1),
    }


# --- the thesis's levels -------------------------------------------------------------------------------------------
S = {}
for name, N in LEVELS.items():
    for q in QS:
        g = gaps(N, q)
        assert all(x > 0 for x in g)
        S[(name, q)] = stats(g, q)
        print(f"level {N} ({name}) q={q}: h-1={len(g)}  " + "  ".join(f"{s}={float(S[(name, q)][s]):.6g}" for s in STATS))

print("\nFamily A at the thesis's levels: R = (S(heavy)/S(light))^k")
rows = []
for q in QS:
    for s in STATS:
        for k in KS:
            vals = {}
            for t, (target, hi, lo) in TARGETS.items():
                r = float((S[(hi, q)][s] / S[(lo, q)][s]) ** k)
                vals[t] = r
            rows.append((q, s, k, vals))
best = {t: min(rows, key=lambda row: abs(math.log(row[3][t] / TARGETS[t][0]))) for t in TARGETS}
for t, row in best.items():
    q, s, k, vals = row
    print(f"  closest to {t} = {TARGETS[t][0]}: q={q} {s} k={k}: {vals[t]:.6g} (off {100*(vals[t]/TARGETS[t][0]-1):+.3f}%)")
loose = [(q, s, k, t) for q, s, k, vals in rows for t in TARGETS if abs(vals[t] / TARGETS[t][0] - 1) < 0.01]
tight = [(q, s, k, t) for q, s, k, vals in rows for t in TARGETS if abs(vals[t] / TARGETS[t][0] - 1) < 0.001]
joint = [(q, s, k) for q, s, k, vals in rows
         if abs(vals['mu/e'] / TARGETS['mu/e'][0] - 1) < 0.01 and abs(vals['tau/e'] / TARGETS['tau/e'][0] - 1) < 0.01]
print(f"  hits at 1%: {loose}\n  hits at 0.1%: {tight}\n  rules hitting mu/e and tau/e together at 1%: {joint}")

# --- the null: every prime level in [101, 601] ------------------------------------------------------------------------
print("\nNull: the same rules on all prime levels in [101, 601]")
PR = [int(p) for p in prime_range(101, 602)]
SN = {}
for N in PR:
    for q in QS:
        SN[(N, q)] = stats(gaps(N, q), q)
print(f"  {len(PR)} prime levels, {len(PR) * (len(PR) - 1)} ordered pairs")
exp_loose = exp_tight = 0.0
for q in QS:
    for s in STATS:
        logs = {N: float(SN[(N, q)][s].log()) for N in PR}
        for k in KS:
            for t, (target, hi, lo) in TARGETS.items():
                lt = math.log(target)
                hit1 = hit01 = tot = 0
                for a, b in itertools.permutations(PR, 2):
                    d = abs(k * (logs[a] - logs[b]) - lt)
                    tot += 1
                    hit1 += d < math.log(1.01)
                    hit01 += d < math.log(1.001)
                exp_loose += hit1 / tot
                exp_tight += hit01 / tot
print(f"  expected chance hits over the 216 comparisons: {exp_loose:.3f} at 1%, {exp_tight:.4f} at 0.1%")
print(f"  observed at the thesis's levels: {len(loose)} at 1%, {len(tight)} at 0.1%")
# joint: one rule, an ordered triple (e, mu, tau) of distinct primes hitting mu/e and tau/e at 1%
jt_hits = jt_tot = 0
for q in QS:
    for s in STATS:
        logs = {N: float(SN[(N, q)][s].log()) for N in PR}
        for k in KS:
            for e in PR:
                mus = [m for m in PR if m != e and abs(k * (logs[m] - logs[e]) - math.log(206.7682830)) < math.log(1.01)]
                taus = [x for x in PR if x != e and abs(k * (logs[x] - logs[e]) - math.log(3477.23)) < math.log(1.01)]
                jt_hits += sum(1 for m in mus for x in taus if m != x)
                jt_tot += (len(PR) - 1) * (len(PR) - 2)
print(f"  joint chance rate (one rule, a random triple, both mu/e and tau/e at 1%): {jt_hits / jt_tot:.4%}")

# --- Family B: the shtuka's rungs ------------------------------------------------------------------------------------
print("\nFamily B: spectral gaps of the rank-16 and rank-24 genera")
TAU = {2: -24, 3: 252}
for p in (2, 3):
    # rank 16: the gap is (1 + p + p^2 + p^3)(1 + p^11 - tau(p)) (RH.BoostRotation.rank16_gap_angles)
    g16 = (1 + p + p ** 2 + p ** 3) * (1 + p ** 11 - TAU[p])
    g24 = (1 + p ** 11 - TAU[p]) * (1 + p ** 11 + TAU[p])
    print(f"  p={p}: g16={g16}  g24={g24}  g24/g16={g24 / g16:.6g}")
    for k in KS:
        r = (g24 / g16) ** k
        for t, (target, _, _) in TARGETS.items():
            off = r / target - 1
            if abs(off) < 0.01:
                print(f"    HIT {t}: k={k} -> {r:.6g} ({100*off:+.3f}%)")
    closest = min(((t, k, (g24 / g16) ** k) for t in TARGETS for k in KS), key=lambda z: abs(math.log(z[2] / TARGETS[z[0]][0])))
    print(f"    closest: {closest[0]} k={closest[1]} -> {closest[2]:.6g} (target {TARGETS[closest[0]][0]})")
print(f"\nwall time {time.time() - t0:.1f} s")
