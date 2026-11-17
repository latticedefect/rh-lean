"""golden_low_levels (registered: compute/receipts/2026-11-16_golden_low_levels/proposal.md, commits 4b5aa5652, 0a621d36c,
and amendment 2 in the commit of this script).

QUESTION: at the stored rung-1 levels 2 <= x < 4, what is the lowest value mu(x) of the archimedean form
  A(g) = (1/pi) int_0^inf ghat(tau)^2 (Re psi(1/4 + i tau/2) - log pi) dtau
on even windows of zero pole moment (even Legendre basis, J functions), and is the golden margin m(x) = 2 mu(x) + log 5
positive?  (For x < 4 the form of Q(sqrt 5) on such a window is 2 A(g) + log 5 * int g^2: intake
RH.Bootstrap.GoldenChain.weilFormG_lt_four_plancherel.)
HYPOTHESIS: HG: m(x) > 0 at every one of the 160 levels.
WHAT WOULD REFUTE IT: RG: m(x) <= 0 at some level x < 4 with the controls passing.
NODES: none (context: intake RH.Bootstrap.GoldenChain.riemannHypothesis_of_pfLevelG_ge_three, pfLevelG_lt_four_iff).

Uses unchanged (read end to end): widen_budget's _load, gl_nodes, legendre_vals and cmin.  `arch_level` below is the
archimedean part, the Gram matrix and the pole vector of breathing_ladder.level_real (itself widen_budget.level with a real
level), copied without the prime terms; breathing_ladder and door_ground_states were read end to end and are not imported.

Usage (repository root, `sage -python`):
  golden_low_levels.py run <cache.json> <out.jsonl> <J> <dps> <N> <x,..>      one row per x, parallel
  golden_low_levels.py analyze <ladder.jsonl> <conv.jsonl> <prec.jsonl> <receipt dir>
"""
import sys, os, json, time
from multiprocessing import get_context

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', 'widen_budget'))
import widen_budget as wb

NPROC = 14

def arch_level(mp, data, nodes, xs, J):
    """G, Ar and the pole vector c at the real level x (string): breathing_ladder.level_real without the prime terms."""
    x = mp.mpf(xs); a = mp.log(x) / 2
    K = 4 * J + 2
    mu0 = mp.mpf(0); nu = [mp.mpf(0)] * K
    for s, w in nodes:
        vv = s + 1; den = -mp.expm1(-2 * a * vv)
        mu0 += w * (mp.expm1(-2 * a * vv) - mp.expm1(-a * vv / 2)) / den
        k1 = w * mp.exp(-a * vv / 2) * vv / den
        Pk = wb.legendre_vals(mp, s, K - 1)
        for k in range(K): nu[k] += k1 * Pk[k]
    mu0 *= 2 * a; nu = [-2 * a * t for t in nu]
    C0 = -(mp.euler + mp.log(mp.pi) + mp.log(-mp.expm1(-4 * a)))
    G = mp.matrix(J, J); Ar = mp.matrix(J, J)
    for i in range(J):
        for j in range(i, J):
            f0, leg = data[(i, j)]
            G[i, j] = G[j, i] = a * f0
            arch = f0 * (mu0 + C0) + mp.fsum(leg[k] * nu[k] for k in range(len(leg)))
            Ar[i, j] = Ar[j, i] = a * arch
    c = [mp.mpf(0)] * J
    for u, w in nodes:
        P = wb.legendre_vals(mp, u, 2 * J); h = mp.cosh(a * u / 2)
        for i in range(J): c[i] += w * P[2 * i] * h
    c = mp.matrix([a * t for t in c])
    return {"a": a, "G": G, "Ar": Ar, "c": c}

def _task(task):
    import mpmath as mp
    cache, xs, J, dps, N = task
    mp.mp.dps = dps
    t0 = time.time()
    data = wb._load(cache, mp, J)
    nodes = wb.gl_nodes(mp, N)
    L = arch_level(mp, data, nodes, xs, J)
    E, v = wb.cmin(mp, L["Ar"], L["G"], L["c"], vec=True)
    mu = E[0]
    m = 2 * mu + mp.log(5)
    pole = (L["c"].T * v)[0]
    norm = wb.qf(v, L["G"], v)
    ray = wb.qf(v, L["Ar"], v)
    return {"x": xs, "J": J, "dps": dps, "N": N, "a": float(L["a"]),
            "mu": [mp.nstr(E[0], 40), mp.nstr(E[1], 40)], "m": mp.nstr(m, 40),
            "pole_moment": mp.nstr(pole, 5), "norm_minus_one": mp.nstr(norm - 1, 5), "rayleigh_minus_mu": mp.nstr(ray - mu, 5),
            "vec": [float(v[i]) for i in range(J)], "wall_s": round(time.time() - t0, 1)}

def stage_run(cache, out, J, dps, N, xs):
    tasks = [(cache, x, J, dps, N) for x in xs]
    t0 = time.time()
    with get_context('spawn').Pool(min(NPROC, len(tasks))) as pool, open(out, "a") as f:
        for k, r in enumerate(pool.imap_unordered(_task, tasks, chunksize=1)):
            f.write(json.dumps(r) + "\n"); f.flush()
            if k % 10 == 0 or len(tasks) <= 8:
                print(f"x={r['x']} J={J} dps={dps}: mu {float(r['mu'][0]):+.6e} m {float(r['m']):+.6e} "
                      f"({r['wall_s']}s; {k + 1}/{len(tasks)}, {time.time() - t0:.0f}s)", flush=True)

def stage_analyze(ladder, conv, prec, rdir):
    import mpmath as mp
    mp.mp.dps = 60
    R = sorted([json.loads(l) for l in open(ladder) if l.strip()], key=lambda r: float(r["x"]))
    C = [json.loads(l) for l in open(conv) if l.strip()]
    P = [json.loads(l) for l in open(prec) if l.strip()]
    find = lambda S, x: next((r for r in S if abs(float(r["x"]) - float(x)) < 1e-9), None)
    mu = lambda r: mp.mpf(r["mu"][0])
    main = [r for r in R if 2 - 1e-9 <= float(r["x"]) < 4 - 1e-9]
    top = find(R, "4.0000")
    ctl, fail = {}, []
    # C1: mu(2) = 0.5470 to 1e-3 (widen_budget's lambda(2))
    r2 = find(R, "2.0000")
    c1 = float(abs(mu(r2) - mp.mpf("0.5470"))) if r2 else float("inf")
    ctl["C1_mu2_minus_0.5470"] = c1
    if c1 > 1e-3: fail.append(f"C1 {c1:.1e}")
    # C2 (amendment 2): mu(x_{k+1}) <= mu(x_k) + 1e-6
    c2 = max([float(mu(main[k + 1]) - mu(main[k])) for k in range(len(main) - 1)] or [float("inf")])
    ctl["C2_max_increase"] = c2
    if c2 > 1e-6: fail.append(f"C2 {c2:.1e}")
    # C3: J = 48 against J = 64 at four levels
    c3 = 0.0
    for c in C:
        b = find(R, c["x"])
        if b is None: fail.append(f"C3 missing {c['x']}"); continue
        d = abs(mu(c) - mu(b))
        rel = d / abs(mu(b)) if abs(mu(b)) >= mp.mpf("1e-3") else d / mp.mpf("1e-3")
        c3 = max(c3, float(rel))
    ctl["C3_J48_vs_J64"] = c3
    if c3 > 1e-3 or len(C) < 4: fail.append(f"C3 {c3:.1e} over {len(C)} levels")
    # C4: mu(3) <= 0.3991 - 0.2498 + 1e-3 (widen_budget's budget line on the level-3 ground state)
    r3 = find(R, "3.0000")
    c4 = float(mu(r3) - (mp.mpf("0.3991") - mp.mpf("0.2498"))) if r3 else float("inf")
    ctl["C4_mu3_minus_0.1493"] = c4
    if c4 > 1e-3: fail.append(f"C4 {c4:.1e}")
    # C5: dps = 100 against dps = 70 at four levels
    c5 = 0.0
    for p in P:
        b = find(R, p["x"])
        if b is None: fail.append(f"C5 missing {p['x']}"); continue
        c5 = max(c5, float(abs(mu(p) - mu(b))))
    ctl["C5_dps100_vs_dps70"] = c5
    if c5 > 1e-30 or len(P) < 4: fail.append(f"C5 {c5:.1e} over {len(P)} levels")
    # internal: the minimiser has zero pole moment, unit norm, Rayleigh quotient mu
    inner = max(max(abs(float(r["pole_moment"])), abs(float(r["norm_minus_one"])), abs(float(r["rayleigh_minus_mu"]))) for r in R)
    ctl["internal_minimiser_residual"] = inner
    if inner > 1e-30: fail.append(f"internal {inner:.1e}")
    if len(main) != 160: fail.append(f"levels {len(main)} of 160")
    ms = [(float(r["x"]), mp.mpf(r["m"])) for r in main]
    HG = all(m > 0 for _, m in ms)
    RG = any(m <= 0 for _, m in ms)
    verdict = ("inconclusive (control failed: " + "; ".join(fail) + ")") if fail else \
        ("positive" if HG else ("negative" if RG else "inconclusive"))
    xmin, mmin = min(ms, key=lambda t: t[1])
    neg = [float(r["x"]) for r in main if mu(r) < 0]
    first_neg = neg[0] if neg else None
    gap_min = min(main, key=lambda r: mp.mpf(r["mu"][1]) - mp.mpf(r["mu"][0]))
    os.makedirs(os.path.join(rdir, "data"), exist_ok=True)
    json.dump({"controls": ctl, "fail": fail, "verdict": verdict, "HG": HG, "RG": RG,
               "min_margin": {"x": xmin, "m": mp.nstr(mmin, 20)}, "first_level_mu_negative": first_neg,
               "levels": [{"x": r["x"], "mu": r["mu"][0], "mu2": r["mu"][1], "m": r["m"]} for r in R]},
              open(os.path.join(rdir, "data", "analysis.json"), "w"), indent=1)
    f6 = lambda t: mp.nstr(mp.mpf(t), 6)
    L = ["# golden_low_levels — results (2026-11-16)", "", f"VERDICT: {verdict}", "",
         "Controls: " + ", ".join(f"{k} {v:.1e}" for k, v in ctl.items()) + (" (PASS)" if not fail else " (FAIL)"), "",
         f"HG (m(x) > 0 at every level 2 ≤ x < 4): {HG}. RG (m(x) ≤ 0 at some level): {RG}.", "",
         f"Levels: {len(main)} (x = {main[0]['x']} … {main[-1]['x']}), J = {main[0]['J']}, dps = {main[0]['dps']}, N = {main[0]['N']}. "
         f"Threshold: μ = −½ log 5 = {mp.nstr(-mp.log(5) / 2, 8)}.", "",
         f"Smallest margin: m = {mp.nstr(mmin, 8)} at x = {xmin:.4f}. First level with μ < 0: "
         f"{('x = %.4f' % first_neg) if first_neg is not None else 'none'}. Smallest gap μ₂ − μ₁: "
         f"{f6(mp.mpf(gap_min['mu'][1]) - mp.mpf(gap_min['mu'][0]))} at x = {gap_min['x']}.", ""]
    if top is not None:
        L += [f"Reported with no verdict, x = 4.0000: μ = {f6(top['mu'][0])}, m = {f6(top['m'])}.", ""]
    L += ["| x | μ(x) | μ₂(x) | m(x) = 2μ + log 5 |", "|---|---|---|---|"]
    for k, r in enumerate(main):
        if k % 8 == 0 or k == len(main) - 1:
            L.append(f"| {r['x']} | {f6(r['mu'][0])} | {f6(r['mu'][1])} | {f6(r['m'])} |")
    L += ["", "Controls in detail:", "",
          "| control | level | value | reference |", "|---|---|---|---|"]
    if r2: L.append(f"| C1 | 2.0000 | μ = {mp.nstr(mu(r2), 10)} | 0.5470 (`2026-11-01_widen_budget`) |")
    if r3: L.append(f"| C4 | 3.0000 | μ = {mp.nstr(mu(r3), 10)} | ≤ 0.1493 (`2026-11-01_widen_budget`) |")
    for c in C:
        b = find(R, c["x"])
        if b: L.append(f"| C3 | {c['x']} | J = {c['J']}: {mp.nstr(mu(c), 12)} | J = {b['J']}: {mp.nstr(mu(b), 12)} |")
    for p in P:
        b = find(R, p["x"])
        if b: L.append(f"| C5 | {p['x']} | dps {p['dps']}: |Δμ| = {mp.nstr(abs(mu(p) - mu(b)), 3)} | dps {b['dps']} |")
    L += ["", "What this does not show: μ(x) is a minimum over a finite basis, an upper bound for the true infimum; a positive "
          "margin is not a proof of `PFLevelG x`; `WeilCriterionG` is not proved; nothing about levels ≥ 4.", ""]
    open(os.path.join(rdir, "RESULTS.md"), "w").write("\n".join(L) + "\n")
    print(f"VERDICT: {verdict}", flush=True)
    print("controls:", json.dumps(ctl), flush=True)

if __name__ == "__main__":
    cmd = sys.argv[1]
    if cmd == "run":
        stage_run(sys.argv[2], sys.argv[3], int(sys.argv[4]), int(sys.argv[5]), int(sys.argv[6]), sys.argv[7].split(","))
    elif cmd == "analyze":
        stage_analyze(sys.argv[2], sys.argv[3], sys.argv[4], sys.argv[5])
