"""golden_ladder (registered: compute/receipts/2026-11-17_golden_ladder/proposal.md, commit 371e8c860).

QUESTION: at the levels x = 4.00, 4.05, ..., 12.00, what is the lowest value mu_G(x) of the golden form
  weilFormG x g = 2 A(g) + log 5 * int g^2 - 2 sum_{n <= x} Lambda(n) (1 + chi5(n)) / sqrt(n) * autocorr g (log n)
on even windows of zero pole moment (even Legendre basis, J functions), and is it positive?  (The identity is intake
RH.Bootstrap.GoldenChain.weilFormG_eq_of_poleFree; A is the archimedean form of zeta.)
HYPOTHESIS: HP: mu_G(x) > 0 at every level 4 <= x <= x_res, x_res the largest of 5..12 such that at it and at every
smaller one of them J = 64 and J = 80 agree to relative 5e-2.
WHAT WOULD REFUTE IT: RP: mu_G(x) <= 0 at some level x <= x_res with the controls passing.
NODES: none (context: intake RH.Bootstrap.GoldenChain.riemannHypothesis_of_pfLevelG_ge_three_levels, weilFormG_eq_of_poleFree,
chi5v_small).

Uses unchanged (read end to end): widen_budget's _load, gl_nodes, legendre_vals, mangoldt, cmin and qf.  `level_real` below
is breathing_ladder.level_real copied unchanged (breathing_ladder is not imported: it imports dedekind_gaussian, not read).

Usage (repository root, `sage -python`):
  golden_ladder.py run <cache.json> <out.jsonl> <J> <dps> <N> <golden|zeta> <x,..>      one row per x, parallel
  golden_ladder.py analyze <ladder.jsonl> <conv.jsonl> <prec.jsonl> <zeta.jsonl> <receipt dir>
"""
import sys, os, json, time
from multiprocessing import get_context

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', 'widen_budget'))
import widen_budget as wb

NPROC = 14
# control C2: the Lean values of RH.Bootstrap.GoldenChain.chi5v_small
CHI5_LEAN = {1: 1, 2: -1, 3: -1, 4: 1, 5: 0, 7: -1, 9: 1, 11: 1}
# control C1: m(4.0000) stored by 2026-11-16_golden_low_levels (data/ladder.jsonl)
M4_STORED = "1.300774753819905050934160596637637504362"
# control C6: zeta's pole-free ground values stored by 2026-11-12_breathing_ladder (data/conv.jsonl, J = 64)
ZETA_STORED = {"3.0000": "0.0009452500224199199955288445331315288962907",
               "4.0000": "0.0000000987048288900096202931638442414681626205"}
CHECK = ["5.0000", "6.0000", "7.0000", "8.0000", "9.0000", "10.0000", "11.0000", "12.0000"]

def chi5(n):
    r = n % 5
    return 1 if r in (1, 4) else (0 if r == 0 else -1)

def check_chi5():
    bad = [n for n, v in CHI5_LEAN.items() if chi5(n) != v]
    if bad: raise SystemExit(f"C2 FAILED: chi5 differs from chi5v_small at {bad}")

def level_real(mp, data, nodes, xs, J):
    """widen_budget.level with x real (given as a string): G, Ar, {m: Pr_m} for prime powers m < x, pole vector c."""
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
    ms = [m for m in range(2, int(mp.floor(x)) + 1) if wb.mangoldt(m) and m < x]
    pv = {}
    for m in ms:
        vm = mp.log(m) / a
        pv[m] = (mp.log(wb.mangoldt(m)) / mp.sqrt(m), vm, wb.legendre_vals(mp, vm - 1, K - 1))
    G = mp.matrix(J, J); Ar = mp.matrix(J, J); Pr = {m: mp.matrix(J, J) for m in ms}
    for i in range(J):
        for j in range(i, J):
            f0, leg = data[(i, j)]
            G[i, j] = G[j, i] = a * f0
            arch = f0 * (mu0 + C0) + mp.fsum(leg[k] * nu[k] for k in range(len(leg)))
            Ar[i, j] = Ar[j, i] = a * arch
            for m in ms:
                cm, vm, Pm = pv[m]
                Fv = f0 + vm * mp.fsum(leg[k] * Pm[k] for k in range(len(leg)))
                Pr[m][i, j] = Pr[m][j, i] = -2 * a * cm * Fv
    c = [mp.mpf(0)] * J
    for u, w in nodes:
        P = wb.legendre_vals(mp, u, 2 * J); h = mp.cosh(a * u / 2)
        for i in range(J): c[i] += w * P[2 * i] * h
    c = mp.matrix([a * t for t in c])
    return {"a": a, "G": G, "Ar": Ar, "Pr": Pr, "c": c}

def _task(task):
    import mpmath as mp
    cache, xs, J, dps, N, field = task
    mp.mp.dps = dps
    t0 = time.time()
    data = wb._load(cache, mp, J)
    nodes = wb.gl_nodes(mp, N)
    L = level_real(mp, data, nodes, xs, J)
    if field == "golden":
        wts = {m: 1 + chi5(m) for m in L["Pr"]}
        F = 2 * L["Ar"] + mp.log(5) * L["G"]
    elif field == "zeta":
        wts = {m: 1 for m in L["Pr"]}
        F = L["Ar"].copy()
    else:
        raise SystemExit("field must be golden or zeta")
    for m, wgt in wts.items():
        if wgt: F = F + wgt * L["Pr"][m]
    E, v = wb.cmin(mp, F, L["G"], L["c"], vec=True)
    mu = E[0]
    pole = (L["c"].T * v)[0]
    norm = wb.qf(v, L["G"], v)
    ray = wb.qf(v, F, v)
    return {"x": xs, "field": field, "J": J, "dps": dps, "N": N, "a": float(L["a"]),
            "weights": {str(m): wgt for m, wgt in sorted(wts.items())},
            "mu": [mp.nstr(E[0], 40), mp.nstr(E[1], 40)],
            "pole_moment": mp.nstr(pole, 5), "norm_minus_one": mp.nstr(norm - 1, 5), "rayleigh_minus_mu": mp.nstr(ray - mu, 5),
            "vec": [float(v[i]) for i in range(J)], "wall_s": round(time.time() - t0, 1)}

def stage_run(cache, out, J, dps, N, field, xs):
    check_chi5()
    tasks = [(cache, x, J, dps, N, field) for x in xs]
    t0 = time.time()
    with get_context('spawn').Pool(min(NPROC, len(tasks))) as pool, open(out, "a") as f:
        for k, r in enumerate(pool.imap_unordered(_task, tasks, chunksize=1)):
            f.write(json.dumps(r) + "\n"); f.flush()
            if k % 10 == 0 or len(tasks) <= 8:
                print(f"{field} x={r['x']} J={J} dps={dps}: mu {float(r['mu'][0]):+.6e} mu2 {float(r['mu'][1]):+.6e} "
                      f"({r['wall_s']}s; {k + 1}/{len(tasks)}, {time.time() - t0:.0f}s)", flush=True)

def stage_analyze(ladder, conv, prec, zeta, rdir):
    import mpmath as mp
    mp.mp.dps = 60
    check_chi5()
    load = lambda p: [json.loads(l) for l in open(p) if l.strip()]
    R = sorted(load(ladder), key=lambda r: float(r["x"]))
    C, P, Z = load(conv), load(prec), load(zeta)
    find = lambda S, x: next((r for r in S if abs(float(r["x"]) - float(x)) < 1e-9), None)
    mu = lambda r: mp.mpf(r["mu"][0])
    ctl, fail = {}, []
    # x_res: the largest check level such that at it and every smaller check level J = 64 and J = 80 agree to 5e-2
    x_res, conv_rows = None, []
    ok = True
    for xs in CHECK:
        b, c = find(R, xs), find(C, xs)
        if b is None or c is None:
            fail.append(f"basis check missing {xs}"); ok = False; continue
        rel = abs(mu(b) - mu(c)) / abs(mu(c)) if mu(c) != 0 else mp.inf
        conv_rows.append((xs, b, c, rel))
        if ok and rel <= mp.mpf("5e-2"): x_res = float(xs)
        else: ok = False
    # C1: mu_G(4.0000) against the stored m(4.0000)
    r4 = find(R, "4.0000")
    c1 = float(abs(mu(r4) - mp.mpf(M4_STORED))) if r4 else float("inf")
    ctl["C1_muG4_minus_stored_m4"] = c1
    if c1 > 1e-30: fail.append(f"C1 {c1:.1e}")
    ctl["C2_chi5_equals_lean"] = 0.0
    # C3: x_res >= 6
    ctl["C3_x_res"] = x_res if x_res is not None else 0.0
    if x_res is None or x_res < 6: fail.append(f"C3 x_res {x_res}")
    main = [r for r in R if 4 - 1e-9 <= float(r["x"]) <= (x_res or 0) + 1e-9]
    # C4: nesting on levels <= x_res
    c4 = max([float(mu(main[k + 1]) - (mu(main[k]) * (1 + mp.mpf("1e-3")) + mp.mpf("1e-9"))) for k in range(len(main) - 1)]
             or [float("inf")])
    ctl["C4_max_excess_over_nesting_bound"] = c4
    if c4 > 0: fail.append(f"C4 {c4:.1e}")
    # C5: dps = 100 against dps = 70
    c5 = 0.0
    for p in P:
        b = find(R, p["x"])
        if b is None: fail.append(f"C5 missing {p['x']}"); continue
        c5 = max(c5, float(abs(mu(p) - mu(b)) / abs(mu(b))))
    ctl["C5_dps100_vs_dps70_rel"] = c5
    if c5 > 1e-20 or len(P) < 3: fail.append(f"C5 {c5:.1e} over {len(P)} levels")
    # C6: zeta's stored values through the same code
    c6 = 0.0
    for xs, ref in ZETA_STORED.items():
        z = find(Z, xs)
        if z is None or z["field"] != "zeta": fail.append(f"C6 missing {xs}"); continue
        c6 = max(c6, float(abs(mu(z) - mp.mpf(ref)) / mp.mpf(ref)))
    ctl["C6_zeta_vs_breathing_ladder_rel"] = c6
    if c6 > 1e-6 or len(Z) < 2: fail.append(f"C6 {c6:.1e}")
    inner = max(max(abs(float(r["pole_moment"])), abs(float(r["norm_minus_one"])), abs(float(r["rayleigh_minus_mu"]))) for r in R)
    ctl["internal_minimiser_residual"] = inner
    if inner > 1e-30: fail.append(f"internal {inner:.1e}")
    if len(R) != 161: fail.append(f"levels {len(R)} of 161")
    HP = bool(main) and all(mu(r) > 0 for r in main)
    RP = any(mu(r) <= 0 for r in main)
    verdict = ("inconclusive (control failed: " + "; ".join(fail) + ")") if fail else \
        ("positive" if HP else ("negative" if RP else "inconclusive"))
    first_below = {}
    for t in ["0.1", "1e-2", "1e-3", "1e-6", "0"]:
        hit = next((r["x"] for r in R if mu(r) < mp.mpf(t)), None)
        first_below[t] = hit
    rmin = min(main, key=mu) if main else None
    os.makedirs(os.path.join(rdir, "data"), exist_ok=True)
    json.dump({"controls": ctl, "fail": fail, "verdict": verdict, "HP": HP, "RP": RP, "x_res": x_res,
               "first_level_below": first_below,
               "basis_check": [{"x": xs, "J64": b["mu"][0], "J80": c["mu"][0], "rel": mp.nstr(rel, 5)} for xs, b, c, rel in conv_rows],
               "levels": [{"x": r["x"], "mu": r["mu"][0], "mu2": r["mu"][1], "weights": r["weights"]} for r in R]},
              open(os.path.join(rdir, "data", "analysis.json"), "w"), indent=1)
    f6 = lambda t: mp.nstr(mp.mpf(t), 6)
    fb = lambda t: (f"x = {first_below[t]}" if first_below[t] is not None else "none")
    L = ["# golden_ladder — results (2026-11-17)", "", f"VERDICT: {verdict}", "",
         "Controls: " + ", ".join(f"{k} {v:.1e}" for k, v in ctl.items()) + (" (PASS)" if not fail else " (FAIL)"), "",
         f"x_res = {x_res} (J = 64 against J = 80 within relative 5e-2 at every check level up to it). "
         f"HP (μ_G(x) > 0 at every level 4 ≤ x ≤ x_res): {HP}. RP (μ_G(x) ≤ 0 at some such level): {RP}.", "",
         f"Levels: {len(R)} (x = {R[0]['x']} … {R[-1]['x']}), of which {len(main)} at or below x_res; J = {R[0]['J']}, "
         f"dps = {R[0]['dps']}, N = {R[0]['N']}.", ""]
    if rmin is not None:
        L += [f"Smallest μ_G at or below x_res: {mp.nstr(mu(rmin), 8)} at x = {rmin['x']}.", ""]
    L += ["Reported with no verdict. First level where μ_G is below 0.1: " + fb("0.1") + "; below 10⁻²: " + fb("1e-2")
          + "; below 10⁻³: " + fb("1e-3") + "; below 10⁻⁶: " + fb("1e-6") + "; below 0: " + fb("0")
          + " (levels above x_res are not converged in the basis size).", "",
          "| x | terms entered (weight) | μ_G(x) | second eigenvalue |", "|---|---|---|---|"]
    for k, r in enumerate(R):
        if k % 5 == 0 or k == len(R) - 1:
            tw = ", ".join(f"{m} ({w})" for m, w in r["weights"].items() if w) or "none"
            L.append(f"| {r['x']} | {tw} | {f6(r['mu'][0])} | {f6(r['mu'][1])} |")
    L += ["", "Basis size (the check levels):", "", "| x | μ_G, J = 64 | μ_G, J = 80 | relative difference |", "|---|---|---|---|"]
    for xs, b, c, rel in conv_rows:
        L.append(f"| {xs} | {mp.nstr(mu(b), 12)} | {mp.nstr(mu(c), 12)} | {mp.nstr(rel, 3)} |")
    L += ["", "Controls in detail:", "", "| control | level | value | reference |", "|---|---|---|---|"]
    if r4: L.append(f"| C1 | 4.0000 | μ_G = {mp.nstr(mu(r4), 30)} | m(4.0000) = {M4_STORED[:31]} (`2026-11-16_golden_low_levels`) |")
    for p in P:
        b = find(R, p["x"])
        if b: L.append(f"| C5 | {p['x']} | dps {p['dps']}: relative |Δμ_G| = {mp.nstr(abs(mu(p) - mu(b)) / abs(mu(b)), 3)} | dps {b['dps']} |")
    for xs, ref in ZETA_STORED.items():
        z = find(Z, xs)
        if z: L.append(f"| C6 | {xs} | ζ: {mp.nstr(mu(z), 14)} | {mp.nstr(mp.mpf(ref), 14)} (`2026-11-12_breathing_ladder`) |")
    L += ["", "What this does not show: μ_G(x) is a minimum over a finite basis, an upper bound for the true infimum; a positive "
          "value is not a proof of `PFLevelG x`; nothing about levels above 12; the door's input (every integer level n ≥ 3) "
          "is the Riemann hypothesis for ζ and for L(·, χ₅) together.", ""]
    open(os.path.join(rdir, "RESULTS.md"), "w").write("\n".join(L) + "\n")
    print(f"VERDICT: {verdict}", flush=True)
    print("controls:", json.dumps(ctl), flush=True)
    print("x_res:", x_res, "first below:", json.dumps(first_below), flush=True)

if __name__ == "__main__":
    cmd = sys.argv[1]
    if cmd == "run":
        stage_run(sys.argv[2], sys.argv[3], int(sys.argv[4]), int(sys.argv[5]), int(sys.argv[6]), sys.argv[7], sys.argv[8].split(","))
    elif cmd == "analyze":
        stage_analyze(sys.argv[2], sys.argv[3], sys.argv[4], sys.argv[5], sys.argv[6])
