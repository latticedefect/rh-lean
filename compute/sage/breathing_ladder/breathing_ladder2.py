"""breathing_ladder_2 (registered: compute/receipts/2026-11-12_breathing_ladder_2/proposal.md, commit 58a4fc34).
Part A's rows are computed by `breathing_ladder.py run` unchanged (J = 64, dps = 70, N = 360); this file adds Part B (Brandt Hecke
angles at small primes against Sato-Tate and the p-adic Plancherel measure) and the registered analysis of both parts.

Usage (repository root, `sage -python`):
  breathing_ladder2.py brandt <brandt.json>                                          Part B data (Sage BrandtModule), parallel
  breathing_ladder2.py analyze <ladder.jsonl> <zeros.json> <conv.jsonl> <repro.jsonl> <brandt.json> <receipt dir>
"""
import sys, os, json, time, itertools
from multiprocessing import get_context

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import breathing_ladder as bl          # overlap(), NLOW, DELTA, TAU_MAX

LEVELS_B = [2003, 3001, 4001, 5003]
PRIMES_B = [2, 3, 5, 7, 11, 13]
RUN_MIN = 9

# ---------------------------------------------------------------- Part B data
def _brandt(N):
    import numpy as np
    from sage.all import BrandtModule
    B = BrandtModule(N)
    out = {"N": N, "dim": int(B.dimension()), "p": {}}
    for p in PRIMES_B:
        M = B.hecke_matrix(p)
        A = np.array([[float(M[i, j]) for j in range(M.ncols())] for i in range(M.nrows())])
        ev = np.linalg.eigvals(A)
        out["p"][str(p)] = {"re": ev.real.tolist(), "im_max": float(np.max(np.abs(ev.imag)))}
    return out

def stage_brandt(out):
    t0 = time.time()
    with get_context('spawn').Pool(len(LEVELS_B)) as pool:
        res = pool.map(_brandt, LEVELS_B, chunksize=1)
    json.dump(res, open(out, "w"))
    print(f"brandt: levels {[(r['N'], r['dim']) for r in res]}, {time.time() - t0:.0f} s", flush=True)

def part_b(B):
    import numpy as np
    from scipy.integrate import quad
    ctl6, ctl7, rows = True, True, []
    for p in PRIMES_B:
        ang, expect = [], 0
        for r in B:
            t = np.array(r["p"][str(p)]["re"])
            iph = int(np.argmin(np.abs(t - (p + 1))))
            if int(np.sum(np.abs(t - (p + 1)) < 1e-6)) != 1 or r["p"][str(p)]["im_max"] > 1e-9: ctl6 = False
            cusp = np.delete(t, iph)
            if np.max(np.abs(cusp)) > 2 * np.sqrt(p) + 1e-9: ctl6 = False
            ang += list(np.arccos(np.clip(cusp / (2 * np.sqrt(p)), -1, 1)))
            expect += r["dim"] - 1
        if len(ang) != expect: ctl7 = False
        ang = np.sort(np.array(ang)); n = len(ang)
        st = lambda th: (th - np.sin(2 * th) / 2) / np.pi
        dens = lambda th: (p + 1) / ((np.sqrt(p) + 1 / np.sqrt(p)) ** 2 - 4 * np.cos(th) ** 2) * (2 / np.pi) * np.sin(th) ** 2
        Z = quad(dens, 0, np.pi, limit=200)[0]
        pl = lambda th: quad(dens, 0, th, limit=200)[0] / Z
        Fst = st(ang); Fpl = np.array([pl(t) for t in ang])
        i = np.arange(1, n + 1)
        ks = lambda F: float(max(np.max(np.abs(F - i / n)), np.max(np.abs(F - (i - 1) / n))))
        rows.append({"p": p, "n": n, "D_ST": ks(Fst), "D_PL": ks(Fpl), "plancherel_norm": Z})
    D = {r["p"]: r for r in rows}
    H4 = all(D[p]["D_PL"] < D[p]["D_ST"] for p in PRIMES_B) and D[2]["D_ST"] > D[13]["D_ST"]
    R4 = D[2]["D_PL"] >= D[2]["D_ST"]
    ok = ctl6 and ctl7
    verdict = ("positive" if H4 else ("negative" if R4 else "inconclusive")) if ok else "inconclusive (control failed: C6/C7)"
    return {"rows": rows, "C6": ctl6, "C7": ctl7, "H4": H4, "R4": R4, "verdict": verdict}

# ---------------------------------------------------------------- Part A analysis
def tracks_of(R, Z):
    """persistent locks: (rank, family, zero, x_start, x_end, max distance on the run)."""
    xs = [float(r["x"]) for r in R]
    out = []
    for k in range(bl.NLOW):
        for fam, targets in (("zeta", Z["zeta"]), ("L", Z["L_chi4"])):
            for g in targets:
                d = [min([abs(z - g) for z in r["zeros"][k]], default=99.0) for r in R]
                run = []
                for i in range(len(R) + 1):
                    if i < len(R) and d[i] <= bl.DELTA: run.append(i); continue
                    if len(run) >= RUN_MIN:
                        out.append({"rank": k + 1, "family": fam, "zero": round(g, 4), "x_start": xs[run[0]], "x_end": xs[run[-1]],
                                    "levels": len(run), "max_dist": max(d[j] for j in run), "min_dist": min(d[j] for j in run)})
                    run = []
    return out

def slope(xs, ll, a, b):
    import numpy as np
    idx = [i for i, x in enumerate(xs) if a - 1e-12 <= x <= b + 1e-12]
    X = np.array([xs[i] for i in idx]); Y = np.array([ll[i] for i in idx])
    return float(np.polyfit(X, Y, 1)[0])

def analyze_rung(R, Z):
    import numpy as np
    R = sorted(R, key=lambda r: float(r["x"]))
    xs = [float(r["x"]) for r in R]
    lam = [[float(t) for t in r["lam"]] for r in R]
    perms = list(itertools.permutations(range(bl.NLOW)))
    swaps, minself = [], 1.0
    for k in range(len(R) - 1):
        O = bl.overlap(R[k], R[k + 1])
        minself = min(minself, float(min(O[i, i] for i in range(bl.NLOW))))
        best = max(perms, key=lambda p: sum(O[i, p[i]] for i in range(bl.NLOW)))
        if best != tuple(range(bl.NLOW)):
            swaps.append({"x": xs[k], "x_next": xs[k + 1], "perm": best,
                          "overlaps": [round(float(O[i, best[i]]), 4) for i in range(bl.NLOW)]})
    T = tracks_of(R, Z)
    crossings = []
    for r in range(bl.NLOW - 1):
        gap = [lam[k][r + 1] - lam[k][r] for k in range(len(R))]
        for k in range(1, len(R) - 1):
            if gap[k] < gap[k - 1] and gap[k] < gap[k + 1]:
                xstar = xs[k]
                hand = []
                for t1 in T:
                    if t1["rank"] not in (r + 1, r + 2) or not (xstar - 0.5 <= t1["x_end"] <= xstar): continue
                    other = r + 2 if t1["rank"] == r + 1 else r + 1
                    for t2 in T:
                        if t2["rank"] == other and t2["zero"] == t1["zero"] and xstar <= t2["x_start"] <= xstar + 0.5:
                            hand.append({"zero": t1["zero"], "family": t1["family"], "from": t1["rank"], "to": other})
                crossings.append({"x": xstar, "ranks": [r + 1, r + 2], "gap": gap[k], "handoffs": hand})
    ll = list(np.log(np.maximum(np.array([l[0] for l in lam]), 1e-300)))
    unit = {f"{a}-{a + 1}": slope(xs, ll, a, a + 1) for a in range(int(xs[0]), int(xs[-1])) if a + 1 <= xs[-1] + 1e-9}
    return {"xs": xs, "lam1": [l[0] for l in lam], "swaps": swaps, "min_self_overlap": minself, "tracks": T,
            "crossings": crossings, "slopes_unit": unit, "ll": ll}

def stage_analyze(out, zfile, conv, repro, bfile, rdir):
    R = [json.loads(l) for l in open(out) if l.strip()]
    Z = json.load(open(zfile))
    C = [json.loads(l) for l in open(conv) if l.strip()]
    P = [json.loads(l) for l in open(repro) if l.strip()]
    B = json.load(open(bfile))
    ctl, fail = {}, []
    ref2 = {"3": 1.5075, "4": 1.4407, "5": 1.1820, "6": 0.36647}
    for xs, v in ref2.items():
        r = next((r for r in R if r["rung"] == 2 and abs(float(r["x"]) - float(xs)) < 1e-9), None)
        e = abs(float(r["lam"][0]) - v) / v if r else float("inf"); ctl[f"C1_rung2_x{xs}"] = e
        if e > 2e-3: fail.append(f"C1 rung 2 x={xs}: {e:.1e}")
    r = next((r for r in R if r["rung"] == 1 and abs(float(r["x"]) - 3) < 1e-9), None)
    e = abs(float(r["lam"][0]) - 9.4510e-4) / 9.4510e-4 if r else float("inf"); ctl["C1_rung1_x3"] = e
    if e > 2e-3: fail.append(f"C1 rung 1 x=3: {e:.1e}")
    c2, c2z = 0.0, 0.0
    for c in C:
        base = next((r for r in R if r["rung"] == c["rung"] and abs(float(r["x"]) - float(c["x"])) < 1e-9), None)
        if base is None: fail.append(f"C2 missing base {c['rung']} {c['x']}"); continue
        for k in range(bl.NLOW):
            c2 = max(c2, abs(float(c["lam"][k]) - float(base["lam"][k])) / abs(float(c["lam"][k])))
            for z in c["zeros"][k]:
                if z < bl.TAU_MAX - 1:
                    c2z = max(c2z, min([abs(z - y) for y in base["zeros"][k]], default=99.0))
    ctl["C2_lam_rel"] = c2; ctl["C2_zero_abs"] = c2z
    if c2 > 1e-2: fail.append(f"C2 eigenvalues J64 vs J80 {c2:.1e}")
    if c2z > 1e-2: fail.append(f"C2 zeros J64 vs J80 {c2z:.1e}")
    two = max((r["archchi_twoways_rel"] for r in R if r["rung"] == 2), default=0.0); ctl["C3_archchi"] = two
    if two > 1e-20: fail.append(f"C3 {two:.1e}")
    ctl["C4_L_zero"] = Z["C4_first_L_zero_err"]
    if Z["C4_first_L_zero_err"] > 1e-9: fail.append("C4")
    c5 = 0.0
    for p in P:
        base = next(r for r in R if r["rung"] == p["rung"] and r["x"] == p["x"])
        c5 = max(c5, max(abs(float(p["lam"][k]) - float(base["lam"][k])) for k in range(bl.NLOW)))
    ctl["C5_repro"] = c5
    if c5 > 1e-50: fail.append(f"C5 {c5:.1e}")
    A = {rung: analyze_rung([r for r in R if r["rung"] == rung], Z) for rung in (1, 2)}
    A2 = A[2]
    n_hand = sum(1 for c in A2["crossings"] if c["handoffs"])
    H1 = n_hand >= 2
    tracked_zeta = {t["zero"] for t in A2["tracks"] if t["family"] == "zeta"}
    H2 = all(round(g, 4) in tracked_zeta for g in Z["zeta"] if g < 26)
    S1213 = slope(A2["xs"], A2["ll"], 12, 13); S1314 = slope(A2["xs"], A2["ll"], 13, 14)
    H3 = abs(S1314) >= 2 * abs(S1213)
    R1 = (not A2["swaps"]) and A2["min_self_overlap"] >= 0.95
    R2 = round(Z["zeta"][0], 4) not in tracked_zeta
    R3 = abs(S1314) < 1.2 * abs(S1213)
    vA = ("inconclusive (control failed: " + "; ".join(fail) + ")") if fail else \
        ("positive" if (H1 and H2 and H3) else ("negative" if (R1 or R2 or R3) else "inconclusive"))
    PB = part_b(B)
    vB = PB["verdict"]
    head = vA.split()[0] if vA.split()[0] == vB.split()[0] else "mixed"
    json.dump({"controls": ctl, "fail": fail, "verdict_A": vA, "verdict_B": vB, "H1": H1, "H2": H2, "H3": H3, "R1": R1,
               "R2": R2, "R3": R3, "S_12_13": S1213, "S_13_14": S1314, "partB": PB,
               "analysis": {str(k): {kk: vv for kk, vv in v.items() if kk != "ll"} for k, v in A.items()}},
              open(os.path.join(rdir, "data", "analysis.json"), "w"), indent=1, default=str)
    L = ["# breathing_ladder_2 — results (2026-11-12)", "", f"VERDICT: {head} (Part A: {vA}; Part B: {vB})", "",
         "Controls: " + ", ".join(f"{k} {v:.1e}" for k, v in ctl.items()) + (" (PASS)" if not fail else " (FAIL)") +
         f"; C6 {PB['C6']}, C7 {PB['C7']}", "",
         f"**Part A.** H1 (≥ 2 avoided crossings with a handoff on rung 2): {H1} ({n_hand}). H2 (ζ's zeros below 26 tracked on rung 2): "
         f"{H2} (tracked ζ zeros: {sorted(tracked_zeta)}). H3 (|S(13,14)| ≥ 2|S(12,13)|): {H3} (S(12,13) = {S1213:.4f}, "
         f"S(13,14) = {S1314:.4f}). R1: {R1}. R2: {R2}. R3: {R3}.", "",
         f"**Part B.** H4 (D_PL < D_ST at every p, D_ST(2) > D_ST(13)): {PB['H4']}. R4 (D_PL(2) ≥ D_ST(2)): {PB['R4']}.", "",
         "| p | angles | D_ST (Sato–Tate) | D_PL (Plancherel) |", "|---|---|---|---|"] + [
         f"| {r['p']} | {r['n']} | {r['D_ST']:.4f} | {r['D_PL']:.4f} |" for r in PB["rows"]] + [""]
    for rung in (2, 1):
        a = A[rung]
        L += [f"## Rung {rung} ({'ℚ(i)' if rung == 2 else 'ζ'})", "",
              f"{len(a['xs'])} levels {a['xs'][0]} … {a['xs'][-1]}; swaps {len(a['swaps'])}; minimum consecutive self-overlap "
              f"{a['min_self_overlap']:.4f}; avoided crossings {len(a['crossings'])}, with a handoff "
              f"{sum(1 for c in a['crossings'] if c['handoffs'])}.", "",
              "Slope of log λ₁ on unit intervals: " + ", ".join(f"[{k}] {v:.3f}" for k, v in a["slopes_unit"].items()), "",
              "Tracks (rank, family, zero: x_start → x_end, levels, max distance):", ""] + [
              f"- rank {t['rank']}, {t['family']} {t['zero']}: {t['x_start']:.4f} → {t['x_end']:.4f} ({t['levels']} levels, max {t['max_dist']:.4f})"
              for t in sorted(a["tracks"], key=lambda t: (t["x_start"], t["rank"]))] + ["", "Avoided crossings with a handoff:", ""] + [
              f"- x = {c['x']:.4f}, ranks {c['ranks']}, gap {c['gap']:.3e}: {c['handoffs']}" for c in a["crossings"] if c["handoffs"]] + [
              "", "Swaps:", ""] + [f"- {s['x']:.4f} → {s['x_next']:.4f}: {s['perm']} (overlaps {s['overlaps']})" for s in a["swaps"][:80]] + [""]
    open(os.path.join(rdir, "RESULTS.md"), "w").write("\n".join(L) + "\n")
    print(f"VERDICT: {head} (A: {vA}; B: {vB})", flush=True)

if __name__ == "__main__":
    cmd = sys.argv[1]
    if cmd == "brandt": stage_brandt(sys.argv[2])
    elif cmd == "analyze": stage_analyze(*sys.argv[2:8])
