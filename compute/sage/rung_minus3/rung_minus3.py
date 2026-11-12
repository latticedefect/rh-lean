"""rung_minus3 (registered: compute/receipts/2026-11-12_rung_minus3/proposal.md, commit 94b5c664).
Q(sqrt -3) = the field of the modular group's order-3 cycle, on the ladder as rung 3: zeta_K = zeta * L(., chi_-3).
The door's form (pole term +2cc^T even, -2ss^T odd) in both sectors and the photon-free even form, x = 2 .. 20.

Uses unchanged (read end to end): door_ground_states' load, level_par, eig_low, transform_zeros, c6_check;
breathing_ladder's cmin_all; widen_budget's gl_nodes, legendre_vals; dedekind_gaussian's arch_chi_mats body (copied below as
`arch_chi_q` with log 4 -> log q) and chi4.

Usage (repository root, `sage -python`):
  rung_minus3.py zeros <zeros.json>                                                targets, controls C4, C5
  rung_minus3.py run <cache_even> <cache_odd> <out.jsonl> <J> <dps> <N> <field> <x,..>   field 3 (Q(sqrt-3)) or 4 (Q(i), C1)
  rung_minus3.py analyze <out.jsonl> <c1.jsonl> <conv.jsonl> <repro.jsonl> <zeros.json> <door ladder.jsonl> <bl2 ladder.jsonl> <dir>
"""
import sys, os, json, time
from multiprocessing import get_context

HERE = os.path.dirname(os.path.abspath(__file__))
for d in ('widen_budget', 'dedekind_gaussian', 'breathing_ladder', 'door_ground_states'):
    sys.path.insert(0, os.path.join(HERE, '..', d))
import widen_budget as wb
import dedekind_gaussian as dg
import breathing_ladder as bl
import door_ground_states as dgs

NPROC = 14
NLOW = 4
TAU_MAX = 40.0
DELTA, RUN_MIN, RELEASE_MIN = 0.05, 9, 40

def chi3(m):
    r = m % 3
    return 0 if r == 0 else (1 if r == 1 else -1)

CHI = {3: chi3, 4: dg.chi4}

# ---------------------------------------------------------------- targets
def stage_zeros(out):
    import mpmath as mp
    mp.mp.dps = 50
    pts = [mp.mpf(0)] + [mp.mpf(37) / 100 + mp.mpf(21) / 10 * i for i in range(19)]
    c4 = max(abs(mp.re(mp.digamma(mp.mpf(3) / 4 + 1j * t / 2)) + mp.log(3) - mp.log(mp.pi)
                 - (mp.re(mp.digamma(mp.mpf(1) / 4 + 1j * t / 2)) - mp.log(mp.pi)) - mp.pi * mp.sech(mp.pi * t) - mp.log(3))
             for t in pts)
    mp.mp.dps = 30
    zz = []
    n = 1
    while True:
        g = float(mp.zetazero(n).imag)
        if g > TAU_MAX: break
        zz.append(g); n += 1
    chi = [0, 1, -1]
    def F(t):
        s = mp.mpf(1) / 2 + 1j * mp.mpf(t)
        return mp.re((mp.mpf(3) / mp.pi) ** ((s + 1) / 2) * mp.gamma((s + 1) / 2) * mp.dirichlet(s, chi))
    lz = []
    t, ft = 0.05, F(0.05)
    while t < TAU_MAX:
        t2 = t + 0.05; f2 = F(t2)
        if ft * f2 < 0: lz.append(float(mp.findroot(F, (t, t2), solver='anderson')))
        t, ft = t2, f2
    c5 = 0.0
    for g in lz:
        s = mp.mpf(1) / 2 + 1j * mp.mpf(g)
        L2 = mp.mpf(3) ** (-s) * (mp.zeta(s, mp.mpf(1) / 3) - mp.zeta(s, mp.mpf(2) / 3))
        c5 = max(c5, float(abs(L2)))
    json.dump({"zeta": zz, "L_chi3": lz, "C4_kernel_identity": float(c4), "C5_hurwitz_at_zeros": c5}, open(out, "w"), indent=1)
    print(f"zeta zeros < 40: {len(zz)}; L(chi_-3) zeros < 40: {len(lz)}, first {lz[0]:.12f}; C4 {float(c4):.1e}; C5 {c5:.1e}",
          flush=True)

# ---------------------------------------------------------------- matrices
def arch_chi_q(mp, data, nodes, xs, J, G, Ar, q):
    """dedekind_gaussian.arch_chi_mats with log 4 -> log q: (i) w-space with e^{-3y/2}; (ii) Ar + log q * G + sech matrix."""
    a = mp.log(mp.mpf(xs)) / 2
    K = 4 * J + 2
    mu0 = mp.mpf(0); nu = [mp.mpf(0)] * K
    s0 = mp.mpf(0); sg = [mp.mpf(0)] * K
    for s, w in nodes:
        vv = s + 1; den = -mp.expm1(-2 * a * vv)
        mu0 += w * (mp.expm1(-2 * a * vv) - mp.expm1(-3 * a * vv / 2)) / den
        k1 = w * mp.exp(-3 * a * vv / 2) * vv / den
        sh = w * mp.sech(a * vv / 2)
        s0 += sh
        Pk = wb.legendre_vals(mp, s, K - 1)
        for k in range(K):
            nu[k] += k1 * Pk[k]
            sg[k] += sh * vv * Pk[k]
    mu0 *= 2 * a; nu = [-2 * a * t for t in nu]
    lq = mp.log(q)
    C0 = -(mp.euler + mp.log(mp.pi) - lq + mp.log(-mp.expm1(-4 * a)))
    A1 = mp.matrix(J, J); A2 = mp.matrix(J, J)
    for i in range(J):
        for j in range(i, J):
            f0, leg = data[(i, j)]
            v1 = a * (f0 * (mu0 + C0) + mp.fsum(leg[k] * nu[k] for k in range(len(leg))))
            S = a * a * (f0 * s0 + mp.fsum(leg[k] * sg[k] for k in range(len(leg))))
            v2 = Ar[i, j] + lq * G[i, j] + S
            A1[i, j] = A1[j, i] = v1
            A2[i, j] = A2[j, i] = v2
    return A1, A2

def _task(task):
    import mpmath as mp
    ce, co, xs, J, dps, N, q = task
    mp.mp.dps = dps
    t0 = time.time()
    nodes = wb.gl_nodes(mp, N)
    chi = CHI[q]
    row = {"field": q, "x": xs, "J": J, "dps": dps, "N": N}
    for parity, cache in ((0, ce), (1, co)):
        data = dgs.load(cache, mp, J)
        L = dgs.level_par(mp, data, nodes, xs, J, parity)
        G, Ar, Pr, c = L["G"], L["Ar"], L["Pr"], L["c"]
        A1, A2 = arch_chi_q(mp, data, nodes, xs, J, G, Ar, q)
        scale = max(abs(A1[i, j]) for i in range(J) for j in range(J))
        two = float(max(abs(A1[i, j] - A2[i, j]) for i in range(J) for j in range(J)) / scale)
        M = Ar + A1
        for m, P in Pr.items():
            w = 1 + chi(m)
            if w: M += w * P
        F = M + (2 if parity == 0 else -2) * (c * c.T)
        vals, vecs = dgs.eig_low(mp, F, G, NLOW)
        af = float(L["a"])
        fv = [[float(t) for t in v] for v in vecs]
        sec = "even" if parity == 0 else "odd"
        row[sec] = {"mu": [mp.nstr(t, 40) for t in vals], "vec": fv,
                    "zeros": [dgs.transform_zeros(af, v, parity) for v in fv], "archchi_twoways_rel": two}
        if parity == 0:
            pv, pvec = bl.cmin_all(mp, M, G, c, NLOW)
            pf = [[float(t) for t in v] for v in pvec]
            row["pf"] = {"lam": [mp.nstr(t, 40) for t in pv], "zeros": [dgs.transform_zeros(af, v, 0) for v in pf]}
            row["a"] = af
            row["primes"] = {str(m): 1 + chi(m) for m in sorted(Pr.keys())}
        if abs(float(xs) - 10) < 1e-9:
            row.setdefault("c7", {})[sec] = dgs.c6_check(af, fv[0], parity)
    row["wall_s"] = round(time.time() - t0, 1)
    return row

def stage_run(ce, co, out, J, dps, N, q, xs):
    tasks = [(ce, co, x, J, dps, N, q) for x in xs]
    t0 = time.time()
    with get_context('spawn').Pool(min(NPROC, len(tasks))) as pool, open(out, "a") as f:
        for k, r in enumerate(pool.imap_unordered(_task, tasks, chunksize=1)):
            f.write(json.dumps(r) + "\n"); f.flush()
            if k % 20 == 0:
                print(f"field {q} x={r['x']} J={J}: mu1 even {float(r['even']['mu'][0]):.4e} odd {float(r['odd']['mu'][0]):.4e} "
                      f"pf {float(r['pf']['lam'][0]):.4e} ({r['wall_s']}s; {k + 1}/{len(tasks)}, {time.time() - t0:.0f}s)", flush=True)

# ---------------------------------------------------------------- analysis
def tracks(R, targets):
    """persistent locks of the photon-free ground state: runs of >= RUN_MIN consecutive levels within DELTA of a target."""
    out = []
    for g in targets:
        run = []
        for r in R:
            zs = r["pf"]["zeros"][0]
            if zs and min(abs(z - g) for z in zs) <= DELTA: run.append(float(r["x"]))
            else:
                if len(run) >= RUN_MIN: out.append({"zero": g, "start": run[0], "end": run[-1], "levels": len(run)})
                run = []
        if len(run) >= RUN_MIN: out.append({"zero": g, "start": run[0], "end": run[-1], "levels": len(run)})
    return out

def slide(R, sec, g1):
    pts = []
    for r in R:
        zs = r[sec]["zeros"][0]
        if not zs: continue
        z = min(zs, key=lambda t: abs(t - g1)); d = z - g1
        if 1e-10 <= abs(d) <= 1: pts.append((float(r["x"]), float(r[sec]["mu"][0]), d))
    ok_a = all(p[2] > 0 for p in pts)
    ok_b = all(pts[k + 1][2] <= pts[k][2] * (1 + 1e-3) for k in range(len(pts) - 1))
    C = [p[1] / p[2] for p in pts]
    pos = [c for c in C if c > 0]
    return {"n": len(pts), "a": ok_a, "b": ok_b, "C_min": min(pos) if pos else None, "C_max": max(pos) if pos else None,
            "D": [p[0] for p in pts], "d": [p[2] for p in pts], "mu": [p[1] for p in pts]}

def stage_analyze(out, c1f, conv, repro, zfile, door_lad, bl2_lad, rdir):
    R = sorted([json.loads(l) for l in open(out) if l.strip()], key=lambda r: float(r["x"]))
    C1 = [json.loads(l) for l in open(c1f) if l.strip()]
    CV = [json.loads(l) for l in open(conv) if l.strip()]
    P = [json.loads(l) for l in open(repro) if l.strip()]
    Z = json.load(open(zfile))
    DOOR = [json.loads(l) for l in open(door_lad) if l.strip()]
    BL2 = [json.loads(l) for l in open(bl2_lad) if l.strip()]
    find = lambda S, x, key="x": next((r for r in S if abs(float(r[key]) - float(x)) < 1e-9), None)
    ctl, fail = {}, []
    c1 = 0.0
    for r in C1:
        b = next(d for d in DOOR if d["rung"] == 2 and abs(float(d["x"]) - float(r["x"])) < 1e-9)
        for sec in ("even", "odd"):
            c1 = max(c1, max(abs(float(r[sec]["mu"][k]) - float(b[sec]["mu"][k])) / abs(float(b[sec]["mu"][k])) for k in range(NLOW)))
        c1 = max(c1, max(abs(float(r["pf"]["lam"][k]) - float(b["pf_even"][k])) / abs(float(b["pf_even"][k])) for k in range(NLOW)))
    ctl["C1_q4_vs_door"] = c1
    if c1 > 1e-30 or len(C1) < 3: fail.append(f"C1 {c1:.1e}")
    g1 = min(Z["zeta"] + Z["L_chi3"])
    c2l, c2d = 0.0, 0.0
    for c in CV:
        b = find(R, c["x"])
        for sec in ("even", "odd"):
            c2l = max(c2l, max(abs(float(c[sec]["mu"][k]) - float(b[sec]["mu"][k])) / abs(float(c[sec]["mu"][k])) for k in range(NLOW)))
            zc, zb = c[sec]["zeros"][0], b[sec]["zeros"][0]
            if zc and zb:
                dc = min(zc, key=lambda t: abs(t - g1)) - g1; db = min(zb, key=lambda t: abs(t - g1)) - g1
                if abs(dc) >= 1e-10: c2d = max(c2d, abs(dc - db) / abs(dc))
        c2l = max(c2l, max(abs(float(c["pf"]["lam"][k]) - float(b["pf"]["lam"][k])) / abs(float(c["pf"]["lam"][k])) for k in range(NLOW)))
    ctl["C2_mu_rel"] = c2l; ctl["C2_d_rel"] = c2d
    if c2l > 1e-2 or c2d > 2e-2 or len(CV) < 4: fail.append(f"C2 {c2l:.1e} {c2d:.1e}")
    c3 = max(r[sec]["archchi_twoways_rel"] for r in R for sec in ("even", "odd")); ctl["C3"] = c3
    if c3 > 1e-20: fail.append(f"C3 {c3:.1e}")
    ctl["C4"] = Z["C4_kernel_identity"]; ctl["C5"] = Z["C5_hurwitz_at_zeros"]
    if Z["C4_kernel_identity"] > 1e-30: fail.append("C4")
    if Z["C5_hurwitz_at_zeros"] > 1e-10: fail.append("C5")
    c6 = 0.0
    for p in P:
        b = find(R, p["x"])
        for sec in ("even", "odd"):
            c6 = max(c6, max(abs(float(p[sec]["mu"][k]) - float(b[sec]["mu"][k])) for k in range(NLOW)))
    ctl["C6"] = c6
    if c6 > 1e-50 or not P: fail.append(f"C6 {c6:.1e}")
    c7 = max([v for r in R if "c7" in r for v in r["c7"].values()] or [float("inf")]); ctl["C7"] = c7
    if c7 > 1e-8: fail.append(f"C7 {c7:.1e}")
    targets = sorted(Z["zeta"] + Z["L_chi3"])
    T = tracks(R, targets)
    xmax = float(R[-1]["x"])
    lasting = sorted([t for t in T if abs(t["end"] - xmax) < 1e-9], key=lambda t: t["zero"])
    K = len(lasting)
    T1 = K >= 3 and [round(t["zero"], 6) for t in lasting] == [round(g, 6) for g in targets[:K]] and \
        all(lasting[i]["start"] <= lasting[i + 1]["start"] for i in range(K - 1))
    top = max((t["zero"] for t in lasting), default=None)
    gap = top is not None and any(g < top and g not in [t["zero"] for t in lasting] for g in targets)
    order = any(lasting[i]["start"] > lasting[i + 1]["start"] for i in range(K - 1))
    release = any(t["levels"] >= RELEASE_MIN and abs(t["end"] - xmax) > 1e-9 for t in T)
    RT1 = gap or order or release
    S = {sec: slide(R, sec, g1) for sec in ("even", "odd")}
    T2 = all(S[s]["n"] >= 20 and S[s]["a"] and S[s]["b"] for s in S)
    RT2 = any(S[s]["n"] >= 20 and (not S[s]["a"] or not S[s]["b"]) for s in S)
    door = []
    for r in R:
        e = [float(t) for t in r["even"]["mu"]]; o = [float(t) for t in r["odd"]["mu"]]
        allm = sorted([(t, "even") for t in e] + [(t, "odd") for t in o])
        door.append({"x": float(r["x"]), "mu1": allm[0][0], "mu2": allm[1][0], "ground": allm[0][1], "e1": e[0], "o1": o[0]})
    T3 = all(q["ground"] == "even" and q["mu2"] - q["mu1"] >= 0.01 * abs(q["mu1"]) for q in door)
    RT3 = any(q["o1"] < 0.99 * q["e1"] or q["mu2"] - q["mu1"] < 1e-6 * abs(q["mu1"]) for q in door)
    verdict = ("inconclusive (control failed: " + "; ".join(fail) + ")") if fail else \
        ("positive" if (T1 and T2 and T3) else ("negative" if (RT1 or RT2 or RT3) else "inconclusive"))
    json.dump({"controls": ctl, "fail": fail, "verdict": verdict, "T1": T1, "T2": T2, "T3": T3, "RT1": RT1, "RT2": RT2, "RT3": RT3,
               "gap": gap, "order": order, "release": release, "tracks": T, "lasting": lasting, "slide": S, "door": door, "g1": g1},
              open(os.path.join(rdir, "data", "analysis.json"), "w"), indent=1)
    lam0 = float(R[0]["pf"]["lam"][0])
    plateau = [float(r["x"]) for r in R if abs(float(r["pf"]["lam"][0]) - lam0) <= 0.2 * lam0]
    ratio = [float(r["pf"]["lam"][1]) / float(r["pf"]["lam"][0]) for r in R]
    nc = [(float(R[k]["x"]), round(ratio[k], 4)) for k in range(1, len(R) - 1) if ratio[k] < ratio[k - 1] and ratio[k] <= ratio[k + 1]]
    Ls = [f"# rung_minus3 — results (2026-11-12)", "", f"VERDICT: {verdict}", "",
          "Controls: " + ", ".join(f"{k} {v:.1e}" for k, v in ctl.items()) + (" (PASS)" if not fail else " (FAIL)"), "",
          f"T1 {T1} (lasting locks K = {K}: {[round(t['zero'], 4) for t in lasting]}; first targets {[round(g, 4) for g in targets[:max(K, 6)]]}); "
          f"T2 {T2}; T3 {T3}. RT1 {RT1} (gap {gap}, order {order}, release {release}); RT2 {RT2}; RT3 {RT3}.", "",
          f"γ₁ = {g1:.10f}; L(χ₋₃) zeros < 40: {[round(t, 4) for t in Z['L_chi3']]}.", "",
          "Lasting locks (zero: onset): " + ", ".join(f"{t['zero']:.4f}: {t['start']:.2f}" for t in lasting), "",
          "All persistent locks: " + ", ".join(f"{t['zero']:.4f} [{t['start']:.2f}, {t['end']:.2f}]" for t in sorted(T, key=lambda t: t['start'])), "",
          "Door series: " + "; ".join(f"{s}: {S[s]['n']} levels in D, d > 0 {S[s]['a']}, not increasing {S[s]['b']}, C {S[s]['C_min']:.3g} … {S[s]['C_max']:.3g}"
                                      for s in S if S[s]["n"]), "",
          f"Door ground state even at every level: {all(q['ground'] == 'even' for q in door)}; min μ₂/μ₁ {min(q['mu2'] / q['mu1'] for q in door):.3g}.", "",
          f"Photon-free plateau (λ₁ within 20% of its value at x = 2): {plateau[0]:.2f} … {plateau[-1]:.2f} ({len(plateau)} levels); "
          f"local minima of λ₂/λ₁ (near-crossings): {nc[:12]}.", "",
          "| level | primes entering (weight 1 + χ₋₃) | λ₁ pf ℚ(√−3) | λ₁ pf ℚ(i) | μ₁ even ℚ(√−3) | μ₁ odd ℚ(√−3) | d even |", "|---|---|---|---|---|---|---|"]
    for n in range(2, 21):
        r = find(R, f"{n:.3f}")
        if r is None: continue
        b = next((x for x in BL2 if x["rung"] == 2 and abs(float(x["x"]) - n) < 1e-9), None)
        ent = [f"{m}({w})" for m, w in r["primes"].items() if n - 1 < int(m) < n] if n > 2 else []
        zs = r["even"]["zeros"][0]; d = (min(zs, key=lambda t: abs(t - g1)) - g1) if zs else float("nan")
        Ls.append(f"| {n} | {', '.join(ent) or '—'} | {float(r['pf']['lam'][0]):.4e} | {float(b['lam'][0]) if b else float('nan'):.4e} | "
                  f"{float(r['even']['mu'][0]):.4e} | {float(r['odd']['mu'][0]):.4e} | {d:.3e} |")
    open(os.path.join(rdir, "RESULTS.md"), "w").write("\n".join(Ls) + "\n")
    print(f"VERDICT: {verdict}", flush=True)

if __name__ == "__main__":
    cmd = sys.argv[1]
    if cmd == "zeros": stage_zeros(sys.argv[2])
    elif cmd == "run":
        stage_run(sys.argv[2], sys.argv[3], sys.argv[4], int(sys.argv[5]), int(sys.argv[6]), int(sys.argv[7]), int(sys.argv[8]),
                  sys.argv[9].split(","))
    elif cmd == "analyze": stage_analyze(*sys.argv[2:10])
