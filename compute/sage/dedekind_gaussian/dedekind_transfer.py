"""dedekind_transfer (registered: compute/receipts/2026-11-08_dedekind_transfer/proposal.md).
widen_budget's transfer candidates K2 (projection monotonicity) and K3 (gap absorption) for the zeta_{Q(i)} = zeta * L(., chi_{-4})
form: widen_budget._task's computation with A0 replaced by A0K = Arch + ArchChi + sum_{m<x} (1 + chi(m)) Pr_m (mode K), or unchanged
(mode Z, the zeta reproduction control).

Usage (from the repository root, `sage -python`):
  dedekind_transfer.py run <cache.json> <out.jsonl> <J,..> <dps,..> <N> <mode K|Z> <n,..>     one row per (n, J, dps)
  dedekind_transfer.py report <K.jsonl> <Z.jsonl> <wb.jsonl> <ladder.jsonl> <tables.md>       tables and the registered verdict
"""
import sys, os, json, time
from fractions import Fraction
from multiprocessing import get_context

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', 'widen_budget'))
sys.path.insert(0, HERE)
import widen_budget as wb          # read end to end; used unchanged: _load, gl_nodes, legendre_vals, level, msum, qf, cmin, a0_spec, mangoldt
import dedekind_gaussian as dg     # used unchanged: arch_chi_mats, chi4

NPROC = 14

def levelK(mp, data, nodes, x, J, mode, lit=None):
    """widen_budget.level, with the Q(i) archimedean term and prime weights in mode K."""
    L = wb.level(mp, data, nodes, x, J, mp.mpf(1), lit=lit)
    if mode == "Z":
        return L
    A1, _ = dg.arch_chi_mats(mp, data, nodes, x, J, L["G"], L["Ar"])
    L["Ar"] = L["Ar"] + A1
    L["Pr"] = {m: (1 + dg.chi4(m)) * M for m, M in L["Pr"].items()}
    if L["lit"] is not None:
        L["lit"] = (1 + dg.chi4(lit)) * L["lit"]
    return L

def _task(task):
    """widen_budget._task with levelK in place of level (mode K) or unchanged (mode Z)."""
    import mpmath
    mp = mpmath
    cache, n, J, dps, N, mode = task
    mp.mp.dps = dps
    t0 = time.time()
    data = wb._load(cache, mp, J)
    nodes = wb.gl_nodes(mp, N)
    Ln = levelK(mp, data, nodes, n, J, mode)
    Lm = levelK(mp, data, nodes, n + 1, J, mode, lit=n + 1)
    nf = lambda t: mp.nstr(t, 30)
    wnew = (1 + dg.chi4(n)) if mode == "K" else 1
    res = {"n": n, "J": J, "dps": dps, "N": N, "mode": mode, "new_is_pp": bool(wb.mangoldt(n)),
           "new_active": bool(wb.mangoldt(n)) and wnew != 0, "chi_n": dg.chi4(n)}
    A0n = Ln["Ar"] + wb.msum(mp, J, Ln["Pr"].values())
    A0m = Lm["Ar"] + wb.msum(mp, J, Lm["Pr"].values())
    En = wb.cmin(mp, A0n, Ln["G"], Ln["c"])
    Em, v = wb.cmin(mp, A0m, Lm["G"], Lm["c"], vec=True)
    lam_n, lam_m = En[0], Em[0]
    res.update(lam_n=nf(lam_n), lam_n1=nf(En[1]), lam_m=nf(lam_m), lam_m1=nf(Em[1]))
    old_m = wb.msum(mp, J, [M for m, M in Lm["Pr"].items() if m < n])
    new_m = Lm["Pr"].get(n)
    E_arch = wb.qf(v, Lm["Ar"], v); E_old = wb.qf(v, old_m, v)
    E_new = wb.qf(v, new_m, v) if new_m is not None else mp.mpf(0)
    E_lit = wb.qf(v, Lm["lit"], v) if Lm["lit"] is not None else mp.mpf(0)
    norm = wb.qf(v, Lm["G"], v); cpole = (Lm["c"].T * v)[0]
    an, am = Ln["a"], Lm["a"]
    X = mp.matrix(J, J)
    for u, w in nodes:
        Pu = wb.legendre_vals(mp, u, 2 * J); Pv = wb.legendre_vals(mp, u * an / am, 2 * J)
        for i in range(J):
            wi = w * Pu[2 * i]
            for k in range(J): X[i, k] += wi * Pv[2 * k]
    X = an * X
    Gn = Ln["G"]; cn = Ln["c"]
    Gi = mp.inverse(Gn)
    Gic = Gi * cn; den = (cn.T * Gic)[0]
    GiX = Gi * X
    corr = Gic * (cn.T * GiX) / den
    Pm = GiX - corr
    hcoef = Pm * v
    old_n = wb.msum(mp, J, list(Ln["Pr"].values()))
    Arch_h = wb.qf(hcoef, Ln["Ar"], hcoef); Old_h = wb.qf(hcoef, old_n, hcoef); Wn_h = wb.qf(hcoef, A0n, hcoef)
    h2 = wb.qf(hcoef, Gn, hcoef); hpole = (cn.T * hcoef)[0]
    d_arch = E_arch - Arch_h; d_old = E_old - Old_h
    ident = lam_m - (Wn_h + d_arch + d_old + E_new)
    active = new_m is not None and E_new != 0
    res.update(E_arch=nf(E_arch), E_old=nf(E_old), E_new=nf(E_new), E_lit=nf(E_lit), g0_norm=nf(norm),
               g0_pole=nf(cpole), split_resid=nf(lam_m - (E_arch + E_old + E_new)),
               h_norm2=nf(h2), h_pole=nf(hpole), Arch_h=nf(Arch_h), Old_h=nf(Old_h), Wn_h=nf(Wn_h),
               d_arch=nf(d_arch), d_old=nf(d_old), identity_resid=nf(ident),
               rho=nf(-E_new / d_arch) if active else None,
               kappa=nf(max(mp.mpf(0), -E_new) / lam_n) if active else None,
               cancel=nf(abs(lam_m) / max(abs(d_arch), abs(d_old), abs(E_new))))
    D = A0m - Pm.T * A0n * Pm; D = (D + D.T) / 2
    K3 = A0m - Pm.T * (A0n - lam_n * Gn) * Pm; K3 = (K3 + K3.T) / 2
    eD = wb.cmin(mp, D, Lm["G"], Lm["c"]); e3 = wb.cmin(mp, K3, Lm["G"], Lm["c"])
    res.update(K2_min=nf(eD[0]), K2_max=nf(eD[-1]), K3_min=nf(e3[0]))
    for tag, A0, L in (("n", A0n, Ln), ("m", A0m, Lm)):
        mu, R = wb.a0_spec(mp, A0, L["G"], L["c"])
        res.update({f"mu0_{tag}": nf(mu[0]), f"mu1_{tag}": nf(mu[1]), f"nneg_{tag}": sum(1 for t in mu if t < 0),
                    f"R_{tag}": nf(R), f"onep2R_{tag}": nf(1 + 2 * R)})
    res["wall_s"] = round(time.time() - t0, 1)
    return res

def stage_run(cache, out, Js, dpss, N, mode, ns):
    tasks = [(cache, n, J, d, N, mode) for d in dpss for J in Js for n in ns]
    tasks.sort(key=lambda t: -(t[2] ** 3 * t[3] * (1 + t[1] / 20)))
    t0 = time.time()
    with get_context('spawn').Pool(min(NPROC, len(tasks))) as pool, open(out, "a") as f:
        for r in pool.imap_unordered(_task, tasks):
            f.write(json.dumps(r) + "\n"); f.flush()
            print(f"[{time.time() - t0:6.0f}s] {r['mode']} n={r['n']:>2} J={r['J']} dps={r['dps']} lam_n {float(r['lam_n']):+.4e} "
                  f"lam_n+1 {float(r['lam_m']):+.4e} E_new {float(r['E_new']):+.3e} d_arch {float(r['d_arch']):+.3e} "
                  f"K2 {float(r['K2_min']):+.4e} K3 {float(r['K3_min']):+.4e} nneg {r['nneg_m']} ({r['wall_s']}s)", flush=True)

# ---------------------------------------------------------------- report and registered verdict
def stage_report(kf, zf, wbf, ladf, md):
    import mpmath as mp
    mp.mp.dps = 60
    K = [json.loads(l) for l in open(kf)]
    Z = [json.loads(l) for l in open(zf)]
    WB = [json.loads(l) for l in open(wbf)]
    LAD = [json.loads(l) for l in open(ladf)]
    get = lambda R, n, J, d: next((r for r in R if r["n"] == n and r["J"] == J and r["dps"] == d), None)
    F = lambda r, k: mp.mpf(r[k]) if r.get(k) is not None else None
    def stat(n, k):
        H, LJ, LD = get(K, n, 80, 150), get(K, n, 60, 150), get(K, n, 80, 100)
        if not (H and LJ and LD) or H.get(k) is None: return None
        h, lj, ld = F(H, k), F(LJ, k), F(LD, k)
        dis = max(abs(h - lj), abs(h - ld))
        rel = dis / abs(h) if h != 0 else (mp.mpf(0) if dis == 0 else mp.inf)
        return {"v": h, "dis": dis, "rel": rel, "conv": rel < 5e-4, "sign": abs(h) > 10 * dis}
    ns = sorted({r["n"] for r in K if get(K, r["n"], 80, 150) and get(K, r["n"], 60, 150) and get(K, r["n"], 80, 100)})
    ctrl = []
    # control 1: zeta reproduction against widen_budget
    zmax = mp.mpf(0)
    for r in Z:
        w = next((s for s in WB if s["n"] == r["n"] and s["J"] == r["J"] and s["dps"] == r["dps"] and s["comb"] == "1"), None)
        if w is None: ctrl.append(f"no widen_budget row for n={r['n']}"); continue
        for k in ("K2_min", "K3_min", "lam_n", "lam_m"):
            zmax = max(zmax, abs(F(r, k) - F(w, k)) / abs(F(w, k)))
    if zmax > 1e-20: ctrl.append(f"zeta reproduction rel {mp.nstr(zmax, 3)}")
    # control 2: residuals in every Q(i) row
    rmax = mp.mpf(0)
    for r in K:
        lit = F(r, "E_lit"); lit = mp.mpf(0) if mp.isnan(lit) else abs(lit)
        rmax = max(rmax, lit, abs(F(r, "split_resid")), abs(F(r, "identity_resid")), abs(F(r, "g0_pole")),
                   abs(F(r, "h_pole")), abs(F(r, "g0_norm") - 1))
    if rmax > 1e-40: ctrl.append(f"residuals {mp.nstr(rmax, 3)}")
    # control 3: lamK(n+1) against dedekind_gaussian_ladder
    lmax = mp.mpf(0)
    for n in ns:
        r = get(K, n, 80, 150)
        l = next((s for s in LAD if s["x"] == n + 1 and s["J"] == 80 and s["dps"] == 150), None)
        if l is not None:
            lmax = max(lmax, abs(F(r, "lam_m") - mp.mpf(l["lamK"])) / abs(mp.mpf(l["lamK"])))
    if lmax > 1e-20: ctrl.append(f"ladder reproduction rel {mp.nstr(lmax, 3)}")
    f = lambda v, k=4: mp.nstr(v, k) if v is not None else "—"
    T = ["| n | χ₋₄(n) | new term | λK(n) | λK(n+1) | E_arch | E_old | E_new | W_n(h) | ‖h‖² | Δ_arch | Δ_old | ρ_n | "
         "λmin K2 | rel K2 | λmin K3 | rel K3 | #neg A0K | R(n+1) |", "|" + "---|" * 19]
    tests = {"K2": [], "K3": []}
    for n in ns:
        S = {k: stat(n, k) for k in ("lam_n", "lam_m", "E_arch", "E_old", "E_new", "Wn_h", "h_norm2", "d_arch", "d_old",
                                      "rho", "K2_min", "K3_min", "R_m")}
        H = get(K, n, 80, 150)
        v = lambda k: S[k]["v"] if S[k] else None
        rl = lambda k: S[k]["rel"] if S[k] else None
        for kk, q in (("K2", "K2_min"), ("K3", "K3_min")):
            s = S[q]
            if s and (s["conv"] or s["sign"]):
                tests[kk].append((n, "refuted" if (s["sign"] and s["v"] < 0) else ("holds" if (s["sign"] and s["v"] >= 0) else "undecided"), s["v"]))
        T.append(f"| {n} | {H['chi_n']:+d} | {'active' if H['new_active'] else ('inert' if H['new_is_pp'] else 'none')} | "
                 f"{f(v('lam_n'))} | {f(v('lam_m'))} | {f(v('E_arch'))} | {f(v('E_old'))} | {f(v('E_new'))} | {f(v('Wn_h'))} | "
                 f"{f(v('h_norm2'))} | {f(v('d_arch'))} | {f(v('d_old'))} | {f(v('rho'))} | {f(v('K2_min'))} | {f(rl('K2_min'), 2)} | "
                 f"{f(v('K3_min'))} | {f(rl('K3_min'), 2)} | {H['nneg_m']} | {f(v('R_m'), 6)} |")
    def consec_hold(L):
        if not L or any(t[1] != "holds" for t in L): return False
        nn = [t[0] for t in L]; best = run = 1
        for a, b in zip(nn, nn[1:]):
            run = run + 1 if b == a + 1 else 1; best = max(best, run)
        return best >= 3
    k2r = any(t[1] == "refuted" for t in tests["K2"]); k3r = any(t[1] == "refuted" for t in tests["K3"])
    if ctrl: verdict = "inconclusive (control failed: " + "; ".join(ctrl) + ")"
    elif consec_hold(tests["K3"]) or consec_hold(tests["K2"]): verdict = "positive"
    elif k2r and k3r: verdict = "negative"
    else: verdict = "inconclusive"
    summ = lambda k: (f"{k}: tested at n = {[t[0] for t in tests[k]]}; holds {[t[0] for t in tests[k] if t[1] == 'holds']}; "
                      f"refuted {[t[0] for t in tests[k] if t[1] == 'refuted']}; undecided {[t[0] for t in tests[k] if t[1] == 'undecided']}")
    head = [f"VERDICT-RULE: {verdict}",
            f"controls: zeta reproduction max rel {mp.nstr(zmax, 3)} ({len(Z)} rows); Q(i) residual max {mp.nstr(rmax, 3)}; "
            f"ladder reproduction max rel {mp.nstr(lmax, 3)}",
            summ("K2"), summ("K3"), ""]
    zt = ["", "ζ reproduction (mode Z, J = 80, dps 150) against widen_budget:", "",
          "| n | K2 here | K2 widen_budget | K3 here | K3 widen_budget |", "|---|---|---|---|---|"]
    for r in sorted(Z, key=lambda r: r["n"]):
        w = next((s for s in WB if s["n"] == r["n"] and s["J"] == r["J"] and s["dps"] == r["dps"] and s["comb"] == "1"), None)
        if w: zt.append(f"| {r['n']} | {f(F(r, 'K2_min'), 12)} | {f(F(w, 'K2_min'), 12)} | {f(F(r, 'K3_min'), 12)} | {f(F(w, 'K3_min'), 12)} |")
    txt = head + T + zt
    open(md, "w").write("\n".join(txt) + "\n")
    print("\n".join(txt))

if __name__ == "__main__":
    cmd = sys.argv[1]
    if cmd == "run":
        stage_run(sys.argv[2], sys.argv[3], [int(t) for t in sys.argv[4].split(",")], [int(t) for t in sys.argv[5].split(",")],
                  int(sys.argv[6]), sys.argv[7], [int(t) for t in sys.argv[8].split(",")])
    elif cmd == "report": stage_report(sys.argv[2], sys.argv[3], sys.argv[4], sys.argv[5], sys.argv[6])
