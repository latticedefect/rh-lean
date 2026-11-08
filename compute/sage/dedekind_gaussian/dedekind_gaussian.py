"""dedekind_gaussian_ladder (registered: compute/receipts/2026-11-08_dedekind_gaussian_ladder/proposal.md).
The pole-free Weil form of zeta_{Q(i)} = zeta * L(., chi_{-4}) on even windows at the levels x = 3 .. 12, against zeta's, in
widen_budget's plain even Legendre basis (exact autocorrelation cache, exact w-space archimedean term).

L(s, chi_{-4}) is odd with conductor 4: k_chi(t) = Re psi(3/4 + it/2) + log 4 - log pi. In w-space (f = g * g, f(a v) = a F(v)):
  (i)  (1/pi) int_0^inf |ghat|^2 k_chi = -(gamma + log pi - log 4 + log(1 - e^{-4a})) f(0)
                                          + 2 int_0^{2a} (f(0) e^{-2y} - e^{-3y/2} f(y)) / (1 - e^{-2y}) dy
       (widen_budget's formula with e^{-y/2} -> e^{-3y/2} and the constant + log 4);
  (ii) from k_chi - k = pi sech(pi t) + log 4:  arch_chi = arch + log 4 * f(0) + int_0^{2a} f(y) sech(y/2) dy.
Primes: the zeta comb Pr[m] of widen_budget, m < x, with weights 1 (zeta), chi(m) (L), 1 + chi(m) (zeta_{Q(i)}).

Usage (from the repository root, `sage -python`):
  dedekind_gaussian.py check <check.json>                                   k_chi - k - pi sech(pi t) - log 4 at 20 points
  dedekind_gaussian.py run <cache.json> <out.jsonl> <J,..> <dps,..> <N> <x,..>   one row per (x, J, dps)
  dedekind_gaussian.py report <out.jsonl> <check.json> <tables.md>          tables and the registered verdict
"""
import sys, os, json, time
from multiprocessing import get_context

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', 'widen_budget'))
import widen_budget as wb   # read end to end; used unchanged: _load, gl_nodes, legendre_vals, level, cmin

NPROC = 14
ZETA_REF = {3: 9.451e-4, 4: 9.855e-8, 5: 3.126e-12, 6: 8.182e-17}   # widen_budget RESULTS.md, lambda at levels 3..6
CONV = 5e-4

def chi4(m):
    return 0 if m % 2 == 0 else (1 if m % 4 == 1 else -1)

# ---------------------------------------------------------------- check: the k_chi - k identity (mpmath)
def stage_check(out):
    import mpmath as mp
    mp.mp.dps = 50
    pts = [mp.mpf(0)] + [mp.mpf(37) / 100 + mp.mpf(21) / 10 * i for i in range(19)]
    rows = []
    for t in pts:
        kc = mp.re(mp.digamma(mp.mpf(3) / 4 + 1j * t / 2)) + mp.log(4) - mp.log(mp.pi)
        k = mp.re(mp.digamma(mp.mpf(1) / 4 + 1j * t / 2)) - mp.log(mp.pi)
        rows.append({"t": mp.nstr(t, 10), "k_chi": mp.nstr(kc, 20), "k": mp.nstr(k, 20),
                     "resid": mp.nstr(kc - k - mp.pi * mp.sech(mp.pi * t) - mp.log(4), 5)})
    mx = max(abs(mp.mpf(r["resid"])) for r in rows)
    json.dump({"dps": 50, "max_abs_resid": mp.nstr(mx, 5), "rows": rows}, open(out, "w"), indent=1)
    print(f"check: max |k_chi - k - pi sech(pi t) - log 4| = {mp.nstr(mx, 5)}", flush=True)

# ---------------------------------------------------------------- run: matrices and minima (mpmath)
def arch_chi_mats(mp, data, nodes, xint, J, G, Ar):
    """arch_chi two ways: (i) w-space with e^{-3y/2}; (ii) Ar + log 4 * G + sech matrix."""
    a = mp.log(mp.mpf(xint)) / 2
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
    C0 = -(mp.euler + mp.log(mp.pi) - mp.log(4) + mp.log(-mp.expm1(-4 * a)))
    A1 = mp.matrix(J, J); A2 = mp.matrix(J, J)
    for i in range(J):
        for j in range(i, J):
            f0, leg = data[(i, j)]
            v1 = a * (f0 * (mu0 + C0) + mp.fsum(leg[k] * nu[k] for k in range(len(leg))))
            S = a * a * (f0 * s0 + mp.fsum(leg[k] * sg[k] for k in range(len(leg))))
            v2 = Ar[i, j] + mp.log(4) * G[i, j] + S
            A1[i, j] = A1[j, i] = v1
            A2[i, j] = A2[j, i] = v2
    return A1, A2

def _task(task):
    import mpmath as mp
    cache, xint, J, dps, N = task
    mp.mp.dps = dps
    t0 = time.time()
    data = wb._load(cache, mp, J)
    nodes = wb.gl_nodes(mp, N)
    L = wb.level(mp, data, nodes, xint, J, mp.mpf(1))
    G, Ar, Pr, c = L["G"], L["Ar"], L["Pr"], L["c"]
    A1, A2 = arch_chi_mats(mp, data, nodes, xint, J, G, Ar)
    Wz = Ar.copy()
    Wchi = A1.copy()
    for m, M in Pr.items():
        Wz += M
        if chi4(m): Wchi += chi4(m) * M
    WK = Wz + Wchi
    lam = wb.cmin(mp, Wz, G, c)[0]
    lamK = wb.cmin(mp, WK, G, c)[0]
    Lc = mp.cholesky(G); Li = mp.inverse(Lc)
    B = Li * Wchi * Li.T; B = (B + B.T) / 2
    lamchi = sorted(mp.eigsy(B, eigvals_only=True))[0]
    scale = max(abs(A1[i, j]) for i in range(J) for j in range(J))
    two = max(abs(A1[i, j] - A2[i, j]) for i in range(J) for j in range(J)) / scale
    return {"x": xint, "J": J, "dps": dps, "N": N, "primes": sorted(Pr.keys()),
            "chi": {str(m): chi4(m) for m in sorted(Pr.keys())},
            "lam": mp.nstr(lam, 30), "lamK": mp.nstr(lamK, 30), "lamchi": mp.nstr(lamchi, 30),
            "archchi_twoways_rel": mp.nstr(two, 5), "wall_s": round(time.time() - t0, 1)}

def stage_run(cache, out, Js, dpss, N, xs):
    tasks = [(cache, x, J, d, N) for x in xs for (J, d) in [(J, d) for J in Js for d in dpss]]
    tasks.sort(key=lambda t: -(t[2] * t[3]))
    t0 = time.time()
    with get_context('spawn').Pool(min(NPROC, len(tasks))) as pool, open(out, "a") as f:
        for r in pool.imap_unordered(_task, tasks, chunksize=1):
            f.write(json.dumps(r) + "\n"); f.flush()
            print(f"x={r['x']} J={r['J']} dps={r['dps']}: lam {float(r['lam']):.4e} lamK {float(r['lamK']):.4e} "
                  f"lamchi {float(r['lamchi']):.4e} twoways {r['archchi_twoways_rel']} ({r['wall_s']}s; {time.time() - t0:.0f}s)",
                  flush=True)

# ---------------------------------------------------------------- report and registered verdict
def stage_report(out, chk, md):
    R = [json.loads(l) for l in open(out) if l.strip()]
    C = json.load(open(chk))
    xs = sorted({r["x"] for r in R})
    get = lambda x, J, d: next((r for r in R if r["x"] == x and r["J"] == J and r["dps"] == d), None)
    rel = lambda u, v: abs(u - v) / max(abs(v), 1e-300)
    rows, conv, ctrl_fail, notes = [], {}, [], []
    two_max = max(float(r["archchi_twoways_rel"]) for r in R)
    if two_max > 1e-20: ctrl_fail.append(f"arch_chi two ways differ by {two_max:.1e}")
    if float(C["max_abs_resid"]) > 1e-30: ctrl_fail.append(f"k_chi identity residual {C['max_abs_resid']}")
    for x in xs:
        a, b, h = get(x, 80, 100), get(x, 60, 100), get(x, 80, 150)
        if not (a and b and h):
            rows.append((x, None)); conv[x] = False; continue
        lam, lamK, lamchi = float(h["lam"]), float(h["lamK"]), float(h["lamchi"])
        dJ = max(rel(float(a["lam"]), float(b["lam"])), rel(float(a["lamK"]), float(b["lamK"])))
        dd = max(rel(float(a["lam"]), lam), rel(float(a["lamK"]), lamK))
        conv[x] = dJ <= CONV and dd <= CONV
        if conv[x] and lamK < lam * (1 - CONV): ctrl_fail.append(f"x={x}: lamK < lam")
        if x in ZETA_REF and conv[x] and rel(lam, ZETA_REF[x]) > 5e-4 * 10:
            ctrl_fail.append(f"x={x}: lam {lam:.4e} vs widen_budget {ZETA_REF[x]:.4e}")
        rows.append((x, dict(lam=lam, lamK=lamK, lamchi=lamchi, ratio=lamK / lam if lam != 0 else float("inf"),
                             dJ=dJ, dd=dd, conv=conv[x], primes=h["primes"], chi=h["chi"])))
    convx = [x for x in xs if conv[x]]
    needed = all(conv.get(x, False) for x in (3, 4, 5, 6))
    holds = needed and all(d["lamK"] >= 10 * d["lam"] > 0 for x, d in rows if d and d["conv"])
    refuted = any(d["lamK"] < 10 * d["lam"] for x, d in rows if d and d["conv"])
    if ctrl_fail: verdict = "inconclusive (control failed: " + "; ".join(ctrl_fail) + ")"
    elif holds: verdict = "positive"
    elif refuted: verdict = "negative"
    else: verdict = "inconclusive"
    out_lines = [f"VERDICT-RULE: {verdict}",
                 f"converged levels: {convx}; arch_chi two ways max rel diff {two_max:.1e}; k_chi identity max residual "
                 f"{C['max_abs_resid']}; level-3 hand bound 2 lam(3) + log 4 - sqrt2 log 2 = "
                 f"{(2 * rows[0][1]['lam'] + 1.3862943611198906 - 0.9802581434685472) if rows and rows[0][1] else float('nan'):.6f}",
                 "",
                 "| x | primes m < x (χ₋₄) | λ(x) ζ | λ^K(x) ℚ(i) | λ^K/λ | λ^χ(x) L alone | ΔJ 60→80 | Δdps 100→150 | converged |",
                 "|---:|---|---:|---:|---:|---:|---:|---:|---|"]
    for x, d in rows:
        if d is None:
            out_lines.append(f"| {x} | missing rows | | | | | | | no |"); continue
        pr = ", ".join(f"{m}({d['chi'][str(m)]:+d})" for m in d["primes"])
        out_lines.append(f"| {x} | {pr} | {d['lam']:.4e} | {d['lamK']:.4e} | {d['ratio']:.3e} | {d['lamchi']:.4e} | "
                         f"{d['dJ']:.1e} | {d['dd']:.1e} | {'yes' if d['conv'] else 'no'} |")
    open(md, "w").write("\n".join(out_lines) + "\n")
    print("\n".join(out_lines))

if __name__ == "__main__":
    cmd = sys.argv[1]
    if cmd == "check": stage_check(sys.argv[2])
    elif cmd == "run":
        stage_run(sys.argv[2], sys.argv[3], [int(v) for v in sys.argv[4].split(",")], [int(v) for v in sys.argv[5].split(",")],
                  int(sys.argv[6]), [int(v) for v in sys.argv[7].split(",")])
    elif cmd == "report": stage_report(sys.argv[2], sys.argv[3], sys.argv[4])
