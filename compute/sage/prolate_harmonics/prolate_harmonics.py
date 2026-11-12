"""prolate_harmonics (registered: compute/receipts/2026-11-12_prolate_harmonics/proposal.md, commit 8ea9009d).
On door_ground_states' stored states: correlation of the four lowest states (both parities merged) with the prolate spheroidal
functions S_n(a*Omega, tau/Omega) inside the band, the band Omega* that fits best, the node band, and the concentration
eigenvalues of the sinc kernel beside the margins. Float64 (numpy, scipy). Reads only stored data.

Uses unchanged (read end to end): door_ground_states.ghat (the transform of a stored eigenvector, cosine or sine).

Usage (repository root, `sage -python`):
  prolate_harmonics.py run <door ladder.jsonl> <door conv.jsonl> <out.json>      every level, parallel
  prolate_harmonics.py analyze <out.json> <receipt dir>                           controls, verdict, RESULTS.md
"""
import sys, os, json, time
from multiprocessing import get_context
import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', 'door_ground_states'))
sys.path.insert(0, os.path.join(HERE, '..', 'breathing_ladder'))
import door_ground_states as dgs

NPROC = 14
GAMMA1 = {1: 14.134725141734695, 2: 6.020948904697597}
NPTS = 199
SCAN = [round(0.80 + 0.01 * k, 2) for k in range(71)]       # Omega / gamma_1
C_MIN = 4.0

def S(n, c, eta):
    from scipy.special import pro_ang1
    return pro_ang1(0, n, c, eta)[0]

def gh_signed(a, v, par, tau):
    g = dgs.ghat(a, v, par, np.abs(tau))
    return g * (np.sign(tau) if par else 1.0)

def corr(u, w):
    return float(abs(np.dot(u, w)) / np.sqrt(np.dot(u, u) * np.dot(w, w)))

def states(row):
    st = sorted([(float(row[s]["mu"][k]), s, k) for s in ("even", "odd") for k in range(4)])[:4]
    return [{"mu": m, "sector": s, "k": k, "par": 0 if s == "even" else 1} for (m, s, k) in st]

def rho(a, g1, st, row, n, Om, T, npts=NPTS):
    tau = np.linspace(-T, T, npts)
    v = row[st["sector"]]["vec"][st["k"]]
    return corr(gh_signed(a, v, st["par"], tau), S(n, a * Om, tau / Om))

def eta1(c):
    """the positive zero of S_2(c, .) in (0, 1)."""
    from scipy.optimize import brentq
    xs = np.linspace(1e-6, 0.999, 2000); f = S(2, c, xs)
    k = np.nonzero(np.sign(f[:-1]) * np.sign(f[1:]) < 0)[0]
    return float(brentq(lambda t: S(2, c, t), xs[k[0]], xs[k[0] + 1])) if len(k) else None

def node_band(a, g1, st3, row):
    zs = [z for z in row[st3["sector"]]["zeros"][st3["k"]] if z < g1 - 0.05]
    if st3["par"] != 0 or not zs: return None
    t1 = zs[0]
    from scipy.optimize import brentq
    f = lambda Om: Om * (eta1(a * Om) or np.nan) - t1
    grid = np.linspace(0.5 * g1, 2.0 * g1, 61); vals = [f(o) for o in grid]
    for i in range(len(grid) - 1):
        if np.isfinite(vals[i]) and np.isfinite(vals[i + 1]) and vals[i] * vals[i + 1] < 0:
            return float(brentq(f, grid[i], grid[i + 1]) / g1)
    return None

def conc(c, nn=200, nlow=4):
    """eigenvalues of the sinc kernel sin(c(u-v))/(pi(u-v)) on [-1, 1], descending (Gauss-Legendre, nn nodes)."""
    from numpy.polynomial import legendre as Lg
    x, w = Lg.leggauss(nn)
    D = x[:, None] - x[None, :]
    with np.errstate(invalid="ignore", divide="ignore"):
        K = np.where(np.abs(D) < 1e-15, c / np.pi, np.sin(c * D) / (np.pi * D))
    A = np.sqrt(w)[:, None] * K * np.sqrt(w)[None, :]
    return sorted(np.linalg.eigvalsh(A), reverse=True)[:nlow]

def _level(task):
    row, src = task
    rung = row["rung"]; a = row["a"]; g1 = GAMMA1[rung]; x = float(row["x"])
    st = states(row)
    out = {"rung": rung, "x": x, "src": src, "a": a, "c1": a * g1, "parity": "".join(s["sector"][0] for s in st),
           "mu": [s["mu"] for s in st]}
    out["rho"] = [rho(a, g1, st[n], row, n, g1, 0.98 * g1) for n in range(4)]
    out["rho_399"] = rho(a, g1, st[0], row, 0, g1, 0.98 * g1, npts=399)
    scan = {}
    for n in range(3):
        vals = [rho(a, g1, st[n], row, n, f * g1, 0.78 * g1) for f in SCAN]
        scan[str(n)] = {"best": SCAN[int(np.argmax(vals))], "max": float(max(vals)), "at_1": float(vals[SCAN.index(1.0)])}
    out["scan"] = scan
    out["node_band"] = node_band(a, g1, st[2], row)
    l200, l300 = conc(a * g1, 200), conc(a * g1, 300)
    out["one_minus_lambda"] = [float(1 - t) for t in l200]
    out["C5"] = float(max(abs(p - q) for p, q in zip(l200, l300)))
    zs = row[st[0]["sector"]]["zeros"][st[0]["k"]]
    if zs and st[0]["par"] == 0:
        z0 = min(zs, key=lambda t: abs(t - g1))
        from scipy.optimize import brentq
        v = row[st[0]["sector"]]["vec"][st[0]["k"]]
        lo, hi = z0 - 1e-3, z0 + 1e-3
        flo, fhi = dgs.ghat(a, v, 0, lo)[0], dgs.ghat(a, v, 0, hi)[0]
        out["C2"] = float(abs(brentq(lambda t: dgs.ghat(a, v, 0, t)[0], lo, hi, xtol=1e-14) - z0)) if flo * fhi < 0 else None
    else:
        out["C2"] = None
    return out

def control_c1():
    """pro_ang1 / pro_cv against the prolate operator in the normalised Legendre basis, c = 3, 6, 9, n = 0..3."""
    from scipy.special import pro_cv
    from numpy.polynomial import legendre as Lg
    worst_ev, worst_f = 0.0, 0.0
    for c in (3.0, 6.0, 9.0):
        for par in (0, 1):
            ks = list(range(par, 80, 2)); N = len(ks)
            Mx = np.zeros((N, N))
            for i, k in enumerate(ks):
                Mx[i, i] = k * (k + 1) + c * c * (2 * k * k + 2 * k - 1) / ((2 * k - 1) * (2 * k + 3))
                if i + 1 < N:
                    off = c * c * (k + 1) * (k + 2) / ((2 * k + 3) * np.sqrt((2 * k + 1) * (2 * k + 5)))
                    Mx[i, i + 1] = Mx[i + 1, i] = off
            E, V = np.linalg.eigh(Mx)
            for j in range(2):
                n = par + 2 * j
                worst_ev = max(worst_ev, abs(E[j] - pro_cv(0, n, c)) / abs(pro_cv(0, n, c)))
                eta = np.linspace(-0.98, 0.98, 199)
                f = sum(V[i, j] * np.sqrt((2 * k + 1) / 2) * Lg.legval(eta, [0] * k + [1]) for i, k in enumerate(ks))
                worst_f = max(worst_f, 1 - corr(f, S(n, c, eta)))
    return worst_ev, worst_f

def stage_run(lad, conv, out):
    R = [json.loads(l) for l in open(lad) if l.strip()]
    C = [json.loads(l) for l in open(conv) if l.strip()]
    tasks = [(r, "J64") for r in R] + [(r, "J80") for r in C]
    t0 = time.time(); res = []
    with get_context('spawn').Pool(NPROC) as pool:
        for k, r in enumerate(pool.imap_unordered(_level, tasks, chunksize=2)):
            res.append(r)
            if k % 50 == 0: print(f"{k + 1}/{len(tasks)} rung {r['rung']} x={r['x']} rho {[round(t, 4) for t in r['rho']]} "
                                  f"best {r['scan']['0']['best']} ({time.time() - t0:.0f}s)", flush=True)
    ev, fw = control_c1()
    json.dump({"rows": res, "C1": {"eig_rel": ev, "func_1_minus_corr": fw}}, open(out, "w"))
    print(f"done {len(res)} rows, C1 {ev:.1e} {fw:.1e} ({time.time() - t0:.0f}s)", flush=True)

def stage_analyze(out, rdir):
    D = json.load(open(out)); R = D["rows"]
    ctl, fail = {}, []
    ctl["C1_eig_rel"] = D["C1"]["eig_rel"]; ctl["C1_func"] = D["C1"]["func_1_minus_corr"]
    if D["C1"]["eig_rel"] > 1e-8 or D["C1"]["func_1_minus_corr"] > 1e-8: fail.append("C1")
    c2 = [r["C2"] for r in R if r["src"] == "J64" and r["C2"] is not None]
    ctl["C2_max"] = max(c2) if c2 else float("inf"); ctl["C2_n"] = len(c2)
    if not c2 or max(c2) > 1e-9: fail.append(f"C2 {ctl['C2_max']:.1e}")
    c3r, c3o = 0.0, 0.0
    for c in [r for r in R if r["src"] == "J80"]:
        b = next(r for r in R if r["src"] == "J64" and r["rung"] == c["rung"] and abs(r["x"] - c["x"]) < 1e-9)
        c3r = max(c3r, max(abs(c["rho"][n] - b["rho"][n]) for n in range(3)))
        c3o = max(c3o, abs(c["scan"]["0"]["best"] - b["scan"]["0"]["best"]))
    ctl["C3_rho"] = c3r; ctl["C3_band"] = c3o
    if c3r > 1e-3 or c3o > 0.01 + 1e-9: fail.append(f"C3 {c3r:.1e} {c3o:.2f}")
    c4 = 0.0
    for rung in (1, 2):
        Rr = sorted([r for r in R if r["src"] == "J64" and r["rung"] == rung], key=lambda r: r["x"])
        for r in Rr[::max(1, len(Rr) // 10)][:10]: c4 = max(c4, abs(r["rho"][0] - r["rho_399"]))
    ctl["C4"] = c4
    if c4 > 1e-4: fail.append(f"C4 {c4:.1e}")
    c5 = max(r["C5"] for r in R); ctl["C5"] = c5
    if c5 > 1e-12: fail.append(f"C5 {c5:.1e}")
    per = {}
    for rung in (1, 2):
        L = [r for r in R if r["src"] == "J64" and r["rung"] == rung and r["c1"] >= C_MIN]
        n = len(L)
        frac = lambda f: sum(1 for r in L if f(r)) / n if n else 0.0
        per[rung] = {"levels": n,
                     "HP1": [frac(lambda r, k=k: r["rho"][k] >= 0.98) for k in range(3)],
                     "HP2": frac(lambda r: abs(r["scan"]["0"]["best"] - 1) <= 0.05 + 1e-9),
                     "RP1": frac(lambda r: r["rho"][0] < 0.9),
                     "RP2": frac(lambda r: abs(r["scan"]["0"]["best"] - 1) > 0.2 + 1e-9)}
    HP1 = all(all(f >= 0.9 for f in per[r]["HP1"]) for r in (1, 2))
    HP2 = all(per[r]["HP2"] >= 0.9 for r in (1, 2))
    RP1 = any(per[r]["RP1"] >= 0.1 for r in (1, 2))
    RP2 = any(per[r]["RP2"] >= 0.1 for r in (1, 2))
    verdict = ("inconclusive (control failed: " + "; ".join(fail) + ")") if fail else \
        ("positive" if (HP1 and HP2) else ("negative" if (RP1 or RP2) else "inconclusive"))
    json.dump({"controls": ctl, "fail": fail, "verdict": verdict, "per_rung": per, "HP1": HP1, "HP2": HP2, "RP1": RP1, "RP2": RP2},
              open(os.path.join(rdir, "data", "analysis.json"), "w"), indent=1)
    Ls = [f"# prolate_harmonics — results (2026-11-12)", "", f"VERDICT: {verdict}", "",
          "Controls: " + ", ".join(f"{k} {v:.1e}" if isinstance(v, float) else f"{k} {v}" for k, v in ctl.items())
          + (" (PASS)" if not fail else " (FAIL)"), "",
          f"HP1 {HP1}, HP2 {HP2}, RP1 {RP1}, RP2 {RP2}.", "",
          "| rung | levels with c₁ ≥ 4 | ρ₀ ≥ 0.98 | ρ₁ ≥ 0.98 | ρ₂ ≥ 0.98 | band within 5% | ρ₀ < 0.9 | band off by > 20% |",
          "|---|---|---|---|---|---|---|---|"]
    for rung in (1, 2):
        p = per[rung]
        Ls.append(f"| {rung} | {p['levels']} | {p['HP1'][0]:.3f} | {p['HP1'][1]:.3f} | {p['HP1'][2]:.3f} | {p['HP2']:.3f} | "
                  f"{p['RP1']:.3f} | {p['RP2']:.3f} |")
    for rung in (1, 2):
        Rr = sorted([r for r in R if r["src"] == "J64" and r["rung"] == rung], key=lambda r: r["x"])
        Ls += ["", f"## Rung {rung} ({'ζ' if rung == 1 else 'ℚ(i)'}), every 10th level", "",
               "| x | c₁ | parity | ρ₀ | ρ₁ | ρ₂ | ρ₃ | Ω*₀/γ₁ | Ω*₁/γ₁ | Ω*₂/γ₁ | node band | μ₁ | 1 − λ₀ | μ₂ | 1 − λ₁ | μ₃ | 1 − λ₂ |",
               "|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|"]
        for r in Rr[::10] + [Rr[-1]]:
            nb = f"{r['node_band']:.3f}" if r["node_band"] else "—"
            Ls.append(f"| {r['x']:.4f} | {r['c1']:.2f} | {r['parity']} | " + " | ".join(f"{t:.4f}" for t in r["rho"]) + " | "
                      + " | ".join(f"{r['scan'][str(n)]['best']:.2f}" for n in range(3)) + f" | {nb} | "
                      + " | ".join(f"{r['mu'][n]:.3e} | {r['one_minus_lambda'][n]:.3e}" for n in range(3)) + " |")
    open(os.path.join(rdir, "RESULTS.md"), "w").write("\n".join(Ls) + "\n")
    print(f"VERDICT: {verdict}", flush=True)

if __name__ == "__main__":
    cmd = sys.argv[1]
    if cmd == "run": stage_run(sys.argv[2], sys.argv[3], sys.argv[4])
    elif cmd == "analyze": stage_analyze(sys.argv[2], sys.argv[3])
