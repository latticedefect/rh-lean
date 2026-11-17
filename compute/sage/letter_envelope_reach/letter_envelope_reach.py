"""letter_envelope_reach (registered: compute/receipts/2026-11-16_letter_envelope_reach/proposal.md, commit d037f4b09;
amendment 1, the method of control C2, committed with this script before any computation).

The pointwise door's quantity r(s) = |F(s) - S(s)| / |F(s)| on a grid of the half strip: F = c * T(theta_x), the centred
transform of the stored ground state scaled by c = <K_x, theta_x>, and S = zeta(s) * M_lam(s), the transform of the whole
E(h_lam) by Muntz's formula, M_lam(s) = int_0^lam h_lam(t) t^(s-1) dt in closed form from the Legendre coefficients:
int_0^1 P_n(v) v^(s-1) dv =: I_n(s), I_0 = 1/s, I_{n+2} = I_n (s - n - 1)/(s + n + 2).

Uses letter_trial_distance (Trial, gl_nodes, theta_fn, load_rows, series_even) unchanged.

Usage (repository root, `sage -python`):
  letter_envelope_reach.py run <levels.jsonl> <detail.json> <all | x,x,...>
  letter_envelope_reach.py controls <out.json>
  letter_envelope_reach.py analyze <levels.jsonl> <controls.json> <receipt dir>
"""
import sys, os, json, time, math
from multiprocessing import get_context

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "..", "letter_trial_distance"))
import letter_trial_distance as ltd

SIGMAS = ["0.55", "0.6", "0.75", "0.9"]
NTAU = 121                      # heights 0, 0.25, ..., 30
THRESH = ["1", "0.5", "0.1"]
RESOLVED = "1e-12"
DETAIL = ("2.0000", "2.5000", "3.0000", "3.5000", "4.0000")
CONV = "compute/receipts/2026-11-12_door_ground_states/data/conv.jsonl"
PREV = "compute/receipts/2026-11-16_letter_trial_distance/data/levels.jsonl"
NPROC = 12


def mellin_h(mp, T, s):
    """M_lam(s) = int_0^lam h_lam(t) t^(s-1) dt from the Legendre coefficients (closed form)."""
    tot = mp.mpc(0)
    I = 1 / s
    for i in range(len(T.b0)):
        n = 2 * i
        tot += (T.b0[i] - T.kappa * T.b4[i]) * mp.sqrt(mp.mpf(n) + mp.mpf(1) / 2) * I
        I = I * (s - n - 1) / (s + n + 2)
    return T.lam ** s * tot


def reach_of(flags):
    """Largest index k such that flags[0..k] are all True, as a height; 0 if flags[0] is False."""
    k = -1
    for f in flags:
        if not f:
            break
        k += 1
    return max(k, 0) / 4.0


def level(xs, vec=None, detail=False):
    import mpmath as mp
    mp.mp.dps = ltd.DPS
    t0 = time.time()
    row = ltd.load_rows()[xs]
    T = ltd.Trial(mp, xs, ltd.NP)
    a = T.a
    g, th2 = ltd.theta_fn(mp, vec if vec is not None else row["even"]["vec"][0], a)
    nodes = ltd.gl_nodes(mp, ltd.NQ)
    pts = []
    br = T.breaks()
    for lo, hi in zip(br[:-1], br[1:]):
        mid, half = (lo + hi) / 2, (hi - lo) / 2
        n = T.nterms(mid)
        for s_, wt in nodes:
            w = mid + half * s_
            pts.append((w, half * wt, T.K(w, n)))
    normK2 = mp.fsum(wt * k * k for (w, wt, k) in pts)
    ip = mp.fsum(wt * k * g(w) for (w, wt, k) in pts)
    d = mp.sqrt(1 - ip * ip / (normK2 * th2))
    dist = mp.sqrt(normK2) * d                       # || K - c theta ||, c = <K, theta^>
    tnodes = ltd.gl_nodes(mp, ltd.NQ_THETA)
    tpts = [(a * s_, a * wt, g(a * s_)) for s_, wt in tnodes]
    out = {"x": xs, "d": mp.nstr(d, 20), "dist": mp.nstr(dist, 20), "sig": {}}
    det = {}
    for sg in SIGMAS:
        sig = mp.mpf(sg)
        mbar = mp.sqrt(mp.sinh(2 * (sig - mp.mpf(1) / 2) * a) / (sig - mp.mpf(1) / 2))
        rs, Fs, eps, tails, zs = [], [], [], [], []
        for k in range(NTAU):
            s = mp.mpc(sig, mp.mpf(k) / 4)
            e = s - mp.mpf(1) / 2
            G = mp.fsum(wt * kv * mp.exp(e * w) for (w, wt, kv) in pts)
            Tg = mp.fsum(wt * gv * mp.exp(e * w) for (w, wt, gv) in tpts)
            F = ip / th2 * Tg
            z = mp.zeta(s)
            S = z * mellin_h(mp, T, s)
            rs.append(abs(F - S) / abs(F)); Fs.append(abs(F)); eps.append(F / S - 1)
            tails.append(abs(S - G) / abs(S)); zs.append(abs(z))
        fmax = max(Fs)
        resolved = [f >= mp.mpf(RESOLVED) * fmax for f in Fs]
        o = {"r": [float(mp.nstr(v, 4)) for v in rs],
             "log10F": [round(float(mp.log10(f / fmax)), 2) for f in Fs],
             "reach": {th: reach_of([(rs[k] < mp.mpf(th)) and resolved[k] for k in range(NTAU)]) for th in THRESH},
             "l2_reach": reach_of([(mbar * dist < Fs[k]) and resolved[k] for k in range(NTAU)]),
             "max_tail_rel": float(mp.nstr(max(tails), 4)),
             "max_abs_eps": {str(h): float(mp.nstr(max(abs(eps[k]) for k in range(4 * h + 1)), 4)) for h in (5, 10, 14, 20, 30)},
             "all_resolved": all(resolved)}
        brk = next((k for k in range(NTAU) if not (rs[k] < 1)), None)
        o["first_break"] = None if brk is None else {"tau": brk / 4.0, "r": float(mp.nstr(rs[brk], 4)),
                                                      "abs_zeta": float(mp.nstr(zs[brk], 4))}
        out["sig"][sg] = o
        if detail:
            det[sg] = {"eps_re": [float(mp.nstr(v.real, 6)) for v in eps], "eps_im": [float(mp.nstr(v.imag, 6)) for v in eps],
                       "abs_zeta": [float(mp.nstr(v, 6)) for v in zs]}
    out["wall_s"] = round(time.time() - t0, 1)
    return out, det


def _task(xs):
    return level(xs, detail=(xs in DETAIL))


def stage_run(levels, detail, which):
    rows = ltd.load_rows()
    xs = sorted(rows, key=float) if which == "all" else which.split(",")
    t0 = time.time(); dets = {}
    with get_context("spawn").Pool(NPROC) as pool, open(levels, "w") as f:
        for k, (r, det) in enumerate(pool.imap_unordered(_task, xs, chunksize=1)):
            f.write(json.dumps(r) + "\n"); f.flush()
            if det:
                dets[r["x"]] = det
            if k % 20 == 0:
                print(f"run {k + 1}/{len(xs)} x={r['x']} reach1(0.75)={r['sig']['0.75']['reach']['1']} {time.time() - t0:.0f}s", flush=True)
    json.dump(dets, open(detail, "w"))
    print(f"run done: {len(xs)} levels, {time.time() - t0:.0f}s", flush=True)


# ------------------------------------------------------------------ controls
def stage_controls(out):
    import mpmath as mp
    mp.mp.dps = ltd.DPS
    res = {}
    # C1: the prolate eigen-equation (as letter_trial_distance C1)
    worst = mp.mpf(0)
    for xs in ("2.0000", "3.0000", "4.0000"):
        T = ltd.Trial(mp, xs, ltd.NP)
        for beta in (T.b0, T.b4):
            ts = [mp.mpf(0), mp.mpf("0.3"), mp.mpf("0.7"), mp.mpf(1)]
            lhs, psi = [], []
            for t in ts:
                z = T.c * t; tot = mp.mpf(0)
                for i, b in enumerate(beta):
                    k = 2 * i
                    jk = (mp.mpf(1) if k == 0 else mp.mpf(0)) if z == 0 else mp.sqrt(mp.pi / (2 * z)) * mp.besselj(k + mp.mpf(1) / 2, z)
                    tot += b * mp.sqrt(mp.mpf(k) + mp.mpf(1) / 2) * 2 * (-1) ** i * jk
                lhs.append(tot); psi.append(ltd.series_even(mp, beta, t))
            chi = mp.fsum(l * p for l, p in zip(lhs, psi)) / mp.fsum(p * p for p in psi)
            worst = max(worst, max(abs(l - chi * p) for l, p in zip(lhs, psi)) / max(abs(chi * p) for p in psi))
    res["C1_resid"] = mp.nstr(worst, 5); res["C1_pass"] = bool(worst < mp.mpf(10) ** (-25))
    # C2 (amendment 1): the closed form against the monomial expansion at 150 digits
    c2 = mp.mpf(0)
    for xs in ("2.0000", "4.0000"):
        mp.mp.dps = ltd.DPS
        T = ltd.Trial(mp, xs, ltd.NP)
        closed = {s: mellin_h(mp, T, mp.mpc(s)) for s in ("0.75", "(0.75+10j)", "(0.6+25j)")}
        mp.mp.dps = 150
        T2 = ltd.Trial(mp, xs, ltd.NP)
        n = len(T2.b0); deg = 2 * n - 2
        # monomial coefficients of h(v) = sum_i c_i sqrt(2i + 1/2) P_{2i}(v), by the recurrence on coefficient lists
        P = [[mp.mpf(1)], [mp.mpf(0), mp.mpf(1)]]
        for k in range(1, deg):
            nxt = [mp.mpf(0)] * (k + 2)
            for j, cj in enumerate(P[k]):
                nxt[j + 1] += (2 * k + 1) * cj / (k + 1)
            for j, cj in enumerate(P[k - 1]):
                nxt[j] -= k * cj / (k + 1)
            P.append(nxt)
        mono = [mp.mpf(0)] * (deg + 1)
        for i in range(n):
            ci = (T2.b0[i] - T2.kappa * T2.b4[i]) * mp.sqrt(mp.mpf(2 * i) + mp.mpf(1) / 2)
            for j, cj in enumerate(P[2 * i]):
                mono[j] += ci * cj
        for skey, val in closed.items():
            s = mp.mpc(skey)
            direct = T2.lam ** s * mp.fsum(mono[j] / (s + j) for j in range(deg + 1))
            c2 = max(c2, abs(val - direct) / abs(direct))
    mp.mp.dps = ltd.DPS
    res["C2_rel"] = mp.nstr(c2, 5); res["C2_pass"] = bool(c2 < mp.mpf(10) ** (-20))
    # C3: Muntz numerically at x = 2: G + the integral over [-a - 4, -a] against zeta * M
    T = ltd.Trial(mp, "2.0000", ltd.NP)
    a = T.a
    nodes100 = ltd.gl_nodes(mp, ltd.NQ); nodes20 = ltd.gl_nodes(mp, 20)
    win = []
    br = T.breaks()
    for lo, hi in zip(br[:-1], br[1:]):
        mid, half = (lo + hi) / 2, (hi - lo) / 2
        nn = T.nterms(mid)
        for s_, wt in nodes100:
            w = mid + half * s_
            win.append((w, half * wt, T.K(w, nn)))
    cuts = [-a]
    nn = int(mp.floor(T.x)) + 1
    while True:
        w = a - mp.log(nn)
        if w <= -a - 4:
            break
        if w < -a:
            cuts.append(w)
        nn += 1
    cuts.append(-a - 4)
    tailpts = []
    for hi, lo in zip(cuts[:-1], cuts[1:]):
        mid, half = (lo + hi) / 2, (hi - lo) / 2
        nt = T.nterms(mid)
        for s_, wt in nodes20:
            w = mid + half * s_
            tailpts.append((w, half * wt, T.K(w, nt)))
    c3 = mp.mpf(0); c3d = {}
    for skey in ("0.75", "(0.75+5j)"):
        s = mp.mpc(skey); e = s - mp.mpf(1) / 2
        G = mp.fsum(wt * kv * mp.exp(e * w) for (w, wt, kv) in win)
        Tl = mp.fsum(wt * kv * mp.exp(e * w) for (w, wt, kv) in tailpts)
        S = mp.zeta(s) * mellin_h(mp, T, s)
        rel = abs(G + Tl - S) / abs(S)
        c3 = max(c3, rel)
        c3d[skey] = {"rel_with_tail": mp.nstr(rel, 5), "rel_window_only": mp.nstr(abs(G - S) / abs(S), 5)}
    res["C3_rel"] = mp.nstr(c3, 5); res["C3_detail"] = c3d; res["C3_pass"] = bool(c3 < mp.mpf(10) ** (-3))
    # C4: d against the earlier run
    prev = {json.loads(l)["x"]: json.loads(l) for l in open(PREV)}
    c4 = mp.mpf(0); base = {}
    for xs in ("3.0000", "4.0000"):
        r, _ = level(xs)
        base[xs] = r
        c4 = max(c4, abs(mp.mpf(r["d"]) - mp.mpf(prev[xs]["d"])))
    res["C4_abs"] = mp.nstr(c4, 5); res["C4_pass"] = bool(c4 < mp.mpf(10) ** (-15))
    # C5: the 80-function ground state
    c5 = {}; ok5 = True
    for line in open(CONV):
        cr = json.loads(line)
        if cr["rung"] == 1 and cr["x"] in ("3.0000", "4.0000"):
            r80, _ = level(cr["x"], vec=cr["even"]["vec"][0])
            a64, a80 = base[cr["x"]]["sig"]["0.75"]["reach"]["1"], r80["sig"]["0.75"]["reach"]["1"]
            c5[cr["x"]] = {"reach_J64": a64, "reach_J80": a80}
            ok5 = ok5 and abs(a64 - a80) <= 0.5
    res["C5"] = c5; res["C5_pass"] = ok5 and len(c5) == 2
    json.dump(res, open(out, "w"), indent=1)
    print(json.dumps(res, indent=1))


# ------------------------------------------------------------------ analysis
def median(v):
    v = sorted(v); n = len(v)
    return v[n // 2] if n % 2 else (v[n // 2 - 1] + v[n // 2]) / 2


def stage_analyze(levels, controls, R):
    rows = sorted((json.loads(l) for l in open(levels)), key=lambda r: float(r["x"]))
    ctl = json.load(open(controls))
    by = {r["x"]: r for r in rows}
    rc = lambda r: r["sig"]["0.75"]["reach"]["1"]
    hi = [r for r in rows if 3.5 - 1e-9 <= float(r["x"]) <= 4.0 + 1e-9]
    lo = [r for r in rows if 2.5 - 1e-9 <= float(r["x"]) <= 3.0 + 1e-9]
    HR = all(rc(r) >= 14.25 for r in hi)
    HG = median([rc(r) for r in hi]) >= median([rc(r) for r in lo])
    RR = rc(by["4.0000"]) <= 9
    ok = all(ctl[k] for k in ("C1_pass", "C2_pass", "C3_pass", "C4_pass", "C5_pass"))
    verdict = "inconclusive" if not ok else ("positive" if (HR and HG) else ("negative" if RR else "inconclusive"))
    summ = {"verdict": verdict, "HR": HR, "HG": HG, "RR": RR, "controls": ok, "levels": len(rows),
            "levels_hi": len(hi), "levels_lo": len(lo),
            "reach1_075_min_hi": min(rc(r) for r in hi), "reach1_075_median_hi": median([rc(r) for r in hi]),
            "reach1_075_median_lo": median([rc(r) for r in lo]), "reach1_075_at_4": rc(by["4.0000"])}
    json.dump(summ, open(os.path.join(R, "data", "summary.json"), "w"), indent=1)
    with open(os.path.join(R, "RESULTS.md"), "w") as f:
        f.write(f"# letter_envelope_reach — results (2026-11-16)\n\nVERDICT: {verdict}\n\n")
        f.write("Controls: " + ", ".join(f"{k} {ctl[k]}" for k in ("C1_resid", "C2_rel", "C3_rel", "C4_abs")) +
                f", C5 {json.dumps(ctl['C5'])}, C3 detail {json.dumps(ctl['C3_detail'])} (" +
                ", ".join(f"{k} {ctl[k]}" for k in ("C1_pass", "C2_pass", "C3_pass", "C4_pass", "C5_pass")) + ")\n\n")
        f.write(f"HR {HR} (min of reach_1(0.75, x) over 3.5 ≤ x ≤ 4: {summ['reach1_075_min_hi']}); HG {HG} (median "
                f"{summ['reach1_075_median_hi']} on [3.5, 4] against {summ['reach1_075_median_lo']} on [2.5, 3]); RR {RR} "
                f"(reach_1(0.75, 4) = {summ['reach1_075_at_4']}).\n\n")
        f.write("## Reach (height up to which r < threshold holds without a break), every tenth level\n\n")
        f.write("| x | d | L² bound's reach (0.75) | reach_1: σ=0.55 | 0.6 | 0.75 | 0.9 | reach_½ (0.75) | reach_0.1 (0.75) | first break at 0.75: τ, r, |ζ| | max|ε| to 10, 14, 20 (0.75) | max tail/S (0.75) |\n")
        f.write("|---|---|---|---|---|---|---|---|---|---|---|---|\n")
        for i, r in enumerate(rows):
            if i % 10 == 0 or r["x"] in DETAIL:
                s = r["sig"]; q = s["0.75"]; fb = q["first_break"]
                fbs = "none to 30" if fb is None else f"{fb['tau']}, {fb['r']:.3g}, {fb['abs_zeta']:.3g}"
                me = q["max_abs_eps"]
                f.write(f"| {r['x']} | {float(r['d']):.3e} | {q['l2_reach']} | {s['0.55']['reach']['1']} | {s['0.6']['reach']['1']} | "
                        f"{q['reach']['1']} | {s['0.9']['reach']['1']} | {q['reach']['0.5']} | {q['reach']['0.1']} | {fbs} | "
                        f"{me['10']:.3g}, {me['14']:.3g}, {me['20']:.3g} | {q['max_tail_rel']:.3g} |\n")
    print(json.dumps(summ, indent=1))


if __name__ == "__main__":
    st = sys.argv[1]
    if st == "run":
        stage_run(sys.argv[2], sys.argv[3], sys.argv[4])
    elif st == "controls":
        stage_controls(sys.argv[2])
    elif st == "analyze":
        stage_analyze(sys.argv[2], sys.argv[3], sys.argv[4])
