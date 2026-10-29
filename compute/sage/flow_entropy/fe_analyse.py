# fe_analyse.py -- flow_entropy: diagnostics (A), (B1-B4), (C) and controls (i), (ii), (ii') from fe_run.py's matrices.
# Usage: sage -python compute/sage/flow_entropy/fe_analyse.py <Q_p.npz> <out_prefix>   -> <out_prefix>.json, <out_prefix>.md
# All eigen-quantities are on the whitened span (A0 = L L^T, M(Q) = L^-1 Q L^-T), so eigenvalues are pcore's generalised ones.
import os, sys, json, math
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path[:0] = [os.path.join(HERE, "../positive_chase"), os.path.join(HERE, "../link5")]
import numpy as np
from l5core import Span, zero_form, SPANS, sub

npz = sys.argv[1]; pre = sys.argv[2]
Z = np.load(npz); meta = json.load(open(npz[:-4] + "_meta.json"))
p = meta['p']; Xs = meta['Xs']; hs = meta['hs']
def get(tag, var, X): return Z["%s|%s|%.6f" % (tag, var, round(X, 6))]
def opn(M): return float(np.max(np.abs(np.linalg.eigvalsh((M + M.T) / 2)))) if M.size else 0.0
def inert(M, tol):
    ev = np.linalg.eigvalsh((M + M.T) / 2); return [int(np.sum(ev > tol)), int(np.sum(np.abs(ev) <= tol)), int(np.sum(ev < -tol))], ev

def functionals(Mq, Me, lam_e):
    lam, V = np.linalg.eigh(Mq); n = len(lam)
    pd = bool(lam[0] > 0)
    w = (1 / lam_e) / np.sum(1 / lam_e)
    F1 = float(np.sum(np.log(lam))) if pd else None
    F2 = float(np.sum(w * np.log(lam))) if pd else None
    F3 = float(-math.log(lam[0])) if pd else None
    le, Ve = np.linalg.eigh(Me); Ris = Ve @ np.diag(le ** -0.5) @ Ve.T
    mu = np.linalg.eigvalsh(Ris @ Mq @ Ris)
    F4 = float(np.sum(mu - np.log(mu) - 1)) if mu[0] > 0 else None
    return dict(lam=lam, v=V[:, 0], pd=pd, nneg=int(np.sum(lam < 0)), F1=F1, F2=F2, F3=F3, F4=F4,
                logabs=float(np.sum(np.log(np.abs(lam)))), dist_op=float(np.max(np.abs(mu - 1))),
                dist_F=float(np.linalg.norm(Mq - Me) / np.linalg.norm(Me)))

def diag_series(tag, spn, extra=None, var='real', hs_use=None, tolsrc=None):
    """extra(X) -> 22x22 added to every Q (fake-zero controls). Returns per-X rows and per-step rows."""
    idx = SPANS[spn]; A0 = sub(Z[tag + "|A0"], idx); L = np.linalg.cholesky(A0); Li = np.linalg.inv(L)
    W = lambda Q: Li @ sub(Q, idx) @ Li.T
    Me = W(Z[tag + "|Qeta"]); Me = (Me + Me.T) / 2; lam_e = np.linalg.eigvalsh(Me)
    E = (lambda X: 0.0) if extra is None else extra
    hs_use = hs if hs_use is None else hs_use
    rows = []
    for k, X in enumerate(Xs):
        Q = get(tag, var, X) + E(X); Mq = W(Q); Mq = (Mq + Mq.T) / 2
        f = functionals(Mq, Me, lam_e)
        if var == 'real':
            Mh = W(get(tag, 'half', X) + E(X)); half = opn(Mh - Mq)
        else:
            half = tolsrc[k]['half'] if tolsrc else 0.0
        nrm = opn(Mq); floor = 1e-13 * nrm
        r = dict(X=X, lmin=float(f['lam'][0]), lmin2=float(f['lam'][1]), half=half, pd=f['pd'], nneg=f['nneg'],
                 F1=f['F1'], F2=f['F2'], F3=f['F3'], F4=f['F4'], logabs=f['logabs'], dist_op=f['dist_op'], dist_F=f['dist_F'],
                 small=bool(f['lam'][0] <= 10 * lam_e[0]), v=f['v'])
        Ds = {}
        for h in hs_use:
            Dm = (W(get(tag, var, X + h) + E(X + h)) - W(get(tag, var, X - h) + E(X - h))) / (2 * h); Ds[h] = (Dm + Dm.T) / 2
        dev = opn(Ds[hs_use[0]] - Ds[hs_use[-1]]) if len(hs_use) > 1 else 0.0
        for h in hs_use:
            tol = 10 * max(dev, half / h, floor / h)
            ine, ev = inert(Ds[h], tol)
            r['d_%g' % h] = float(f['v'] @ Ds[h] @ f['v']); r['Dinert_%g' % h] = ine; r['Dop_%g' % h] = float(np.max(np.abs(ev))); r['Dtol_%g' % h] = tol
        r['Ddev'] = dev; r['floor'] = floor; r['Mq'] = Mq
        rows.append(r)
    steps = []
    for k in range(len(Xs) - 1):
        a, b = rows[k], rows[k + 1]; dQ = b['Mq'] - a['Mq']
        tol = 10 * (a['half'] + b['half'] + a['floor'] + b['floor'])
        ine, ev = inert(dQ, tol)
        s = dict(X0=a['X'], X1=b['X'], inert=ine, op=float(np.max(np.abs(ev))), tol=tol,
                 j_up=float(a['v'] @ dQ @ a['v']),            # +X step, seen from v(X0)
                 j_flow=float(b['v'] @ (-dQ) @ b['v']),       # flow step X1 -> X0 (X decreasing), seen from v(X1)
                 small_flow=b['small'], resolved=bool(ev.size and np.max(np.abs(ev)) > tol))
        for F in ('F1', 'F2', 'F3', 'F4'):
            s['d' + F] = (b[F] - a[F]) if (a[F] is not None and b[F] is not None) else None
        steps.append(s)
    for r in rows: del r['Mq']; r['v'] = None
    return rows, steps, lam_e

def summarize(rows, steps, lam_e, hs_use):
    res = [s for s in steps if s['resolved']]
    out = dict(lmin_eta=float(lam_e[0]), lmin_first=rows[0]['lmin'], lmin_last=rows[-1]['lmin'],
               lmin_min=min(r['lmin'] for r in rows), lmin_max=max(r['lmin'] for r in rows),
               X_pd=[r['X'] for r in rows if r['pd']], n_resolved_steps=len(res),
               resolved_steps=[dict(X0=s['X0'], X1=s['X1'], inert=s['inert'], op=s['op'], j_up=s['j_up'], j_flow=s['j_flow'], small_flow=s['small_flow']) for s in res],
               max_unresolved_step_op=max([s['op'] for s in steps if not s['resolved']] or [0.0]))
    for h in hs_use:
        dr = [r for r in rows if r['Dinert_%g' % h][0] + r['Dinert_%g' % h][2] > 0]
        out['FD_h%g_resolved_X' % h] = [(r['X'], r['Dinert_%g' % h], r['d_%g' % h]) for r in dr]
        out['FD_h%g_max_abs_d_unresolved' % h] = max([abs(r['d_%g' % h]) for r in rows if r not in dr] or [0.0])
    # (A) flow direction: resolved steps while small, pushing out
    out['A_push_out_small'] = [(s['X1'], s['X0'], s['j_flow']) for s in res if s['small_flow'] and s['j_flow'] < 0]
    out['A_flow_exits_cone'] = [(s['X1'], s['X0']) for s, a, b in zip(steps, rows[:-1], rows[1:]) if b['pd'] and not a['pd'] and s['resolved']]
    out['A_up_exits_cone'] = [(s['X0'], s['X1']) for s, a, b in zip(steps, rows[:-1], rows[1:]) if a['pd'] and not b['pd'] and s['resolved']]
    # (B) monotonicity over resolved steps
    for F in ('F1', 'F2', 'F3', 'F4'):
        ds = [s['d' + F] for s in res]
        out['B_' + F + '_resolved_signs'] = [None if d is None else (1 if d > 0 else -1) for d in ds]
        out['B_' + F + '_defined_all'] = all(r[F] is not None for r in rows)
    out['B_step_inertia_set'] = sorted(set(tuple(s['inert']) for s in res))
    # (C) deficit vs distance (F4 against dist_op^2, F1 deficit against dist_op), where defined
    rat = [(r['X'], r['F4'] / r['dist_op'] ** 2) for r in rows if r['F4'] is not None and r['dist_op'] > 0]
    out['C_F4_over_dist2'] = [min(x[1] for x in rat), max(x[1] for x in rat)] if rat else None
    out['C_dist_op_range'] = [min(r['dist_op'] for r in rows), max(r['dist_op'] for r in rows)]
    out['C_dist_F_range'] = [min(r['dist_F'] for r in rows), max(r['dist_F'] for r in rows)]
    f4 = [r['F4'] for r in rows]
    out['C_F4_path'] = f4
    return out

def md_table(title, rows, steps, hs_use):
    h = hs_use[0]; h2 = hs_use[-1]
    L = ["", "#### " + title, "", "| X | λ_min | half-row Δ | v·Q'v (h=%g) | v·Q'v (h=%g) | inertia Q' (h=%g) | step → next: inertia ΔQ | v·ΔQ·v (+X) | F1 | F2 | F3 | F4 = D(Q‖Q_η) | ‖M−I‖_op | F4/‖M−I‖² |" % (h, h2, h),
         "|---|---|---|---|---|---|---|---|---|---|---|---|---|---|"]
    fmt = lambda x: "—" if x is None else "%.6g" % x
    for k, r in enumerate(rows):
        s = steps[k] if k < len(steps) else None
        st = "—" if s is None else ("%s%s" % (tuple(s['inert']), "" if s['resolved'] else " (unres.)"))
        ju = "—" if s is None else "%.3g" % s['j_up']
        rat = "—" if r['F4'] is None else "%.4g" % (r['F4'] / r['dist_op'] ** 2)
        L.append("| %.3f | %.6g | %.1e | %.2e | %.2e | %s | %s | %s | %s | %s | %s | %s | %.4g | %s |" % (
            r['X'], r['lmin'], r['half'], r['d_%g' % h], r['d_%g' % h2], tuple(r['Dinert_%g' % h]), st, ju,
            fmt(r['F1']), fmt(r['F2']), fmt(r['F3']), fmt(r['F4']), r['dist_op'], rat))
    return L

out = dict(p=p, cases={}); md = ["### Level %d (cached rows, NMAX %s)" % (p, {t: meta['meta'][t]['NMAX'] for t in meta['sup']})]
for tag in meta['sup']:
    for spn in ('cos', 'thesis'):
        rows, steps, le = diag_series(tag, spn)
        key = "%s %s" % (tag, spn)
        out['cases'][key] = dict(summary=summarize(rows, steps, le, hs), rows=rows, steps=steps)
        md += md_table("%d, a = (log 46)/%s, %s — real Q^(X)" % (p, tag[1], spn), rows, steps, hs)
if p == 5003:
    tag = 'L2'; sp = Span(meta['meta'][tag]['a'])
    # (ii) choose y by the registered rule on cos (log 46)/2 with Q_eta + pair
    idx = SPANS['cos']; A0 = sub(Z[tag + "|A0"], idx)
    ych = None
    for y in (0.05, 0.1, 0.2, 0.3, 0.5):
        Zp = zero_form(sp, [(0.5 + y, 10.0, 1), (0.5 - y, 10.0, 1)])
        Lc = np.linalg.cholesky(A0); Li = np.linalg.inv(Lc); M = Li @ sub(Z[tag + "|Qeta"] + Zp, idx) @ Li.T
        if np.linalg.eigvalsh((M + M.T) / 2)[0] < -1e-10 * opn(M): ych = y; break
    yv = ych if ych is not None else 0.5
    Zpair = zero_form(sp, [(0.5 + yv, 10.0, 1), (0.5 - yv, 10.0, 1)])
    Zfl = zero_form(sp, [(-1.0, 15.0, 1)])
    out['fake'] = dict(gamma_f=10.0, y_rule_result=ych, y_used=yv, flow_visible=dict(s=[-1.0, 15.0], on_for_X_gt=3.0))
    for spn in ('cos', 'thesis'):
        real_rows, _, _ = diag_series(tag, spn)
        for nm, ex in (('fake_pair', lambda X: Zpair), ('fake_flow', lambda X: Zfl if X > 3.0 else 0.0)):
            rows, steps, le = diag_series(tag, spn, extra=ex)
            out['cases']["%s %s %s" % (tag, spn, nm)] = dict(summary=summarize(rows, steps, le, hs), rows=rows, steps=steps)
            md += md_table("5003, a = (log 46)/2, %s — control (%s) %s" % (spn, 'ii' if nm == 'fake_pair' else "ii'", nm), rows, steps, hs)
        rows, steps, le = diag_series(tag, spn, var='shuf', hs_use=[0.05], tolsrc=real_rows)
        out['cases']["%s %s shuf" % (tag, spn)] = dict(summary=summarize(rows, steps, le, [0.05]), rows=rows, steps=steps)
        md += md_table("5003, a = (log 46)/2, %s — control (i) shuffled-sign dual row (tolerance borrowed from the real row's half-row check)" % spn, rows, steps, [0.05])
json.dump(out, open(pre + ".json", "w"), indent=0, default=float)
open(pre + ".md", "w").write("\n".join(md) + "\n")
for k, c in out['cases'].items():
    s = c['summary']
    print("%-24s lmin %.4g -> %.4g (eta %.4g) | resolved steps %d inert %s | FD resolved %s | A push-out-small %s flow-exits %s up-exits %s | F4/d2 %s | dist_op %s" % (
        k, s['lmin_first'], s['lmin_last'], s['lmin_eta'], s['n_resolved_steps'], s['B_step_inertia_set'],
        [len(s[x]) for x in s if x.startswith('FD_h') and x.endswith('_X')], s['A_push_out_small'][:3], s['A_flow_exits_cone'], s['A_up_exits_cone'], s['C_F4_over_dist2'], s['C_dist_op_range']))
if 'fake' in out: print("fake:", out['fake'])
