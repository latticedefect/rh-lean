# deep_occupation (2026-12-14). Tom: "run the deep occupation test at p = 2, 3".
# Proposal (written before the run; the same text is in compute/receipts/2026-12-14_deep_occupation/RUN.md):
#   QUESTION: at deep occupation (a in {0.5, 0.1, 0.03, 0.01, 0.003, 0.001}, lambda in {1, 0.1, 0.01}), does the shortcut
#   theta^n at p = 2, 3 fail the n-tag test (L_shared > G(a + n mu_p)) wherever its slope is below n d_p, i.e. at
#   (p, n) = (2,3), (3,2), (3,3), (3,4), and pass where the slope is at least n d_p, at (2,2), (2,4)? Does the separated
#   product stay below G(a + n mu_p) at every point? At what mean quantum number <d> do the failures begin?
#   HYPOTHESIS: yes; the failures appear once <d> is well above p^2, the excess L_shared - G(a + n mu_p) growing as a and
#   lambda shrink and then settling; (2,2), (2,4) pass everywhere; the separated product passes everywhere.
#   REFUTES: the shortcut passing at every point at a (p, n) whose slope is below n d_p; (2,2) or (2,4) failing; the
#   separated product failing anywhere (contradicts RH.TensorPhysics.local_le_shifted_tags: a stop).
#   NODES: (none)
#
# Models as in compute/sage/multi_tag/multi_tag.sage, per copy, T = 1: separated valuation n v(lambda_d); shortcut theta^n
# with exact valuations v(lambda^(n)_d), from E_(k+1) = n (E_k + k (k-1) ... (k-p+2) E_(k-p+1)), v = k/(p-1) + v_p(E_k)
# - v_p(k!). Sums truncated at D = 60/r + 10, r = a + lambda d_p log p (every model has v_d >= d d_p), tail < e^-60/r.
#
# Run: sage compute/sage/deep_occupation/deep_occupation.sage > compute/receipts/2026-12-14_deep_occupation/log.txt 2>&1

import math, time, subprocess

T0 = time.time()
def out(s=""):
    print(s, flush=True)
try:
    COMMIT = subprocess.check_output(["git", "rev-parse", "HEAD"], text=True).strip()
except Exception:
    COMMIT = "?"
out(f"deep_occupation  sage {version()}  commit {COMMIT}")
out()

def phase_vals(p, n, K):
    """v(lambda^(n)_k), k = 0..K, for theta^n; exact rationals; rolling window (the recurrence looks back p - 1)."""
    win = [Integer(1)]           # E_0
    vals = [QQ(0)]
    fv = 0
    for k in range(K):
        j = k - p + 1
        nxt = win[-1]
        if j >= 0:
            ff = Integer(1)
            for i in range(p - 1):
                ff *= (k - i)
            nxt = nxt + ff * win[-p]   # E_(k-p+1): window holds E_(k-p+1) .. E_k
        nxt = n * nxt
        win.append(nxt)
        if len(win) > p:
            win.pop(0)
        fv += Integer(k + 1).valuation(p)
        vals.append(QQ(k + 1) / (p - 1) + nxt.valuation(p) - fv)
    return vals

RF = RealField(100)
def G(a):
    return -log(1 - exp(-a))
def local(a, lam, lp, v, scale, D):
    w = [(-(a * d + lam * scale * RF(v[d]) * lp)).exp() for d in range(D + 1)]
    Z = sum(w)
    mean = sum(d * w[d] for d in range(D + 1)) / Z
    return log(Z), mean

AS = [RF('0.5'), RF('0.1'), RF('0.03'), RF('0.01'), RF('0.003'), RF('0.001')]
LAMS = [RF(1), RF('0.1'), RF('0.01')]
summary = []
for p in [2, 3]:
    lp = RF(p).log()
    dp = RF(p - 1) / RF(p) ^ 2
    Dmax = int(math.ceil(60 / float(min(AS) + min(LAMS) * dp * lp))) + 10
    v1 = phase_vals(p, 1, Dmax)
    out(f"p = {p}: d_p = {float(dp):.6f}, valuations computed to D = {Dmax} [{time.time() - T0:.1f}s]")
    for n in [1, 2, 3, 4]:
        vn = v1 if n == 1 else phase_vals(p, n, Dmax)
        half = Dmax // 2
        growth = (vn[Dmax] - vn[half]) / (Dmax - half)
        smin = min(vn[k] / k for k in range(1, Dmax + 1))
        out(f"  n = {n}: shortcut theta^n: min v/k (k <= {Dmax}) = {float(smin):.6f}, growth of v on [D/2, D] = "
            f"{float(growth):.6f}, n d_p = {float(n * dp):.6f}  [{time.time() - T0:.1f}s]")
        out(f"  {'a':>6} {'lam':>5} {'<d> shortcut':>12} {'<d> separated':>13} {'G(a+n mu)':>11} {'L_sep - G':>11} "
            f"{'L_sh - G':>11} {'L_sh - G(a+mu)':>14} {'shortcut':>8}")
        fails, passes = [], []
        sep_ok = True
        for a in AS:
            for lam in LAMS:
                D = int(math.ceil(60 / float(a + lam * dp * lp))) + 10
                mu = lam * dp * lp
                Gn, G1 = G(a + n * mu), G(a + mu)
                Lsep, msep = local(a, lam, lp, v1, n, D)
                Lsh, msh = local(a, lam, lp, vn, 1, D)
                ex = Lsh - Gn
                if Lsep > Gn + RF('1e-25'):
                    sep_ok = False
                verdict = "FAILS" if ex > RF('1e-25') else "passes"
                (fails if ex > RF('1e-25') else passes).append((float(msh), float(ex)))
                out(f"  {float(a):>6.3f} {float(lam):>5.2f} {float(msh):>12.2f} {float(msep):>13.2f} {float(Gn):>11.6f} "
                    f"{float(Lsep - Gn):>11.3e} {float(ex):>11.3e} {float(Lsh - G1):>14.3e} {verdict:>8}")
        summary.append((p, n, float(smin), float(growth), float(n * dp), len(fails), len(passes), sep_ok,
                        min((m for m, _ in fails), default=None), max((m for m, _ in passes), default=None),
                        max((e for _, e in fails), default=None)))
    out()

out("Summary (18 points per (p, n)):")
out(f"{'p':>2} {'n':>2} {'slope':>8} {'growth':>8} {'n d_p':>7} {'shortcut fails':>14} {'passes':>6} {'separated ok':>12} "
    f"{'least <d> at a failure':>22} {'largest <d> at a pass':>21} {'largest excess':>14}")
for (p, n, s, g, nd, nf, npass, sok, mf, mp, me) in summary:
    out(f"{p:>2} {n:>2} {s:>8.5f} {g:>8.5f} {nd:>7.4f} {nf:>14} {npass:>6} {str(sok):>12} "
        f"{(f'{mf:.2f}' if mf is not None else '-'):>22} {(f'{mp:.2f}' if mp is not None else '-'):>21} "
        f"{(f'{me:.4f}' if me is not None else '-'):>14}")
out()
out(f"total wall time {time.time() - T0:.1f}s")
