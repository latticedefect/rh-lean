"""prime_innovation (sage -python).  Proposal: compute/receipts/2026-11-13_prime_innovation/proposal.md (registered before any run).

Usage (repository root):
  sage -python compute/sage/prime_innovation/prime_innovation.py grid  <delta> <xmax> <nmax> <dps> <out.json>
  sage -python compute/sage/prime_innovation/prime_innovation.py old   <delta> <dps> <levinson.json> <out.json>

grid: Toeplitz column of Weil's form on translates of the cubic B-spline at spacing delta (lag space, mpmath), Levinson, and for
      every integer 2 <= n <= nmax (and the non-integer positions 2.5, 3.5, 6.5, 10.5 that fit) the interval of admissible weights.
old:  the column at the spacing of weil_levinson against its stored column and reflection coefficients (C1, H1), its three
      controls (C2), and the interval at n = 5 (C4).
"""
import sys, json, time
from mpmath import mp, mpf, exp, log, cosh, digamma, pi, quad, factorial, binomial, atan, nstr


def Bspl(q, x):
    """Centred B-spline of order q (support |x| < q/2)."""
    h = mpf(q) / 2
    if abs(x) >= h:
        return mpf(0)
    s = mpf(0)
    for j in range(q + 1):
        t = x + h - j
        if t > 0:
            s += (-1) ** j * binomial(q, j) * t ** (q - 1)
    return s / factorial(q - 1)


def vm_table(nmax):
    """n -> Lambda(n)/sqrt(n) for the prime powers n <= nmax."""
    c = {}
    for p in range(2, nmax + 1):
        if all(p % d for d in range(2, int(p ** 0.5) + 1)):
            q = p
            while q <= nmax:
                c[q] = log(mpf(p)) / mp.sqrt(q)
                q *= p
    return c


def crossK(y):
    return exp(y / 2) - exp(-5 * y / 2) / (1 - exp(-2 * y))


def levyW(y):
    return 2 * exp(-y / 2) / (1 - exp(-2 * y))


def levy_tail(Y):
    """int_Y^infty levyW = log((1+U)/(1-U)) + 2 atan(U), U = exp(-Y/2)."""
    U = exp(-Y / 2)
    return log((1 + U) / (1 - U)) + 2 * atan(U)


def base_column(delta, M):
    """Archimedean + pole part of T(m), m < M (no primes)."""
    A = lambda t: delta * Bspl(8, t / delta)
    k0 = digamma(mpf(1) / 4) - log(pi)
    col = []
    for m in range(M):
        if m >= 4:  # the two translates do not overlap: the kernel form
            val = mpf(0)
            for j in range(-4, 4):
                val += quad(lambda y: crossK(y) * A(y - m * delta), [(m + j) * delta, (m + j + 1) * delta])
        else:
            S = lambda y: A(y - m * delta) + A(y + m * delta)
            S0 = S(mpf(0))
            Y = (m + 4) * delta
            val = k0 * S0 / 2 + S0 * levy_tail(Y) / 2
            for j in range(0, m + 4):
                val += quad(lambda y: levyW(y) * (S0 - S(y)) / 2 + 2 * cosh(y / 2) * S(y), [j * delta, (j + 1) * delta])
        col.append(val)
    return col


def comb_terms(delta, M, cw):
    """m -> {n: c_n A(m delta - log n)} for the prime powers reaching lag m."""
    A = lambda t: delta * Bspl(8, t / delta)
    out = [dict() for _ in range(M)]
    for n, c in cw.items():
        ln = log(mpf(n))
        m0 = int(ln / delta)
        for m in range(max(0, m0 - 5), min(M, m0 + 6)):
            a = A(m * delta - ln)
            if a != 0:
                out[m][n] = c * a
    return out


def column(base, comb, weight=lambda n: 1):
    return [base[m] - sum(weight(n) * v for n, v in comb[m].items()) for m in range(len(base))]


def levinson(t, stop=True, keep=()):
    """Levinson-Durbin.  Returns E, gamma and the predictor states {k: (a, E_{k-1})} just before each lag k in keep."""
    N = len(t); E = [t[0]]; g = []; a = []; states = {}
    for k in range(1, N):
        if k in keep:
            states[k] = (list(a), E[-1])
        acc = t[k] + sum(a[j] * t[k - 1 - j] for j in range(k - 1))
        gk = -acc / E[-1]
        a = [a[j] + gk * a[k - 2 - j] for j in range(k - 1)] + [gk]
        g.append(gk); E.append(E[-1] * (1 - gk * gk))
        if stop and E[-1] <= 0:
            break
    return E, g, states


def block_run(t, state, k0, k1, override):
    """Continue the recursion over lags k0..k1 with t replaced on the block by override; returns [(gamma, E)], ok."""
    a, Eprev = list(state[0]), state[1]
    out = []
    tt = lambda k: override.get(k, t[k])
    for k in range(k0, k1 + 1):
        acc = tt(k) + sum(a[j] * tt(k - 1 - j) for j in range(k - 1))
        gk = -acc / Eprev
        a = [a[j] + gk * a[k - 2 - j] for j in range(k - 1)] + [gk]
        Eprev = Eprev * (1 - gk * gk)
        out.append((gk, Eprev))
        if Eprev <= 0:
            return out, False
    return out, True


def interval(t, states, delta, pos, c_true, M):
    """Admissible weights of a point mass at lag log(pos), given the lags below its block."""
    A = lambda u: delta * Bspl(8, u / delta)
    lp = log(mpf(pos))
    ks = [k for k in range(1, M) if abs(k * delta - lp) < 4 * delta]
    k0, k1 = ks[0], ks[-1]
    amp = {k: A(k * delta - lp) for k in ks}

    def trial(c):
        ov = {k: t[k] - (c - c_true) * amp[k] for k in ks}
        return block_run(t, states[k0], k0, k1, ov)

    def end(sign):
        s = mpf(1)
        floor = mpf(10) ** (-(mp.dps - 25))
        if trial(c_true + sign * s)[1]:
            while trial(c_true + sign * s)[1] and s < mpf(10) ** 6:
                s *= 10
            lo, hi = s / 10, s
        else:
            while not trial(c_true + sign * s / 10)[1] and s > floor:
                s /= 10
            lo, hi = s / 10, s
        for _ in range(40):
            mid = (lo + hi) / 2
            if trial(c_true + sign * mid)[1]:
                lo = mid
            else:
                hi = mid
        res, _ = trial(c_true + sign * hi)
        gfail = res[-1][0]
        return c_true + sign * lo, ("even" if gfail > 1 else ("odd" if gfail < -1 else "?")), gfail

    res_true, ok = trial(c_true)
    cp, sp, gp = end(+1)
    cm, sm, gm = end(-1)
    chat, h = (cp + cm) / 2, (cp - cm) / 2
    keep = mpf(1)
    for gk, _ in res_true:
        keep *= (1 - gk * gk)
    return dict(pos=nstr(mpf(pos), 6), k0=k0, k1=k1, c_true=nstr(c_true, 25), ok=bool(ok), c_plus=nstr(cp, 25), c_minus=nstr(cm, 25),
                c_hat=nstr(chat, 25), h=nstr(h, 12), p=nstr((c_true - chat) / h, 12), upper=sp, lower=sm,
                g_fail_upper=nstr(gp, 8), g_fail_lower=nstr(gm, 8), keep=nstr(keep, 12),
                max_abs_gamma=nstr(max(abs(gk) for gk, _ in res_true), 12))


def main():
    stage = sys.argv[1]
    if stage == "grid":
        delta, xmax, nmax, dps, out = mpf(sys.argv[2]), mpf(sys.argv[3]), int(sys.argv[4]), int(sys.argv[5]), sys.argv[6]
        mp.dps = dps
        M = int(log(xmax) / delta) + 1
        t0 = time.time()
        cw = vm_table(int(xmax) + 2)
        base = base_column(delta, M)
        comb = comb_terms(delta, M, cw)
        t = column(base, comb)
        print(f"delta={nstr(delta, 6)} M={M} dps={dps}: column in {time.time() - t0:.1f} s; T(0)={nstr(t[0], 20)}", flush=True)
        positions = [(n, cw.get(n, mpf(0))) for n in range(2, nmax + 1)]
        positions += [(z, mpf(0)) for z in (mpf("2.5"), mpf("3.5"), mpf("6.5"), mpf("10.5")) if z + 1 <= nmax + 1]
        firsts = set()
        for pos, _ in positions:
            lp = log(mpf(pos))
            firsts.add(min(k for k in range(1, M) if abs(k * delta - lp) < 4 * delta))
        E, g, states = levinson(t, keep=firsts)
        ok = len(E) == M
        print(f"  Levinson in {time.time() - t0:.1f} s; all E > 0: {ok}; E_last/T0 = {nstr(E[-1] / t[0], 8)}", flush=True)
        rows = []
        for pos, c in positions:
            r = interval(t, states, delta, pos, c, M)
            rows.append(r)
            print(f"  n={nstr(mpf(pos), 5):>5} c={nstr(c, 8):>10} c_hat-c={nstr(mpf(r['c_hat']) - c, 5):>12} h={nstr(mpf(r['h']), 5):>11} "
                  f"p={nstr(mpf(r['p']), 4):>8} upper={r['upper']} lower={r['lower']} keep={nstr(mpf(r['keep']), 5)} "
                  f"max|g|={nstr(mpf(r['max_abs_gamma']), 4)}", flush=True)
        json.dump(dict(delta=nstr(delta, 10), M=M, dps=dps, T0=nstr(t[0], 30), x=[nstr(exp((k + 4) * delta), 12) for k in range(M)],
                       E=[nstr(e, 30) for e in E], g=[nstr(x, 30) for x in g], rows=rows, seconds=time.time() - t0),
                  open(out, "w"))
    elif stage == "old":
        delta, dps, stored, out = mpf(sys.argv[2]), int(sys.argv[3]), sys.argv[4], sys.argv[5]
        mp.dps = dps
        key = "0.05" if abs(delta - mpf("0.05")) < mpf("1e-9") else "0.1"
        old = json.load(open(stored))[key]
        M = len(old["Z"]["t"])
        cw = vm_table(60)
        base = base_column(delta, M)
        comb = comb_terms(delta, M, cw)
        t = column(base, comb)
        c1 = max(abs(t[m] - mpf(old["Z"]["t"][m])) for m in range(M)) / t[0]
        E, g, states = levinson(t, keep={k for k in range(1, M)})
        dg = [abs(g[k] - mpf(old["Z"]["g"][k])) for k in range(len(g))]
        x = [exp((k + 4) * delta) for k in range(M)]
        h1a = max(dg[k - 1] for k in range(1, M) if x[k] <= mpf("8.58")) if key == "0.05" else None
        print(f"delta={key}: C1 max|T - stored|/T0 = {nstr(c1, 5)}; max|gamma_hp - gamma_f64| all = {nstr(max(dg), 5)}"
              + (f", x <= 8.58: {nstr(h1a, 5)}" if h1a is not None else ""), flush=True)
        res = dict(delta=key, C1=nstr(c1, 8), dgamma_max=nstr(max(dg), 8), dgamma=[nstr(v, 8) for v in dg],
                   dgamma_low=(nstr(h1a, 8) if h1a is not None else None), g=[nstr(v, 30) for v in g],
                   E=[nstr(e, 30) for e in E], T0=nstr(t[0], 30))
        if key == "0.05":
            def pow23(n):
                for q in (2, 3):
                    while n % q == 0:
                        n //= q
                return n == 1
            fams = {"C1": lambda n: mpf("1.01"), "C2": lambda n: mpf(1) if pow23(n) else mpf(0), "C3": lambda n: mpf("0.99")}
            res["controls"] = {}
            for f, wf in fams.items():
                Ec, gc, _ = levinson(column(base, comb, wf))
                ks = len(Ec) - 1
                res["controls"][f] = dict(kstar=ks, gamma=nstr(gc[-1], 10))
                print(f"  {f}: first E <= 0 at k = {ks}, gamma there {nstr(gc[-1], 8)}", flush=True)
            r5 = interval(t, states, delta, 5, cw[5], M)
            res["n5"] = r5
            print(f"  C4 n=5: h = {r5['h']}, c_hat - c = {nstr(mpf(r5['c_hat']) - cw[5], 6)}, upper {r5['upper']}, lower {r5['lower']}",
                  flush=True)
        json.dump(res, open(out, "w"))


if __name__ == "__main__":
    main()
