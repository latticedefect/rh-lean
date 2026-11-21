"""Quick test (not a receipt): the level witness in EXPONENT form as a lower bound for zeta's deficit.
Tom 2026-11-21: "would it be the lower bound if in proper exponent form", "its not phi^4 its the eponent version",
"phi4 is x = 2".

Exponent form (RH.ExponentLadder.pw): an eigenvalue of T_p is a + b with a b = p; the rung x carries a^x + b^x.
The Hecke operator T_{p^x} carries sum_{i <= x} a^i b^(x-i) instead; they agree at x = 1 and differ from x = 2 on
(hk_sub_pw_two: by a b). On the Brandt module:  E_{p^x} = T_{p^x} - p T_{p^(x-2)}  (x >= 2, T_1 = 1), photon p^x + 1
in place of sigma(p^x).  The fixed-phi^4 witness of the 20 Nov test is the Hecke form; it is kept here as the control.

  witness   c_m = Lambda(m) m^{-1/2} g(log m), Z = sum_m c_m X_m / sqrt m, X = T (Hecke) or E (exponent),
            QE = 12/(p-1) (Tr Z^2 - e^2), G = 12/(p-1) Tr((P Z P)^2), P = golden projection of T_2, form 3/4 QE + 2 G.
  targets   rung 1: D_zeta(v) = 8 W_y(v) - W_4y(T_2 v) (the 20 Nov target);
            rung x in exponents, q = 2^x: D^(x)(v) = 4 q W_y(v) - W_{q^2 y}(S_q v), S_q v = sqrt q (v(. + log q) + v(. - log q)),
            on the zeros sum 4 q sin^2(gamma log q) |vhat(gamma)|^2; x = 2 here.
Everything else (windows, quadrature, a-vectors, generalized eigenvalues) is imported unchanged from
intake/raw/plans_2026-11-20/level_join/scratch/phi4_lower.py.
Run (repository root): sage -python intake/raw/plans_2026-11-21/exponent_lower/scratch/exponent_lower.py          (T1-T3)
                       sage -python intake/raw/plans_2026-11-21/exponent_lower/scratch/exponent_lower.py mass     (the limit over the levels)
"""
import os, sys, time, importlib.util
import numpy as np

os.environ.pop('P4_PP', None)
spec = importlib.util.spec_from_file_location('pl', os.path.join('intake', 'raw', 'plans_2026-11-20', 'level_join', 'scratch', 'phi4_lower.py'))
pl = importlib.util.module_from_spec(spec); sys.modules['pl'] = pl; spec.loader.exec_module(pl)
be = pl.be
T, NQ = 1500.0, 6000


def pk(m):
    for p in range(2, m + 1):
        if m % p == 0:
            k = 0; n = m
            while n % p == 0:
                n //= p; k += 1
            return (p, k) if n == 1 else None


PP = [m for m in range(2, 21) if pk(m)]                    # prime powers <= 20 = 2 sqrt(100)
pl.PP = PP
pl.LAM = {m: be.vonmangoldt(m) for m in PP}
SIGH = {m: float(pl.SIG[m]) for m in PP}                   # photon, Hecke: sigma(m)
SIGE = {m: float(m + 1) for m in PP}                       # photon, exponents: p^x + 1


def brandt2(p):
    from sage.all import BrandtModule
    M = BrandtModule(p)
    Bs = {m: np.array(M.hecke_matrix(m).numpy(dtype=float)) for m in PP}
    B2 = Bs[2]; n = B2.shape[0]
    w = np.full(n, np.nan); w[0] = 1.0; stack = [0]
    while stack:
        i = stack.pop()
        for j in range(n):
            if np.isnan(w[j]) and B2[i, j] != 0:
                w[j] = w[i] * B2[j, i] / B2[i, j]; stack.append(j)
    sw = np.sqrt(w)
    SH = {m: (Bs[m] * sw[None, :]) / sw[:, None] for m in PP}
    SH[1] = np.eye(n)
    SE = {}
    for m in PP:
        p0, k = pk(m)
        SE[m] = SH[m] if k == 1 else SH[m] - p0 * SH[m // (p0 * p0)]
    ev, V = np.linalg.eigh((SH[2] + SH[2].T) / 2)
    gold = np.zeros(n, dtype=bool)
    for r in pl.GOLD:
        gold |= np.abs(ev - r) < 1e-7
    P = V[:, gold] @ V[:, gold].T
    out = dict(p=p, dim=n, ngold=int(gold.sum()))
    for name, S in (('H', SH), ('E', SE)):
        nn = len(PP); TQ = np.zeros((nn, nn)); TG = np.zeros((nn, nn))
        for i, m in enumerate(PP):
            for j, k in enumerate(PP):
                TQ[i, j] = np.trace(S[m] @ S[k]); TG[i, j] = np.trace(P @ S[m] @ P @ S[k])
        out[name] = dict(TQ=TQ, TG=TG)
        # largest normalised eigenvalue off the photon, at the prime powers
        ram = {}
        for m in (4, 8, 9, 16):
            e = np.sort(np.linalg.eigvalsh((S[m] + S[m].T) / 2))[:-1]         # the photon is the top eigenvalue
            ram[m] = float(np.max(np.abs(e)) / np.sqrt(m))
        out[name]['ram'] = ram
    return out


def forms2(b, name):
    f = 12.0 / (b['p'] - 1)
    mm = np.array(PP, dtype=float)
    sig = np.array([(SIGH if name == 'H' else SIGE)[m] for m in PP])
    nN = np.outer(mm, mm)
    QE = f * (b[name]['TQ'] / nN - np.outer(sig, sig) / nN)
    G = f * b[name]['TG'] / nN
    return {'QE': QE, 'QE+G': 0.75 * QE + 2 * G}


def comb(y, taus):
    return sum(be.vonmangoldt(n) / np.sqrt(n) * np.cos(taus * np.log(n)) for n in range(2, int(y) + 1))


def rung_kernel(y, taus, q):
    k = be.archK(taus); lq = np.log(q)
    s2 = np.sin(taus * lq) ** 2; c2 = np.cos(taus * lq) ** 2
    return (1 / np.pi) * (4 * q * s2 * k - 2 * (4 * q * comb(y, taus) - 4 * q * c2 * comb(q * q * y, taus)))


def gram(sp, y, q):
    taus, tw = be.tau_grid(T)
    K = rung_kernel(y, taus, q) * tw
    n = sp['F'].shape[1]; Gm = np.zeros((n, n))
    for a0 in range(0, len(taus), 1500):
        t = taus[a0:a0 + 1500]
        gh = np.cos(np.outer(t, sp['wn'])) @ sp['F']
        Gm += gh.T @ (gh * K[a0:a0 + 1500, None])
    return Gm


def geig(F, D):
    try:
        return pl.gen_eig(F, D)
    except Exception:
        return (float('nan'), float('nan'))


def mass_form(name):
    """the limit of QE over the levels (the 20 Nov T3: the level sum A tends to the (p-1)/12 terms of the trace formula):
    X_m = sum_j coef_j T_j (Hecke: T_m; exponents: T_m - p T_{m/p^2}), Tr(T_j T_l) = sum_{d | (j, l)} d Tr T_{jl/d^2},
    and Tr T_k carries (p-1)/12 exactly when k is a square."""
    def expo(m):
        p0, k = pk(m)
        return {m: 1.0} if (name == 'H' or k == 1) else {m: 1.0, m // (p0 * p0): -float(p0)}
    sq = lambda k: int(round(np.sqrt(k))) ** 2 == k
    mt = lambda j, l: sum(d for d in range(1, min(j, l) + 1) if j % d == 0 and l % d == 0 and sq(j * l // (d * d)))
    M = np.zeros((len(PP), len(PP)))
    for i, m in enumerate(PP):
        for j, n in enumerate(PP):
            M[i, j] = sum(cj * cl * mt(a_, b_) for a_, cj in expo(m).items() for b_, cl in expo(n).items()) / (m * n)
    return M


def mass_mode():
    t0 = time.time()
    np.set_printoptions(linewidth=220, precision=4, suppress=True)
    MH, ME = mass_form('H'), mass_form('E')
    ix = [PP.index(m) for m in (2, 4, 8, 16)]
    print("limit form over the levels, entries at m, n in (2, 4, 8, 16), times m n:")
    print("Hecke:\n" + str(np.array([[MH[i, j] * PP[i] * PP[j] for j in ix] for i in ix])))
    print("exponents:\n" + str(np.array([[ME[i, j] * PP[i] * PP[j] for j in ix] for i in ix])), flush=True)
    XS = [5.0, 7.0, 11.0, 17.0, 25.0, 40.0, 70.0, 100.0]
    RH_, RE_ = [], []
    for x in XS:
        L = np.log(x) / 2
        sp = pl.space(x, [(lambda L: (lambda w: be.qbump(np.asarray(w, dtype=float), L)))(L)], T, NQ)
        RH_.append(pl.evalform(MH, sp)[0][0, 0] / sp['D'][0, 0]); RE_.append(pl.evalform(ME, sp)[0][0, 0] / sp['D'][0, 0])
    print(f"battery window, x = {XS}: limit QE / D_zeta")
    print("   Hecke    : " + " ".join(f"{v:9.3g}" for v in RH_))
    print("   exponents: " + " ".join(f"{v:9.3g}" for v in RE_), flush=True)
    for y in (17.0, 40.0, 100.0):
        for N in (8, 16, 32):
            sp = pl.loc_space(y, N, T, NQ)
            print(f"   y {y:g} N {N:2d}: [c_min, c_max] of (limit QE, D_zeta): Hecke [{geig(pl.evalform(MH, sp)[0], sp['D'])[0]:.3g}, "
                  f"{geig(pl.evalform(MH, sp)[0], sp['D'])[1]:.3g}], exponents [{geig(pl.evalform(ME, sp)[0], sp['D'])[0]:.3g}, "
                  f"{geig(pl.evalform(ME, sp)[0], sp['D'])[1]:.3g}]  ({time.time() - t0:.0f} s)", flush=True)


if __name__ == '__main__' and len(sys.argv) > 1 and sys.argv[1] == 'mass':
    mass_mode()
elif __name__ == '__main__':
    t0 = time.time()
    np.set_printoptions(linewidth=220)
    LEVELS = [101, 167, 2003]
    BR = {p: brandt2(p) for p in LEVELS}
    print(f"prime powers m = {PP}; Brandt modules at {LEVELS} ({time.time() - t0:.0f} s); golden dims " +
          ", ".join(f"{p}: {BR[p]['ngold']}" for p in LEVELS), flush=True)
    print("largest |eigenvalue|/sqrt(m) off the photon at m = 4, 8, 9, 16 (exponent form: bound 2; Hecke: x + 1 = 3, 4, 3, 5):")
    for p in LEVELS:
        print(f"   p {p:5d}: Hecke " + " ".join(f"{m}: {BR[p]['H']['ram'][m]:.4f}" for m in (4, 8, 9, 16)) +
              "  |  exponents " + " ".join(f"{m}: {BR[p]['E']['ram'][m]:.4f}" for m in (4, 8, 9, 16)), flush=True)
    K = {(p, nm): forms2(BR[p], nm) for p in LEVELS for nm in 'HE'}

    # ---- T1: single windows ----
    XS = [5.0, 7.0, 11.0, 17.0, 25.0, 40.0, 70.0, 100.0]
    print(f"\n== T1: the battery window (qbump) at levels x = {XS}; grids nq = {NQ}, tau <= {T:g} ==", flush=True)
    WIN = {}
    for x in XS:
        L = np.log(x) / 2
        WIN[x] = pl.space(x, [(lambda L: (lambda w: be.qbump(np.asarray(w, dtype=float), L)))(L)], T, NQ)
        WIN[x]['D2'] = gram(WIN[x], x, 4.0)
        WIN[x]['D1chk'] = gram(WIN[x], x, 2.0)
    D1 = np.array([WIN[x]['D'][0, 0] for x in XS]); D2 = np.array([WIN[x]['D2'][0, 0] for x in XS])
    print("rung 1 deficit D_zeta: " + " ".join(f"{v:.5g}" for v in D1) + "   (20 Nov: 386.6 216.9 81.77 27.22 at x = 5, 7, 11, 17)")
    print("   same from this file's kernel at q = 2: " + " ".join(f"{WIN[x]['D1chk'][0, 0]:.5g}" for x in XS))
    print("rung 2 deficit D^(2) (q = 4): " + " ".join(f"{v:.5g}" for v in D2))
    print("a-vectors a_m = Lambda(m) v(log m):")
    for x in XS:
        print(f"   x = {x:5g}: " + " ".join(f"{m}:{a:.3g}" for m, a in zip(PP, WIN[x]['A'][0]) if a != 0), flush=True)
    for tgt, Dv in (('rung 1', D1), ('rung 2', D2)):
        print(f"-- ratio witness / deficit, target {tgt} --")
        for c in ('QE+G', 'QE'):
            for p in LEVELS:
                for nm in 'HE':
                    R = np.array([pl.evalform(K[(p, nm)][c], WIN[x])[0][0, 0] for x in XS]) / Dv
                    print(f"   {c:5s} p {p:5d} {'Hecke    ' if nm == 'H' else 'exponents'}: " + " ".join(f"{v:9.3g}" for v in R) +
                          f" | max {R.max():.3g}", flush=True)
    print("-- difference version 8 F(v) - F(T_2 v) over D_zeta (rung 1) --")
    for p in LEVELS:
        for nm in 'HE':
            R = np.array([pl.evalform(K[(p, nm)]['QE+G'], WIN[x])[1][0, 0] for x in XS]) / D1
            print(f"   QE+G  p {p:5d} {'Hecke    ' if nm == 'H' else 'exponents'}: " + " ".join(f"{v:9.3g}" for v in R) +
                  f" | min {R.min():.3g}", flush=True)

    # ---- T2: generalized eigenvalues on localized windows ----
    print("\n== T2: [c_min, c_max] of (witness, deficit) on N localized pole-free windows at level y (loc_space of the 20 Nov test) ==",
          flush=True)
    for y in (5.0, 17.0, 40.0, 100.0):
        for N in (8, 16, 32):
            sp = pl.loc_space(y, N, T, NQ)
            Dy1 = sp['D']; Dy2 = gram(sp, y, 4.0)
            e1 = np.linalg.eigvalsh(Dy1); e2 = np.linalg.eigvalsh(Dy2)
            print(f"y {y:g} N {N:2d}: rung 1 deficit Gram eigenvalues [{e1.min():.3g}, {e1.max():.3g}], rung 2 [{e2.min():.3g}, {e2.max():.3g}]"
                  f"  ({time.time() - t0:.0f} s)", flush=True)
            for c in ('QE+G', 'QE'):
                for p in (167, 2003):
                    line = f"   {c:5s} p {p:5d}:"
                    for nm in 'HE':
                        Fm, Fd = pl.evalform(K[(p, nm)][c], sp)
                        a1, b1 = geig(Fm, Dy1); a2, b2 = geig(Fm, Dy2) if e2.min() > 0 else (float('nan'), float('nan'))
                        ad, bd = geig(Fd, Dy1)
                        line += (f"  {'Hecke' if nm == 'H' else 'expon'}: vs rung 1 [{a1:8.3g},{b1:8.3g}] vs rung 2 [{a2:8.3g},{b2:8.3g}]"
                                 f" diff-version min {ad:8.3g}")
                    print(line, flush=True)

    # ---- T3: windows concentrating at a point log m ----
    print("\n== T3: v_r = b((w - c)/r) + b((w + c)/r) - k bump(w/L) (pole-free), y = 40: ratio QE / D_zeta at p = 2003 ==", flush=True)
    y = 40.0; L = np.log(y) / 2
    wn, wt = be.nodes(L, NQ)
    wide = lambda w: be.bump(np.asarray(w, dtype=float), L)
    M0w = np.sum(wide(wn) * np.exp(-wn / 2) * wt)
    for c in (np.log(2.0), np.log(4.0), np.log(5.0)):
        for r in (0.2, 0.1, 0.05, 0.025, 0.0125):
            f = (lambda c, r: (lambda w: be.bump(np.asarray(w, dtype=float) - c, r) + be.bump(np.asarray(w, dtype=float) + c, r)))(c, r)
            k = np.sum(f(wn) * np.exp(-wn / 2) * wt) / M0w
            g = (lambda f, k: (lambda w: f(w) - k * wide(w)))(f, k)
            sp = pl.space(y, [g], T if r > 0.03 else 4000.0, NQ if r > 0.03 else 9000)
            D = sp['D'][0, 0]
            FH = pl.evalform(K[(2003, 'H')]['QE'], sp)[0][0, 0]; FE = pl.evalform(K[(2003, 'E')]['QE'], sp)[0][0, 0]
            print(f"   c = log {np.exp(c):.0f}, r = {r:7.4f}: D_zeta = {D:10.4g} | Hecke {FH / D:9.4g} | exponents {FE / D:9.4g}", flush=True)
    print(f"elapsed {time.time() - t0:.0f} s")
