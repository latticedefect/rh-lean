"""
268_minimizer_vs_goldstone.sage (2026-09-02)

(i) Polya's kernel Phi(u) = sum_n (2 pi^2 n^4 e^{9u/2} - 3 pi n^2 e^{5u/2}) exp(-pi n^2 e^{2u});
    gates: evenness, int Phi = Xi(0) = xi(1/2).
(ii) The identity W(Phi) = 0: 1/2 + (1/pi) int_0^inf Xi(t)^2 k(t) dt - 2 sum_n Lambda(n) n^{-1/2} A_Phi(log n) = 0,
     k(t) = Re psi(1/4 + i t/2) - log pi.
(iii) Certified minimizers g_x (263.minimizers_mp, cosine basis N=28, 40 digits, unit norm), x = 3..7:
     overlap <g_x, Phi>/(|g_x||Phi|); sign changes of ghat_x on [0, T*] vs zeta zeros; envelopes
     ghat_x/Xi and ghat_x/Z at inter-zero midpoints. T* = 2 pi e x.
Receipt: _out/268_minimizer_vs_goldstone.json
"""
import json, os, time
import importlib.util, importlib.machinery
import mpmath as mp

HERE = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.join(HERE, "_out", "268_minimizer_vs_goldstone.json")
_loader = importlib.machinery.SourceFileLoader("m263", os.path.join(HERE, "263_emap_radical_test.sage"))
_spec = importlib.util.spec_from_loader("m263", _loader)
m263 = importlib.util.module_from_spec(_spec)
_loader.exec_module(m263)
mp.mp.dps = 30
t0 = time.time()
out = {}


def Phi(u, N=80):
    u = mp.mpf(u)
    e2u = mp.exp(2 * u)
    tot = mp.mpf(0)
    for n in range(1, N + 1):
        tot += (2 * mp.pi ** 2 * n ** 4 * mp.exp(9 * u / 2) - 3 * mp.pi * n ** 2 * mp.exp(5 * u / 2)) * mp.exp(-mp.pi * n * n * e2u)
    return tot


def xi(s):
    return mp.mpf(1) / 2 * s * (s - 1) * mp.pi ** (-s / 2) * mp.gamma(s / 2) * mp.zeta(s)


def gPhi(u):
    """the kernel whose cosine transform is Xi: g = 2 Phi (int g = Xi(0))."""
    return 2 * Phi(u)


def Xi(tau):
    return mp.re(xi(mp.mpf(1) / 2 + 1j * mp.mpf(tau)))


def karch(tau):
    return mp.re(mp.digamma(mp.mpf(1) / 4 + 1j * mp.mpf(tau) / 2)) - mp.log(mp.pi)


# ---- (i) gates
ev = max(abs(Phi(u) - Phi(-u)) for u in [mp.mpf("0.3"), mp.mpf("0.7"), mp.mpf("1.1")])
intg = mp.quad(gPhi, [-3, -1, 0, 1, 3])
Xi0 = Xi(0)
M0 = mp.quad(lambda u: gPhi(u) * mp.exp(-u / 2), [-3, -1, 0, 1, 3])
Xi_check = mp.quad(lambda u: gPhi(u) * mp.cos(mp.mpf(10) * u), [-3, -1, 0, 1, 3])
out["gates"] = dict(Phi_evenness_maxdev=float(ev), int_g=float(intg), Xi_0=float(Xi0), int_minus_Xi0=float(intg - Xi0),
                    M0_g=float(M0), xi_0_expected=0.5, Xi_10_from_g=float(Xi_check), Xi_10_direct=float(Xi(10)),
                    Phi_0=float(Phi(0)), Phi_1=float(Phi(1)), Phi_097=float(Phi(mp.mpf("0.97"))))
print(f"gates: |Phi(u)-Phi(-u)| max {float(ev):.2e}; int g = {float(intg):.12f} vs Xi(0) = {float(Xi0):.12f}; M0(g) = {float(M0):.12f} (xi(0) = 0.5); Xi(10) from g {float(Xi_check):.10e} direct {float(Xi(10)):.10e}; Phi(0)={float(Phi(0)):.6f} Phi(1)={float(Phi(1)):.3e}", flush=True)

# ---- (ii) the identity W(Phi) = 0
arch = mp.quad(lambda t: Xi(t) ** 2 * karch(t), [0, 5, 15, 30, 60, 120]) / mp.pi
def A_Phi(tshift):
    return mp.quad(lambda u: gPhi(u) * gPhi(u + tshift), [-3, -1, 0, 1, 3])
comb = mp.mpf(0)
comb_terms = {}
for n in range(2, 41):
    p = m263.__dict__.get("prime_power", None)
    # prime power test
    m, q = n, 2
    pp = None
    while q * q <= m:
        if m % q == 0:
            k = m
            while k % q == 0:
                k //= q
            pp = q if k == 1 else None
            break
        q += 1
    if pp is None and all(n % q for q in range(2, int(n ** 0.5) + 1)):
        pp = n
    if pp is None:
        continue
    term = 2 * mp.log(pp) / mp.sqrt(n) * A_Phi(mp.log(n))
    comb += term
    comb_terms[n] = float(term)
pole = 2 * M0 ** 2   # = 2 xi(0)^2 = 1/2
W_Phi = pole + arch - comb
out["identity"] = dict(pole_2M0sq=float(pole), arch=float(arch), comb=float(comb), W_Phi=float(W_Phi),
                       relative=float(W_Phi / (abs(pole) + abs(arch) + abs(comb))), comb_terms=comb_terms)
print(f"identity: 2M0^2 = {float(pole):.12f}, arch = {float(arch):.12f}, comb = {float(comb):.12f}  ->  W(Phi) = {float(W_Phi):.3e}  (relative {float(W_Phi/(abs(pole)+abs(arch)+abs(comb))):.2e})   {time.time()-t0:.0f}s", flush=True)

# ---- (iii) minimizers vs Phi / Xi / Z
K = 40
zeros = [mp.zetazero(k).imag for k in range(1, K + 1)]
normPhi2 = mp.quad(lambda u: gPhi(u) ** 2, [-3, -1, 0, 1, 3])


def ghat_cos(c, a, tau):
    tot = mp.mpf(0)
    for j, cj in enumerate(c):
        if cj == 0:
            continue
        b = j * mp.pi / a
        for s in (b, -b):
            uu = tau + s
            tot += cj * (a if abs(uu) < mp.mpf(10) ** (-25) else mp.sin(uu * a) / uu)
    return tot


def g_cos(c, a, w):
    return sum(cj * mp.cos(j * mp.pi * w / a) for j, cj in enumerate(c))


levels = []
for x in [3.0, 4.0, 5.0, 6.0, 7.0]:
    tx = time.time()
    a_f, vecs = m263.minimizers_mp(x, N=28, dps=40, nvec=1)
    mp.mp.dps = 30
    a = mp.mpf(a_f)
    lam, cfl = vecs[0]
    c = [mp.mpf(float(v)) for v in cfl]
    norm2 = sum((c[j] ** 2) * (2 * a if j == 0 else a) for j in range(len(c)))
    # overlap with Phi in w-space
    ov = mp.quad(lambda w: g_cos(c, a, w) * gPhi(w), [-a, -a / 2, 0, a / 2, a])
    cosang = ov / (mp.sqrt(norm2) * mp.sqrt(normPhi2))
    # sign of g at 0 (orientation) and positivity of g on the window
    g0 = g_cos(c, a, 0)
    sgn = 1 if g0 > 0 else -1
    gmin = min(sgn * g_cos(c, a, a * mp.mpf(k) / 50) for k in range(51))
    # zeros of ghat on [0, T*]
    Tstar = 2 * mp.pi * mp.e * x
    grid = [Tstar * mp.mpf(k) / 3000 for k in range(3001)]
    vals = [ghat_cos(c, a, t) for t in grid]
    schg = []
    for k in range(1, len(grid)):
        if vals[k - 1] * vals[k] < 0:
            lo, hi = grid[k - 1], grid[k]
            flo = vals[k - 1]
            for _ in range(40):
                mid = (lo + hi) / 2
                fm = ghat_cos(c, a, mid)
                if flo * fm <= 0:
                    hi = mid
                else:
                    lo, flo = mid, fm
            schg.append((lo + hi) / 2)
    zbelow = [z for z in zeros if z < Tstar]
    matches = []
    for z0 in schg:
        d = min((abs(z0 - z), z) for z in zeros)
        matches.append(dict(ghat_zero=float(z0), nearest_zeta_zero=float(d[1]), dist=float(d[0])))
    n_extra = sum(1 for mtc in matches if mtc["dist"] > 0.05)
    # envelopes at midpoints between consecutive zeta zeros below T*
    env = []
    for k in range(len(zbelow) - 1):
        m_ = (zbelow[k] + zbelow[k + 1]) / 2
        gh = ghat_cos(c, a, m_) / mp.sqrt(norm2)
        env.append(dict(mid=float(m_), ghat=float(gh), Xi=float(Xi(m_)), Z=float(mp.siegelz(m_)),
                        ratio_Xi=float(gh / Xi(m_)), ratio_Z=float(gh / mp.siegelz(m_))))
    rec = dict(x=x, a=float(a), lam_min=float(lam), overlap_cos=float(cosang), g0_sign=sgn, g_min_over_window=float(gmin),
               T_star=float(Tstar), n_zeta_zeros_below_Tstar=len(zbelow), n_sign_changes_ghat=len(schg),
               n_unmatched_gt_0p05=n_extra, matches=matches, envelope=env, elapsed_s=time.time() - tx)
    levels.append(rec)
    out["levels"] = levels
    with open(OUT, "w") as f:
        json.dump(out, f, indent=1, default=float)
    print(f"\n=== x={x:.0f} a={float(a):.4f} lam={float(lam):.2e} overlap<g,Phi>={float(cosang):+.6f}  g(0) sign {sgn:+d}, min sgn*g on window {float(gmin):+.3e}")
    print(f"    zeta zeros below T*={float(Tstar):.1f}: {len(zbelow)};  sign changes of ghat on [0,T*]: {len(schg)};  unmatched (>0.05 from a zeta zero): {n_extra}")
    for mtc in matches:
        print(f"      ghat zero {mtc['ghat_zero']:9.4f}  nearest zeta zero {mtc['nearest_zeta_zero']:9.4f}  dist {mtc['dist']:.2e}")
    print("    envelope at inter-zero midpoints: mid   ghat/|g|      ghat/Xi      ghat/Z")
    for e in env:
        print(f"      {e['mid']:8.3f}  {e['ghat']:+.4e}  {e['ratio_Xi']:+.4e}  {e['ratio_Z']:+.4e}")
    print(f"    {time.time()-tx:.0f}s", flush=True)
print("saved", OUT, f"{time.time()-t0:.0f}s total")
