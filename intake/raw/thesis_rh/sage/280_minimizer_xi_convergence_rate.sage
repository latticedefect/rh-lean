"""
280_minimizer_xi_convergence_rate.sage (2026-09-02)

W4 (Connes chain A, step (ii)/Hurwitz): quantitative locally-uniform convergence
ghat_x(tau) -> c(x) * Xi(tau) on compact strips |Im tau| <= sigma0, and a direct
search for non-real zeros of the entire function ghat_x (Theorem 6.1's claim, on
our own object).

Decomposition (unconditional, radical property W(Phi)=0 verified in 268/269):
  g_x - c*2Phi = r_x*1_I - (c*2Phi)*1_{I^c}      (I = (-a,a), a = log(x)/2)
  ghat_x(tau) - c*Xi(tau) = FT[r_x](tau) - FT[c*2Phi*1_{I^c}](tau)
Cauchy-Schwarz on each piece against the weight exp(2*sigma0*|w|) predicts, since
||r_x||_{L2(I)} ~ x^{-1.15} (268's 1-|cos| ~ x^{-2.3}) and the exterior term is
three-plus orders smaller (269's ||tail||_{L2} at x=5,7 measured directly):
  sup_{|Im tau|<=sigma0} |ghat_x(tau)/c - Xi(tau)|  ~  x^{sigma0/2 - 1.15}
predicted to converge for sigma0 < 2.30 and to fail this particular (lossy)
bound for sigma0 >= 2.30. Registered BEFORE the run:

P-W4a: at sigma0 = 0.25, T = 30 (x = 3..7, ghat_x closed-form cosine-basis sum,
  Xi via mpmath zeta/gamma), the sup error over the grid decays in x with fitted
  exponent near sigma0/2 - 1.15 = -1.025 (order of magnitude, not exact).
P-W4b: ghat_x has NO non-real zeros in the probed box (Re tau in [0,30],
  0 < Im tau <= 1) -- grid modulus-minimum scan plus Newton root search from the
  lowest-modulus grid points; falsifier = a Newton root that converges away from
  the real axis (|Im tau| not decaying to 0 under refinement).

Reuses 263's minimizers_mp (cosine basis N=28, mpmath 40 digits) and 268/269's
Phi/gPhi/ghat_cos machinery. Single process. Receipt: _out/280_*.json
"""
import json, os, time, importlib.util, importlib.machinery
import mpmath as mp

HERE = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.join(HERE, "_out", "280_minimizer_xi_convergence_rate.json")
os.makedirs(os.path.join(HERE, "_out"), exist_ok=True)

_loader = importlib.machinery.SourceFileLoader("m263", os.path.join(HERE, "263_emap_radical_test.sage"))
_spec = importlib.util.spec_from_loader("m263", _loader)
m263 = importlib.util.module_from_spec(_spec)
_loader.exec_module(m263)

DPS = 30
mp.mp.dps = DPS
t0 = time.time()
out = {"registered_predictions": {
    "P-W4a": "sup_{|Im tau|<=0.25,|Re tau|<=30} |ghat_x(tau)/c - Xi(tau)| decays in x "
             "with fitted exponent near sigma0/2 - 1.15 = -1.025 (x = 3..7)",
    "P-W4b": "no non-real zeros of ghat_x in Re tau in [0,30], 0 < Im tau <= 1 "
             "(grid modulus scan + Newton root search from lowest-modulus points)",
    "derived_law": "sup on strip sigma0 ~ x^{sigma0/2 - 1.15}; predicted to converge "
                    "for sigma0 < 2.30, predicted (by this lossy Cauchy-Schwarz bound "
                    "only) to fail for sigma0 >= 2.30"}}


def save():
    with open(OUT, "w") as f:
        json.dump(out, f, indent=1, default=str)


def Phi(u, N=60):
    u = abs(mp.mpf(u))
    e2u = mp.exp(2 * u)
    return mp.fsum((2 * mp.pi ** 2 * n ** 4 * mp.exp(9 * u / 2) - 3 * mp.pi * n ** 2 * mp.exp(5 * u / 2))
                    * mp.exp(-mp.pi * n * n * e2u) for n in range(1, N + 1))


def gPhi(u):
    return 2 * Phi(u)


def xi_s(s):
    return mp.mpf(1) / 2 * s * (s - 1) * mp.pi ** (-s / 2) * mp.gamma(s / 2) * mp.zeta(s)


def Xi_c(tau):
    """Xi(tau) for tau real OR complex -- no premature real-part truncation."""
    return xi_s(mp.mpf(1) / 2 + 1j * tau)


def g_cos(c, a, w):
    return mp.fsum(cj * mp.cos(j * mp.pi * mp.mpf(w) / a) for j, cj in enumerate(c))


def ghat_cos(c, a, tau):
    """FT of sum_j c_j cos(j pi w/a) * 1_{|w|<a}, closed form, tau real or complex."""
    tau = mp.mpc(tau) if not isinstance(tau, (mp.mpc,)) else tau
    tot = mp.mpc(0)
    for j, cj in enumerate(c):
        if cj == 0:
            continue
        b = j * mp.pi / a
        for s in (b, -b):
            uu = tau + s
            tot += cj * (a if abs(uu) < mp.mpf(10) ** (-25) else mp.sin(uu * a) / uu)
    return tot


levels = []
for x in (3.0, 4.0, 5.0, 6.0, 7.0):
    tx = time.time()
    a_f, vecs = m263.minimizers_mp(x, N=28, dps=40, nvec=1)
    mp.mp.dps = DPS
    a = mp.mpf(a_f)
    lam, cfl = vecs[0]
    g0 = mp.fsum(mp.mpf(float(v)) for v in cfl)  # cos(0*.)=1 -> g(0)
    sgn = 1 if g0 > 0 else -1
    c = [sgn * mp.mpf(float(v)) for v in cfl]
    norm2 = mp.fsum((c[j] ** 2) * (2 * a if j == 0 else a) for j in range(len(c)))
    # scale c_x: LS projection of g onto gPhi in w-space (269's "scale")
    ov = mp.quad(lambda w: g_cos(c, a, w) * gPhi(w), [-a, -a / 2, 0, a / 2, a])
    nP = mp.quad(lambda u: gPhi(u) ** 2, [-mp.mpf("2.5"), 0, mp.mpf("2.5")])
    scale = ov / nP
    r_norm2 = norm2 - 2 * scale * ov + scale ** 2 * mp.quad(lambda u: gPhi(u) ** 2, [-a, 0, a])
    r_norm2 = max(r_norm2, mp.mpf(0))

    # ---- P-W4a: sup error on strips ----
    T = 30
    re_grid = [mp.mpf(k) * T / 12 for k in range(13)]
    aerr = {}
    for sigma0 in ("0.0", "0.25", "1.0", "2.0", "3.0"):
        s0 = mp.mpf(sigma0)
        errs = []
        for rr in re_grid:
            tau = rr + 1j * s0
            gh = ghat_cos(c, a, tau) / scale
            xv = Xi_c(tau)
            errs.append(float(abs(gh - xv)))
        aerr[sigma0] = dict(max_err=max(errs), argmax_re=float(re_grid[errs.index(max(errs))]))
    out.setdefault("A_strip_error", {})[str(x)] = aerr
    save()

    # ---- real zeros of ghat_x on [0, T] (coarse grid + bisection), for reference ----
    ng = 300
    grid = [mp.mpf(k) * T / ng for k in range(ng + 1)]
    vals = [float(ghat_cos(c, a, t).real) for t in grid]
    zeros_real = []
    for k in range(1, len(grid)):
        if vals[k - 1] * vals[k] < 0:
            lo, hi = grid[k - 1], grid[k]
            flo = vals[k - 1]
            for _ in range(30):
                mid = (lo + hi) / 2
                fm = float(ghat_cos(c, a, mid).real)
                if flo * fm <= 0:
                    hi = mid
                else:
                    lo, flo = mid, fm
            zeros_real.append(float((lo + hi) / 2))

    # ---- P-W4b: grid modulus scan off the real axis ----
    im_vals = [mp.mpf(v) for v in ("0.05", "0.1", "0.2", "0.4", "0.8", "1.0")]
    re_vals2 = [mp.mpf(k) * T / 40 for k in range(41)]
    grid_min = None
    for iv in im_vals:
        for rv in re_vals2:
            val = abs(ghat_cos(c, a, rv + 1j * iv))
            if grid_min is None or val < grid_min[0]:
                grid_min = (float(val), float(rv), float(iv))
    # typical scale: median |ghat| along Im=0.05 slice
    scale_vals = sorted(float(abs(ghat_cos(c, a, rv + 1j * im_vals[0]))) for rv in re_vals2)
    typical = scale_vals[len(scale_vals) // 2]

    # ---- Newton root search from midpoints between consecutive real zeros, seeded off-axis ----
    roots = []
    seeds = []
    for k in range(len(zeros_real) - 1):
        mid = (zeros_real[k] + zeros_real[k + 1]) / 2
        seeds.append(mp.mpf(mid) + 1j * mp.mpf("0.3"))
    seeds.append(mp.mpf(grid_min[1]) + 1j * mp.mpf(grid_min[2]))  # the grid minimum itself
    for s0 in seeds[:8]:
        try:
            r = mp.findroot(lambda t: ghat_cos(c, a, t), s0, solver="newton", tol=mp.mpf(10) ** (-20), maxsteps=60)
            roots.append(dict(seed_re=float(s0.real), seed_im=float(s0.imag),
                               root_re=float(r.real), root_im=float(r.imag)))
        except Exception as e:
            roots.append(dict(seed_re=float(s0.real), seed_im=float(s0.imag), error=str(e)))

    out.setdefault("B_zero_search", {})[str(x)] = dict(
        n_real_zeros_found=len(zeros_real), real_zeros=zeros_real[:15],
        grid_min_modulus=grid_min[0], grid_min_re=grid_min[1], grid_min_im=grid_min[2],
        typical_modulus_im0p05=typical, ratio_min_to_typical=grid_min[0] / typical if typical else None,
        newton_roots=roots)
    out["meta_" + str(x)] = dict(a=float(a), lam_min=float(lam), scale=float(scale),
                                  r_norm2=float(r_norm2), norm2=float(norm2), elapsed_s=time.time() - tx)
    save()
    print(f"x={x:.0f} a={float(a):.4f} scale={float(scale):.5f} ||r||^2={float(r_norm2):.3e} "
          f"lam={float(lam):.3e}  {time.time()-tx:.1f}s", flush=True)
    for sigma0 in ("0.0", "0.25", "1.0", "2.0", "3.0"):
        print(f"   sigma0={sigma0}: max|ghat/c - Xi| = {aerr[sigma0]['max_err']:.4e} "
              f"at Re tau = {aerr[sigma0]['argmax_re']:.2f}")
    print(f"   real zeros found on [0,{T}]: {len(zeros_real)}; grid-min |ghat| off-axis "
          f"= {grid_min[0]:.3e} at (Re,Im)=({grid_min[1]:.2f},{grid_min[2]:.2f}); "
          f"typical scale {typical:.3e}; ratio {grid_min[0]/typical if typical else float('nan'):.3e}")
    for rt in roots:
        if "error" in rt:
            print(f"     newton seed ({rt['seed_re']:.2f},{rt['seed_im']:.2f}) -> FAILED: {rt['error']}")
        else:
            print(f"     newton seed ({rt['seed_re']:.2f},{rt['seed_im']:.2f}) -> root "
                  f"({rt['root_re']:.4f},{rt['root_im']:.2e})")

out["elapsed_s_total"] = time.time() - t0
save()
print("saved", OUT, f"{time.time()-t0:.0f}s total")
