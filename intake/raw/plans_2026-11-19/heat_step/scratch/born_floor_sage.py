"""Quick test (not a receipt): the Born witness and its difference version redone in Sage with rigorous pieces.
Tom, 2026-11-19: "retest the born floor now in sage", "Yes, rerun it". Replaces the numpy parts of born_exact / born_deficit:
  * the Hecke-2 eigenvalues of the Brandt module of level p: the characteristic polynomial of BrandtModule(p).hecke_matrix(2)
    factored over ZZ, the roots of each factor isolated in RealIntervalField(300) and converted to balls, multiplicities kept; the photon is the root 3;
  * ghat(tau) = (tau^2 + 1/4) hhat(tau) for g = h/4 - h'', h(w) = exp(1 - 1/(1 - (w/L)^2)), L = log(x)/2, by arb's integrator on
    [-1 + 1/200, 1 - 1/200] (u = w/L) with the two end segments bounded by h(1 - 1/200) (about e^-99);
  * B(p, x) = 2 sum_cusp ghat(theta_i/log 2)^2 and D(p, x) = 2 sum_cusp (8 - t_i^2) ghat(theta_i/log 2)^2, theta_i = arccos(t_i/(2 sqrt 2)).
The windows' W(x) and D_zeta(x) are those of born_deficit.json (float64 there; the ratios below only use them as fixed scales).
Run (repository root): sage -python intake/raw/plans_2026-11-19/heat_step/scratch/born_floor_sage.py
"""
import json, time
from sage.all import BrandtModule, QQ, RealBallField, ComplexBallField, PolynomialRing, ZZ, RealIntervalField
from sage.parallel.decorate import parallel

XS = [2, 3, 5, 11]
LEVELS = [101, 167, 263, 389, 503, 701, 1009, 1511, 2003, 3001]
PREC = 128


def ghat_fn(x):
    C = ComplexBallField(PREC); R = RealBallField(PREC)
    L = R(x).log() / 2; eps = R(1) / 200
    tailb = (2 * L * eps * (R(1) - 1 / (1 - (1 - eps) ** 2)).exp()).upper()

    def ghat(tau):
        f = lambda u, _: (1 - 1 / (1 - u * u)).exp() * (C(tau) * L * u).cos() * L
        I = C.integral(f, -1 + eps, 1 - eps)
        return (R(tau) ** 2 + R(1) / 4) * I.real().add_error(tailb)
    return ghat


@parallel(ncpus=15)
def level(p):
    R = RealBallField(PREC)
    t0 = __import__('time').time()
    M = BrandtModule(p).hecke_matrix(2)
    cp = M.charpoly()
    eig = []
    for f, e in cp.change_ring(ZZ).factor():
        for r in f.roots(RealIntervalField(300), multiplicities=False):
            eig += [R(r)] * e
    dim = M.nrows()
    assert len(eig) == dim
    iph = min(range(dim), key=lambda i: abs(eig[i] - 3).upper())
    assert abs(eig[iph] - 3).upper() < 1e-30
    cusp = [t for i, t in enumerate(eig) if i != iph]
    two_r2 = 2 * R(2).sqrt(); log2 = R(2).log()
    freqs = [(t / two_r2).arccos() / log2 for t in cusp]
    out = {}
    for x in XS:
        gh = ghat_fn(x)
        vals = [gh(fr) for fr in freqs]
        B = 2 * sum(v ** 2 for v in vals)
        D = 2 * sum((8 - t ** 2) * v ** 2 for t, v in zip(cusp, vals))
        out[x] = (str(B), str(D), float(B.mid()), float(D.mid()), float(B.rad()), float(D.rad()))
    return dict(p=p, dim=dim, max_cusp=float(max(abs(t).upper() for t in cusp)), seconds=__import__('time').time() - t0, win=out)


t_start = time.time()
ref = json.load(open('intake/raw/plans_2026-11-19/heat_step/scratch/born_deficit.json'))['windows']
rows = sorted((r for _, r in level(LEVELS)), key=lambda r: r['p'])
print(f"levels {LEVELS}, windows {XS}, wall {time.time() - t_start:.1f} s")
for r in rows:
    Bw = [r['win'][x][2] / ref[f"{float(x)}"]['W'] for x in XS]
    Dz = [r['win'][x][3] / ref[f"{float(x)}"]['D'] for x in XS]
    print(f"p {r['p']:5d} dim {r['dim']:4d} max|t_cusp| {r['max_cusp']:.4f}: B/W " + " ".join(f"{v:8.4g}" for v in Bw)
          + f"  (B/W/dim at x=2: {Bw[0] / r['dim']:.5f}) | D/D_zeta " + " ".join(f"{v:8.4g}" for v in Dz)
          + f"  spread {max(Dz) / min(Dz):7.3f} | max ball radius {max(max(r['win'][x][4], r['win'][x][5]) for x in XS):.1e}")
json.dump(rows, open('intake/raw/plans_2026-11-19/heat_step/scratch/born_floor_sage.json', 'w'), indent=1)
