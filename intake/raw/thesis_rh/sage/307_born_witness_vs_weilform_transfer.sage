"""
307: the Born-witness transfer, measured.  2026-09-11

Swings directly at `RiemannHypothesis/FiniteBornPositivity.scaffold_born_tower_transfer`,
the ONE axiom of `rh_of_born_scaffold` (positivity already discharged by the theorem
`bornWitness_nonneg`).  The axiom asserts, for every window:

    exists bl : N -> BrandtLevel,  bornWitness (bl N) g  ->  weilForm x g.

Both sides computed here on the same concrete windows:

  weilForm x g   = 2*M0(g)^2 + (1/pi)*int_0^inf ghat(tau)^2 k(tau) dtau
                   - 2*sum_{n<=x} Lambda(n) n^{-1/2} A_g(log n)
      M0(g)      = int g(w) e^{-w/2} dw
      ghat(tau)  = int g(w) cos(tau w) dw
      k(tau)     = Re psi(1/4 + i tau/2) - log pi
      A_g(t)     = int g(w) g(w+t) dw
  bornWitness(p) = 2 * sum_i ghat(theta_i)^2,
      theta_i    = arccos( t_i / (2 sqrt 2) )   (arccos clips outside [-1,1])
      t_i        = eigenvalues of the Hecke-2 / Brandt operator at level p, q = 2

  IsWindow x g: even, smooth, supported in [-log(x)/2, log(x)/2].
  bathtubThreshold ~ 1.1925 (deep regime is x >= that).

Window used: the standard mollifier bump on [-L, L], L = log(x)/2,
  g(w) = exp(1 - 1/(1 - (w/L)^2)) for |w| < L, else 0.
Scaled copies are also run, since weilForm is quadratic-homogeneous while the
photon/Eisenstein term of bornWitness is 2*ghat(0)^2: the ratio is scale-free.

ETA: ~2-4 min (1-D numerical integrals + Brandt spectra for 8 levels).

Outputs: _out/307_born_witness_vs_weilform_transfer.jsonl (appended per row)
"""

import json, os
from mpmath import mp, digamma as mp_digamma, mpf, mpc

mp.dps = 30

OUT = "_out/307_born_witness_vs_weilform_transfer.jsonl"
os.makedirs("_out", exist_ok=True)
fh = open(OUT, "w")
def _san(v):
    if isinstance(v, dict):  return {k: _san(y) for k, y in v.items()}
    if isinstance(v, (list, tuple)): return [_san(y) for y in v]
    if isinstance(v, bool): return v
    if isinstance(v, (int, float, str)) or v is None: return v
    try:
        if v in ZZ: return int(v)
    except Exception: pass
    try:
        return float(v)
    except Exception:
        return str(v)

def row(d):
    fh.write(json.dumps(_san(d)) + "\n"); fh.flush()

# ----------------------------------------------------------------- the window
def make_window(L, amp=1.0):
    def g(w):
        w = float(w)
        if abs(w) >= L:
            return 0.0
        r = (w / L) ** 2
        return amp * float(exp(1 - 1 / (1 - r)))
    return g

def integ(f, a, b):
    return numerical_integral(f, a, b, max_points=400)[0]

def M0(g, L):
    return integ(lambda w: g(w) * exp(-w / 2), -L, L)

def ghat(g, L, tau):
    return integ(lambda w: g(w) * cos(tau * w), -L, L)

def archKernel(tau):
    z = mpc(0.25, float(tau) / 2)
    return float(mp_digamma(z).real) - float(log(pi))

def autocorr(g, L, t):
    lo, hi = max(-L, -L - t), min(L, L - t)
    if hi <= lo:
        return 0.0
    return integ(lambda w: g(w) * g(w + t), lo, hi)

def vonmangoldt(n):
    n = ZZ(n)
    if n < 2:
        return 0.0
    F = n.factor()
    return float(log(F[0][0])) if len(F) == 1 else 0.0

def primeComb(x, g, L):
    tot = 0.0
    for n in range(2, int(floor(x)) + 1):
        lam = vonmangoldt(n)
        if lam == 0.0:
            continue
        tot += lam / float(sqrt(n)) * autocorr(g, L, float(log(n)))
    return tot

def weilForm(x, g, L, TAUMAX=120.0):
    pole = 2 * M0(g, L) ** 2
    arch = (1 / float(pi)) * integ(lambda t: ghat(g, L, t) ** 2 * archKernel(t), 1e-9, TAUMAX)
    comb = 2 * primeComb(x, g, L)
    return pole + arch - comb, pole, arch, comb

# ------------------------------------------------------- the Brandt spectrum
def brandt_eigs(p):
    B = BrandtModule(p)
    T2 = B.hecke_matrix(2).change_ring(QQ)
    # symmetrise by the Eichler weights: eigenvalues are similarity-invariant,
    # so the charpoly roots of T2 already are the spectrum.
    return [CDF(r).real() for r, m in T2.charpoly().roots(CDF) for _ in range(m)], T2.nrows()

def bornWitness(p, g, L, eigs=None):
    if eigs is None:
        eigs, _ = brandt_eigs(p)
    s = 0.0
    det = []
    for t in eigs:
        u = t / (2 * float(sqrt(2)))
        u = max(-1.0, min(1.0, u))          # arccos clips, exactly as in Lean
        th = float(arccos(u))
        gh = ghat(g, L, th)
        s += gh ** 2
        det.append((t, th, gh))
    return 2 * s, det

# ------------------------------------------------------------------ the sweep
LEVELS = [167, 197, 263, 349, 401, 499, 601, 701]
XS = [2.0, 3.0, 5.0, 11.0]

print("ETA ~2-4 min.  bathtubThreshold ~ 1.1925; all x below are in the deep regime.")
print("precomputing Brandt spectra ...")
spec = {}
for p in LEVELS:
    e, d = brandt_eigs(p)
    spec[p] = (e, d)
    print("   p=%-5d dim=%-4d eigs in [%s, %s]" % (p, d,
          RR(min(e)).str(digits=8), RR(max(e)).str(digits=8)))
    row({"part": "spec", "p": p, "dim": d,
         "min_eig": RR(min(e)).str(digits=15), "max_eig": RR(max(e)).str(digits=15)})

print("\n%-7s %-9s %-14s %-13s %-13s %-13s" % ("x", "L", "weilForm", "pole", "arch", "comb"))
for x in XS:
    L = float(log(x) / 2)
    g = make_window(L)
    W, pole, arch, comb = weilForm(x, g, L)
    print("%-7s %-9s %-14s %-13s %-13s %-13s" % (x, RR(L).str(digits=6),
          RR(W).str(digits=9), RR(pole).str(digits=8), RR(arch).str(digits=8),
          RR(comb).str(digits=8)))
    row({"part": "weil", "x": x, "L": RR(L).str(digits=15),
         "weilForm": RR(W).str(digits=15), "pole": RR(pole).str(digits=15),
         "arch": RR(arch).str(digits=15), "comb": RR(comb).str(digits=15),
         "nonneg": bool(W >= 0)})

    print("   %-7s %-6s %-15s %-15s %-12s" % ("p", "dim", "bornWitness", "ratio B/W", "photon term"))
    for p in LEVELS:
        e, d = spec[p]
        B, det = bornWitness(p, g, L, e)
        ph = 2 * max(gh ** 2 for (t, th, gh) in det if abs(th) < 1e-12) if any(abs(th) < 1e-12 for (t, th, gh) in det) else 0.0
        print("   %-7d %-6d %-15s %-15s %-12s" % (p, d,
              RR(B).str(digits=9), RR(B / W).str(digits=9) if W != 0 else "-",
              RR(ph).str(digits=8)))
        row({"part": "born", "x": x, "p": p, "dim": d,
             "bornWitness": RR(B).str(digits=15),
             "ratio_B_over_W": RR(B / W).str(digits=15) if W != 0 else None,
             "photon_term": RR(ph).str(digits=15),
             "per_dim": RR(B / d).str(digits=15)})

fh.close()
print("\nwrote", OUT)
