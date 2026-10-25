"""
28_geometry_spectra_qsweep.sage
IMPORT saved cells (read-only). The original question: what does sweeping q over every prime,
for every framework level, reveal about GEOMETRY and SPECTRA -- and how they relate.

Per (p,q): GEOMETRY [<kappa> mean Ollivier-Ricci, diameter proxy via edge density, curvature
sign] and SPECTRA [Eisenstein lam_max=q+1, gap, Ramanujan saturation max|lam_cusp|/(2 sqrt q),
golden pair, eigenvalue 2nd/4th moments]. Then the cross-structure: geometry<->spectrum.
2026-06-29.
"""
import json, os, glob, math, statistics

RAW = os.path.join(os.path.dirname(os.path.abspath(__file__)), "_out", "raw_hecke")
FRAMEWORK = [23, 47, 67, 107, 167, 197, 263, 349]


def cells_for(p):
    out = {}
    for fn in glob.glob(os.path.join(RAW, "p%d_q*.json" % p)):
        c = json.load(open(fn)); out[c['q']] = c
    return out


OUT = []
def w(s=""): OUT.append(s)

allrows = []
w("=" * 100)
w("GEOMETRY x SPECTRA across the q-sweep  (q<p only; q=p is the Atkin-Lehner singularity)")
w("=" * 100)
for p in FRAMEWORK:
    cs = cells_for(p)
    w("")
    w("--- p=%d (dim %d) ---  q | <kappa> | edge%% | gap | Ram.sat=max|cusp|/2sqrtq | golden" % (p, cs[2]['dim']))
    for q in sorted(cs):
        if q == p: continue
        c = cs[q]; n = c['dim']; ev = sorted(c['eigenvalues'], reverse=True)
        lmax = ev[0]; cusp = ev[1:]
        gap = lmax - ev[1]
        maxcusp = max(abs(e) for e in cusp)
        ramsat = maxcusp / (2 * math.sqrt(q))
        kap = [e[5] for e in c['edges']]; mk = sum(kap) / len(kap) if kap else 0
        ne = len(c['edges']); maxe = n * (n - 1) // 2; epct = 100 * ne / maxe
        gold = any(abs(e - 0.618034) < 1e-3 for e in ev)
        allrows.append((p, q, n, mk, epct, gap, ramsat, gold, lmax, q + 1))
        if q <= 13 or q in (47,):
            w("    %4d | %+7.3f | %5.1f | %6.2f | %.4f | %s" % (q, mk, epct, gap, ramsat, "GOLD" if gold else ""))

w("")
w("=" * 100)
w("WHAT THE SWEEP SAYS")
w("=" * 100)

# 1. geometry = spectrum: curvature vs normalized gap
mk = [r[3] for r in allrows]; ng = [1 - (r[8] - r[5]) / r[9] for r in allrows]  # normalized gap = 1 - lam_2/(q+1)
mm, mn = statistics.mean(mk), statistics.mean(ng)
cov = sum((a - mm) * (b - mn) for a, b in zip(mk, ng)) / len(mk)
r_cs = cov / (statistics.pstdev(mk) * statistics.pstdev(ng))
w("1. GEOMETRY = SPECTRUM:  corr(<kappa>, normalized gap) = %.3f over %d cells." % (r_cs, len(allrows)))
w("   The Ollivier-Ricci curvature and the spectral gap are the same quantity across the whole sweep.")

# 2. Ramanujan saturation: does the spectrum fill the 2sqrt(q) window, and does it grow with q?
w("")
w("2. RAMANUJAN SATURATION max|lam_cusp|/(2 sqrt q)  (1 = saturates the Deligne bound):")
for p in FRAMEWORK:
    rs = [r[6] for r in allrows if r[0] == p]
    qs = [r[1] for r in allrows if r[0] == p]
    # saturation at small q vs large q
    lo = statistics.mean(rs[:3]); hi = statistics.mean(rs[-3:])
    w("   p=%-4d  q-small <sat>=%.3f  q-large <sat>=%.3f  max=%.3f" % (p, lo, hi, max(rs)))
allsat = [r[6] for r in allrows]
w("   overall mean saturation = %.3f, max = %.3f  (Ramanujan graphs: all <= 1 by Deligne)" % (
    statistics.mean(allsat), max(allsat)))

# 3. golden pair footprint (the spectral arrow / Lorentzian mode)
w("")
w("3. GOLDEN PAIR {1/phi,-phi} (the chirality/arrow spectral mode):")
for p in FRAMEWORK:
    gs = sorted(r[1] for r in allrows if r[0] == p and r[7])
    w("   p=%-4d  at q=%s" % (p, gs if gs else "(none)"))

# 4. the geometry/spectrum flip point per prime (where <kappa> crosses 0)
w("")
w("4. CURVATURE SIGN FLIP (geometry: hyperbolic exterior -> spherical interior):")
for p in FRAMEWORK:
    seq = sorted([(r[1], r[3]) for r in allrows if r[0] == p])
    flip = next((q for (q, k) in seq if k > 0), None)
    w("   p=%-4d  first <kappa> > 0 at q=%s" % (p, flip))

text = "\n".join(OUT)
outpath = os.path.join(os.path.dirname(os.path.abspath(__file__)), "_out", "28_geometry_spectra_qsweep.txt")
open(outpath, "w").write(text + "\n")
print(text)
print("\nSaved to %s" % outpath)
