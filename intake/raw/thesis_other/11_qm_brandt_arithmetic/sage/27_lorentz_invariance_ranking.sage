"""
27_lorentz_invariance_ranking.sage
IMPORT saved cells (read-only). Test the claim "167 is the most Lorentz-invariant level".
The Krein index idx = n_+ - n_- (from the saved eigenvalues) IS the metric signature;
idx = +1 == exactly one time direction == Lorentzian (1, dim-1).
Measures per prime, ranked:
  A. Lorentzian exterior length = # consecutive q (from q=2) with idx > 0 before the first flip
  B. one-time fraction = fraction of q-shells with idx == +1 exactly
  C. golden-pair footprint = # of q where the Wick/Lorentzian arrow {1/phi,-phi} is present
  D. q=2 signature (n_+, n_-), idx  (the framework operator's metric)
Pure post-processing. 2026-06-29.
"""
import json, os, glob

RAW = os.path.join(os.path.dirname(os.path.abspath(__file__)), "_out", "raw_hecke")
FRAMEWORK = [23, 47, 67, 107, 167, 197, 263, 349]


def cells_for(p):
    out = {}
    for fn in glob.glob(os.path.join(RAW, "p%d_q*.json" % p)):
        c = json.load(open(fn)); out[c['q']] = c
    return out


def idx_of(ev):
    npos = sum(1 for e in ev if e > 1e-6)
    nneg = sum(1 for e in ev if e < -1e-6)
    return npos, nneg, npos - nneg


def golden(ev):
    return any(abs(e - 0.6180339887) < 1e-4 for e in ev) and any(abs(e + 1.6180339887) < 1e-4 for e in ev)


OUT = []
def w(s=""): OUT.append(s)

w("=" * 96)
w("IS 167 THE MOST LORENTZ-INVARIANT?  Krein index idx=n+ - n- = metric signature; +1 = one time dim")
w("=" * 96)
w("  %4s %4s | %-46s | %4s %4s %5s %6s" % ("p", "dim", "idx(q) trajectory q=2,3,5,7,...", "extL", "1time", "gold", "q2 idx"))
w("  " + "-" * 90)

stats = []
for p in FRAMEWORK:
    cs = cells_for(p)
    qs = sorted(cs)
    traj = []
    for q in qs:
        np_, nn_, ix = idx_of(cs[q]['eigenvalues'])
        traj.append((q, ix))
    # A. exterior length: leading run of idx>0 over q<p
    extL = 0
    for (q, ix) in traj:
        if q >= p: break
        if ix > 0: extL += 1
        else: break
    # B. one-time fraction (idx==+1) over q<p
    interior = [(q, ix) for (q, ix) in traj if q < p]
    onetime = sum(1 for (q, ix) in interior if ix == 1)
    onefrac = onetime / len(interior) if interior else 0
    # C. golden footprint
    gfoot = sum(1 for q in qs if golden(cs[q]['eigenvalues']))
    # D. q=2 signature
    n2p, n2n, ix2 = idx_of(cs[2]['eigenvalues'])
    trajstr = " ".join("%+d" % ix for (q, ix) in traj[:12])
    stats.append((p, cs[2]['dim'], extL, onefrac, onetime, len(interior), gfoot, (n2p, n2n, ix2)))
    w("  %4d %4d | %-46s | %4d %3d/%-2d %5d  (%d,%d)%+d" % (
        p, cs[2]['dim'], trajstr, extL, onetime, len(interior), gfoot, n2p, n2n, ix2))

w("")
w("=" * 96)
w("RANKINGS")
w("=" * 96)
w("A. Lorentzian exterior length (longest net-+ signature run before flip):")
for p, dim, extL, onefrac, onetime, ni, gfoot, sig in sorted(stats, key=lambda r: -r[2]):
    star = "  <== MAX" if extL == max(s[2] for s in stats) else ""
    w("    p=%-4d extL=%d%s" % (p, extL, star))
w("")
w("B. one-time fraction (idx==+1, exactly one time direction, over q<p):")
for p, dim, extL, onefrac, onetime, ni, gfoot, sig in sorted(stats, key=lambda r: -r[3]):
    star = "  <== MAX" if abs(onefrac - max(s[3] for s in stats)) < 1e-9 else ""
    w("    p=%-4d  %d/%d = %.3f%s" % (p, onetime, ni, onefrac, star))
w("")
w("C. golden (Wick/Lorentzian arrow) footprint:")
for p, dim, extL, onefrac, onetime, ni, gfoot, sig in sorted(stats, key=lambda r: -r[6]):
    star = "  <== MAX" if gfoot == max(s[6] for s in stats) else ""
    w("    p=%-4d  golden at %d q-shells%s" % (p, gfoot, star))

w("")
maxext = max(s for _, _, s, _, _, _, _, _ in stats)
winners_ext = [p for p, _, s, _, _, _, _, _ in stats if s == maxext]
w("VERDICT: longest Lorentzian exterior -> %s ; does 167 win? %s" % (winners_ext, 167 in winners_ext and len(winners_ext) == 1))

text = "\n".join(OUT)
outpath = os.path.join(os.path.dirname(os.path.abspath(__file__)), "_out", "27_lorentz_invariance_ranking.txt")
open(outpath, "w").write(text + "\n")
print(text)
print("\nSaved to %s" % outpath)
