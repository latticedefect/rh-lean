# fl_compare.py -- match zeros of the full row against the I5-only series on the same box (nearest neighbour, both ways)
import sys, json, numpy as np
a = json.load(open(sys.argv[1]))['zeros']; b = json.load(open(sys.argv[2]))['zeros']
A = np.array([complex(z['w_re'], z['w_im']) for z in a]); B = np.array([complex(z['w_re'], z['w_im']) for z in b])
d = np.array([np.min(np.abs(B - w)) for w in A]) if len(B) else np.array([])
print("%s: full %d, I5 %d" % (sys.argv[1], len(A), len(B)))
for lo, hi in ((5, 8), (8, 12), (12, 20), (20, 40), (40, 80), (80, 400)):
    m = (A.real >= lo) & (A.real < hi)
    if m.sum(): print("  Re w in [%d,%d): n = %d, |dw| median %.2e max %.2e, matched within 0.5: %d" % (lo, hi, m.sum(), np.median(d[m]), d[m].max(), (d[m] < 0.5).sum()))
