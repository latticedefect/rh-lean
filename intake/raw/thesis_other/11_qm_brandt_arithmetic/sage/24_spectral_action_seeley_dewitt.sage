"""
24_spectral_action_seeley_dewitt.sage
POST-PROCESSING (no recompute) of the saved raw cells in _out/raw_hecke/.
Task #6: the Einstein-Hilbert action via the Connes spectral-action route.

For each framework prime, load the q=2 cell's exact walk counts sigma_k and dim, and form the
non-backtracking (Bass-Hashimoto / Chebyshev) walk counts N_B{2n} = Tr(p_{2n}(B)),
p_0=I, p_1=B, p_k = B p_{k-1} - 2 p_{k-2}  (q=2):
    p_2 = B^2 - 2I            -> N_B2 = sigma_2 - 2 dim
    p_4 = B^4 - 6B^2 + 4I     -> N_B4 = sigma_4 - 6 sigma_2 + 4 dim
    p_6 = B^6 - 10B^4 + 24B^2 - 8I -> N_B6 = sigma_6 - 10 sigma_4 + 24 sigma_2 - 8 dim
These are the discrete Seeley-DeWitt coefficients of the spectral action Tr(chi(D/Lambda))
(Chamseddine-Connes): a_0 = cosmological constant, a_2 = Einstein-Hilbert, a_4 = YM+Higgs,
a_6 = the cavity. At the vacuum p=167 they should give 15, 20, 38, 144.
2026-06-29.
"""
import json, os

RAW = os.path.join(os.path.dirname(os.path.abspath(__file__)), "_out", "raw_hecke")
FRAMEWORK = [23, 47, 67, 107, 167, 197, 263, 349]


def cell(p, q):
    with open(os.path.join(RAW, "p%d_q%d.json" % (p, q))) as f:
        return json.load(f)


OUT = []
def w(s=""): OUT.append(s)

w("=" * 84)
w("Seeley-DeWitt / spectral-action coefficients N_B{2n}  (post-processed from saved raw q=2 cells)")
w("  a_0=N_B0 cosmological const | a_2=N_B2 Einstein-Hilbert | a_4=N_B4 YM+Higgs | a_6=N_B6 cavity")
w("=" * 84)
w("  %4s %5s | %6s %6s %7s | %5s %5s %5s %6s" % ("p", "dim", "sig2", "sig4", "sig6", "a_0", "a_2", "a_4", "a_6"))
w("  " + "-" * 70)

rows = {}
for p in FRAMEWORK:
    c = cell(p, 2)
    dim = c["dim"]; s = c["walk_counts_sigma_k"]
    s2, s4, s6 = s[1], s[3], s[5]
    NB0 = dim
    NB2 = s2 - 2*dim
    NB4 = s4 - 6*s2 + 4*dim
    NB6 = s6 - 10*s4 + 24*s2 - 8*dim
    rows[p] = (dim, s2, s4, s6, NB0, NB2, NB4, NB6)
    w("  %4d %5d | %6d %6d %7d | %5d %5d %5d %6d" % (p, dim, s2, s4, s6, NB0, NB2, NB4, NB6))

w("")
dim, s2, s4, s6, NB0, NB2, NB4, NB6 = rows[167]
w("p=167 vacuum row:  N_B0=%d  N_B2=%d  N_B4=%d  N_B6=%d" % (NB0, NB2, NB4, NB6))
w("  framework-constant checks: N_B0=H(167)=%s  N_B2=sigma_1*S=%s  N_B6=Z_A^2=%s"
  % (NB0 == 15, NB2 == 20, NB6 == 144))

text = "\n".join(OUT)
outpath = os.path.join(os.path.dirname(os.path.abspath(__file__)), "_out", "24_spectral_action_seeley_dewitt.txt")
with open(outpath, "w") as f:
    f.write(text + "\n")
print(text)
print("\nSaved to %s" % outpath)
