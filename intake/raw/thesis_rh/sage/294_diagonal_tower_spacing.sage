"""
294_diagonal_tower_spacing.sage (2026-09-04) — the diagonal tower B_{n}(q), both primes growing.
Predictions registered in proof.md 2026-09-04o BEFORE this run:
  P-294a (15%): eigenvalue spacing ratio <r> ~ 0.5996 (GUE), matching the zeta-ordinate control.
  P-294b (85%): <r> ~ 0.38629 (Poisson), because a_f(n) across the H(q) forms are asymptotically
                independent (Sato-Tate/Plancherel).
The nearest-neighbour ratio r_i = min(s_i,s_{i+1})/max(s_i,s_{i+1}) needs no unfolding and is
invariant under affine rescaling, which is exactly the door's free constant c_N.
Reports: dim, max|Im| of the spectrum, Perron eigenvalue, cuspidal spread, <r>, and the same
statistic computed for the zeta ordinates through the identical code path.
"""
import os, json, time
HERE = os.path.dirname(os.path.abspath(__file__)); OUT = os.path.join(HERE, "_out", "294_diagonal_tower_spacing")

POISSON = float(2*log(2.0) - 1)
GUE = float(0.5996)

def ratio_stat(vals):
    """vals: sorted list of reals. Returns (<r>, n_ratios, n_degenerate_gaps)."""
    v = sorted(float(x) for x in vals)
    s = [v[i+1]-v[i] for i in range(len(v)-1)]
    deg = sum(1 for x in s if x < 1e-9)
    rs = []
    for i in range(len(s)-1):
        a, b = s[i], s[i+1]
        m, M = min(a,b), max(a,b)
        if M > 1e-12:
            rs.append(m/M)
    return (sum(rs)/len(rs) if rs else float('nan')), len(rs), deg

# ---- synthetic controls: does the statistic itself reproduce the two universality classes? ----
print("=== SYNTHETIC CONTROLS (validating the statistic, not the tower) ===")
set_random_seed(int(1))
import random as _rnd
_rnd.seed(int(1))
pois = sorted(_rnd.uniform(0.0, 1.0) for _ in range(int(2000)))
rp, np_, _d = ratio_stat(pois)
print("  independent uniform levels (n=%d): <r> = %.4f   [Poisson reference %.4f]" % (np_, rp, POISSON))
Hh = random_matrix(RDF, int(400))
Hh = (Hh + Hh.transpose()) / 2
gue_ev = sorted(float(x) for x in Hh.eigenvalues())
rg, ng, _d = ratio_stat(gue_ev)
print("  random symmetric 400x400 = GOE (n=%d): <r> = %.4f   [GOE reference 0.5307; GUE 0.5996]" % (ng, rg))
print()

# ---- control: the zeta ordinates through the SAME code path ----
print("=== CONTROL: zeta ordinates, identical statistic ===")
from mpmath import mp, zetazero
mp.dps = 20
for M in [50, 100, 200]:
    g = [float(mp.im(zetazero(k))) for k in range(1, M+1)]
    r, nr, deg = ratio_stat(g)
    print("  first %3d ordinates: <r> = %.4f  (n=%d)   [Poisson %.4f, GUE %.4f]" % (M, r, nr, POISSON, GUE))
control = {}
g200 = [float(mp.im(zetazero(k))) for k in range(1, 201)]
control["zeta_200"] = ratio_stat(g200)[0]

# ---- the diagonal tower ----
print()
print("=== DIAGONAL TOWER  B_n(q) ===")
print("%6s %5s %5s %9s %11s %11s %8s %6s %5s" %
      ("q", "dim", "n", "max|Im|", "Perron", "cusp.spread", "<r>", "#rat", "#deg"))
rows = []
LEVELS = [587, 839, 1187, 1523, 2003]
INDICES = [2, 5, 13, 31, 101]
for q in LEVELS:
    t0 = time.time()
    B = BrandtModule(q)
    dim = B.dimension()
    for n in INDICES:
        if q % n == 0: continue
        try:
            Mx = B.hecke_matrix(n)
            ev = Matrix(CDF, Mx).eigenvalues()
            maxim = max(abs(e.imag()) for e in ev)
            re = sorted(float(e.real()) for e in ev)
            perron = re[-1]
            cusp = re[:-1]                      # drop the Eisenstein/Perron eigenvalue
            spread = max(abs(x) for x in cusp) if cusp else 0.0
            r, nr, deg = ratio_stat(cusp)
            print("%6d %5d %5d %9.2e %11.4f %11.4f %8.4f %6d %5d" %
                  (q, dim, n, maxim, perron, spread, r, nr, deg))
            rows.append({"q": int(q), "dim": int(dim), "n": int(n), "max_im": float(maxim),
                         "perron": float(perron), "cusp_spread": float(spread),
                         "r_mean": float(r), "n_ratios": int(nr), "n_degenerate": int(deg),
                         "eigs": [float(x) for x in re]})
            json.dump({"control": control, "synthetic_poisson": float(rp), "synthetic_rmt": float(rg), "poisson": float(POISSON), "gue": GUE, "rows": rows},
                      open(OUT + ".json", "w"), indent=1)
        except Exception as e:
            print("%6d %5d %5d   FAILED: %s" % (q, dim, n, e))
    print("   (level %d done in %.1fs)" % (q, time.time()-t0))

print()
print("=== SUMMARY ===")
print("  Poisson reference  <r> = %.4f" % POISSON)
print("  GUE reference      <r> = %.4f" % GUE)
print("  zeta control (200) <r> = %.4f" % control["zeta_200"])
if rows:
    rr = [x["r_mean"] for x in rows]
    print("  diagonal tower     <r> in [%.4f, %.4f], mean %.4f over %d matrices" %
          (min(rr), max(rr), sum(rr)/len(rr), len(rr)))
    big = [x for x in rows if x["dim"] >= 90]
    if big:
        rb = [x["r_mean"] for x in big]
        print("  largest levels only (dim>=90): mean <r> = %.4f over %d matrices" % (sum(rb)/len(rb), len(rb)))
print("saved", OUT + ".json")
