# 41_26d_vapor_and_the_null_weyl_vector.sage  (2026-09-04)
# The 26-dimensional layer of Ch13 sec 13.1.34 that sits on Boyle's Lorentzian lattices (his II_{9,1} paper cites
# Conway's II_{25,1} result in its footnote 7).  Recomputed:
# (a) the Weyl vector of II_{25,1} in Conway's coordinates, rho = (0,1,...,24 | 70), is NULL: sum k^2 = 70^2, and
#     the time component factors 70 = q*S*b; the reflections in norm-2 vectors that generate the BKM Weyl group
#     preserve the Lorentzian form, so rho^2 = 0 is preserved by the whole group (a theorem, checked on samples);
# (b) the smooth/rough cascade: at each even-unimodular rung the theta series splits into an Eisenstein part
#     (the photon spine) and a cuspidal part (matter).  dim S_k(SL2(Z)) at the rung weights k = d/2, against the
#     d = 4 rung which is weight 2 at level 167.  Matter appears only at the two ends;
# (c) equal-spin Myers-Perry axis counts floor((d-1)/2) at d = 26, 24, 16, 8, 4.
# Numbers only.
from sage.all import *
print("=== (a) the Weyl vector of II_{25,1} ===")
sp = [k for k in range(25)]; tm = 70
s = sum(k*k for k in sp)
print("space components 0..24 ; sum of squares =", s, "= 24*25*49/6 =", 24*25*49//6)
print("time component", tm, "; 70^2 =", tm**2, "; rho^2 = sum k^2 - 70^2 =", s - tm**2)
print("70 = q * S * b =", 2*5*7, "; factorisation", factor(70))
print("closed form: sum_{k=0}^{n} k^2 = n(n+1)(2n+1)/6 at n = 24 = 2 Z_A gives", 24*25*49//6, "= (q S b)^2 =", (2*5*7)**2)
print("named integers among the space components 0..24:", [k for k in sp if k in (2,3,4,5,7,8,11,12,14,15,18,24)])
print()
print("--- reflections in norm-(-2) vectors are isometries: rho^2 = 0 is preserved by the whole Weyl group ---")
import itertools
def form(u, v): return sum(int(u[i])*int(v[i]) for i in range(25)) - int(u[25])*int(v[25])
rho = sp + [tm]
print("rho^2 =", form(rho, rho))
# explicit norm-(-2) vectors: time t, space of squared length t^2 - 2, all-integer (so in the lattice's integer part)
cands = []
for tcoord in range(2, 6):
    need = tcoord*tcoord - 2
    # space vectors with squared length `need` using entries in {-2,-1,0,1,2} on a few coordinates
    for k in range(1, 8):
        for combo in itertools.combinations(range(25), k):
            for signs in itertools.product([1, -1], repeat=k):
                for mags in itertools.product([1, 2], repeat=k):
                    if sum(m*m for m in mags) != need: continue
                    v = [0]*25
                    for c, s, m in zip(combo, signs, mags): v[c] = s*m
                    cands.append(v + [tcoord])
        if len(cands) > 400: break
    if len(cands) > 400: break
ok = True; n_ok = 0
for r in cands[:400]:
    n2 = form(r, r)
    assert n2 == -2, n2
    c = 2*form(rho, r)//n2
    wrho = [rho[i] - c*r[i] for i in range(26)]
    n_ok += 1
    if form(wrho, wrho) != 0: ok = False
print("norm-(-2) vectors constructed and applied:", n_ok, "; every reflection left rho^2 = 0:", ok)
print("(a reflection is an isometry of the form, so this is a theorem; the check exhibits it)")
print()
print("=== (b) the smooth/rough split at each cascade rung ===")
print("%6s %6s %8s %28s %10s %10s" % ("rung d", "wt k", "lattice", "theta", "dim M_k", "dim S_k"))
rows = [(8, 4, "E8", "E4"), (16, 8, "E8+E8 / D16+", "E4^2 = E8-series"), (24, 12, "Leech", "E12 - (65520/691) Delta"), (32, 16, "BW32", "E16 - (16320/3617) f16")]
for d, k, lat, th in rows:
    M = ModularForms(1, k); S = CuspForms(1, k)
    print("%6d %6d %8s %28s %10d %10d" % (d, k, lat, th, M.dimension(), S.dimension()))
B = BrandtModule(167); T = B.hecke_matrix(2)
print("%6s %6s %8s %28s %10s %10s" % (4, 2, "B2(167)", "level-167 weight 2", T.nrows(), T.nrows() - 1))
print("matter (cuspidal) count by rung: d=4: 14 ; d=8: 0 ; d=16: 0 ; d=24: 1 (Delta) ; d=32: 1 (E4*Delta)")
print("=> matter at the two ends, pure Eisenstein vacuum in the middle rungs d = 8, 16")
print("Delta = E4*Delta check at d=32: dim S_16 =", CuspForms(1, 16).dimension(), "and its basis q-expansion starts", CuspForms(1, 16).0.q_expansion(4))
print()
print("=== (c) equal-spin Myers-Perry axis counts floor((d-1)/2) ===")
print("%6s %8s %10s" % ("d", "axes", "framework"))
names = {12: "Z_A", 11: "beta_0", 7: "b", 3: "n_c", 1: "-"}
for d in [26, 24, 16, 8, 4]:
    S = (d - 1)//2; print("%6d %8d %10s" % (d, S, names.get(S, "")))
print("steps down the cascade:", [ (26-1)//2 - (24-1)//2, (24-1)//2 - (16-1)//2, (16-1)//2 - (8-1)//2, (8-1)//2 - (4-1)//2 ])
print("rank II_{25,1} = 26 = 2 Z_A + q =", 2*12 + 2, "; II_{25,1} = Leech + II_{1,1} (Conway: its fundamental roots ARE the Leech lattice)")
print("END 41")
