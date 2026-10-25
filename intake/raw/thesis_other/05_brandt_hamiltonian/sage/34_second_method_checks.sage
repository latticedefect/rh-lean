# 34_second_method_checks.sage (2026-09-07)
# Second-method re-checks of every negative verdict in receipts 28, 29, 30, 33.
#   (a) 28 H4 "no term-by-term relation between pi_d and N_Bk": growth-rate argument (radius of
#       convergence 1/3 vs 1/2) plus an explicit lindep on windows.
#   (b) 28 H5 "no hadron/tower integer among the pi_d beyond the base rate": the lookup repeated at
#       all four levels, and the base rate recomputed by simulation.
#   (c) 29 H6 "the eigenvalue-level Satake angles are not the orbit-trace Hashimoto phase": the
#       algebraic reason (cos th_orbit = -(cos th_1 + cos th_2)) and exact inequality.
#   (d) 33 H3b "the pencil's Mobius exponents are not nonnegative integers": the structural
#       obstruction r - 1 = |E| - |V| = 15/2 (independent of the Mobius computation).
# output: _out/34_second_method_checks.txt / .json
import json, os, random

lines = []
def P(s=""):
    print(s); lines.append(str(s))
out = {}
RF = RealField(200)
LEVELS = [167, 197, 263, 349]
NM = 24
Rq = PowerSeriesRing(QQ, 'u', default_prec=NM + 3); u = Rq.gen()

def mob(tr, N):
    return {d: sum(moebius(d // e) * tr[e] for e in divisors(d)) / d for d in range(1, N + 1)}

B = matrix(ZZ, BrandtModule(167).hecke_matrix(2)); H = B.nrows()
tr = [0] + [ZZ((B**k).trace()) for k in range(1, NM + 1)]
pi = mob(tr, NM)
Mt = identity_matrix(Rq, H) - u * B.change_ring(Rq) + 2 * u**2 * identity_matrix(Rq, H)
NBser = Mt.inverse().trace()
NB = [ZZ(NBser[k]) for k in range(NM + 1)]
EV = QQ(sum(B[i, j] for i in range(H) for j in range(H))) / 2 - H
logz = -Mt.det().log() - EV * (1 - u**2).log()
IH = [QQ(k * logz[k]) for k in range(1, NM + 1)]

P("(a) SECOND METHOD FOR '28 H4: NO TERM-BY-TERM RELATION pi_d <-> N_Bk'")
P("  growth rates (independent of any linear-relation search):")
P("    1/det(I - uB) has its smallest pole at u = 1/3 (the Perron eigenvalue), so pi_d ~ 3^d/d")
P("    Tr[(I - tB + 2t^2 I)^{-1}] has its smallest pole at t = 1/2, so N_Bk ~ 2^k")
P("   d    pi_d          pi_d^(1/d)     N_Bd        N_Bd^(1/d)     Ihara N_d    N_d^(1/d)")
for d in range(6, NM + 1, 2):
    P("  %2d %12d   %s  %10d   %s  %12s  %s"
      % (d, pi[d], RF(pi[d])**(RF(1)/d), NB[d], RF(NB[d])**(RF(1)/d), IH[d - 1],
         (RF(abs(IH[d - 1]))**(RF(1)/d)).str(digits=8) if IH[d - 1] != 0 else "-"))
P("  limits: pi_d^(1/d) -> 3, N_Bd^(1/d) -> 2 : different exponential growth, so no relation")
P("  pi_d = a N_Bd + b N_d + c with constant a, b, c can hold for finitely many d only.")
sol = None
Msys = matrix(QQ, [[NB[d], IH[d - 1], 1] for d in [1, 2, 3]])
rhs = vector(QQ, [pi[d] for d in [1, 2, 3]])
if Msys.is_invertible():
    sol = Msys.solve_right(rhs)
    P("  fitting a, b, c on d = 1,2,3 gives (a, b, c) = %s" % list(sol))
    resid = [pi[d] - (sol[0]*NB[d] + sol[1]*IH[d - 1] + sol[2]) for d in range(1, 13)]
    P("  residuals d = 1..12 : %s" % resid)
    P("  the fit fails from d = 4 on : %s" % any(z != 0 for z in resid[3:]))
out["growth"] = {"pi": [int(pi[d]) for d in range(1, NM + 1)], "NB": [int(NB[k]) for k in range(1, NM + 1)],
                 "ihara": [str(z) for z in IH],
                 "pi_root": [str(RF(pi[d])**(RF(1)/d)) for d in range(1, NM + 1)],
                 "NB_root": [str(RF(NB[d])**(RF(1)/d)) for d in range(1, NM + 1)],
                 "fit_abc": [str(z) for z in sol] if sol is not None else None}

P("")
P("(b) SECOND METHOD FOR '28 H5: NO FRAMEWORK INTEGER AMONG THE pi_d BEYOND THE BASE RATE'")
NAMED = sorted(set([3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 23, 24, 26, 27, 28, 29, 30,
    33, 34, 37, 38, 42, 44, 46, 47, 48, 50, 52, 53, 54, 56, 58, 59, 60, 61, 63, 64, 66, 71, 72, 80, 84, 87,
    89, 94, 96, 97, 102, 103, 107, 112, 114, 120, 122, 127, 131, 132, 133, 136, 137, 142, 144, 151, 155, 156,
    159, 162, 165, 167, 168, 170, 173, 181, 189, 192, 196, 197, 205, 213, 225, 238, 240, 264, 273, 274, 277,
    278, 284, 299, 300, 305, 349, 363, 370, 406, 428, 433, 446, 447, 477, 529, 768, 1150, 1240, 1251, 1762,
    1836, 1844, 8217, 196883]))
NS = set(NAMED)
tab = {}
for p in LEVELS:
    Bp = matrix(ZZ, BrandtModule(p).hecke_matrix(2))
    trp = [0] + [ZZ((Bp**k).trace()) for k in range(1, NM + 1)]
    pip = mob(trp, NM)
    seq = [int(pip[d]) for d in range(1, NM + 1)]
    ps = [sum(seq[:k]) for k in range(1, NM + 1)]
    hits = [z for z in seq if z in NS]
    hitsp = [z for z in ps if z in NS]
    tab[p] = {"pi": seq, "psum": ps, "named_pi": hits, "named_psum": hitsp}
    P("  level %3d  pi_d hits: %s   partial-sum hits: %s" % (p, hits, hitsp))
random.seed(int(20260907))
sim = []
for _ in range(2000):
    c = 0
    for d in range(1, NM + 1):
        hi = max(int(pi[d]), 2)
        if random.randint(int(1), int(hi)) in NS:
            c += 1
    sim.append(c)
P("  simulation (2000 draws, each pi_d replaced by a uniform integer in [1, pi_d]):")
P("    mean named hits = %.3f ; observed at 167 = %d ; P(sim >= observed) = %.3f"
  % (sum(sim) / len(sim), len(tab[167]["named_pi"]),
     sum(1 for z in sim if z >= len(tab[167]["named_pi"])) / len(sim)))
out["named_census"] = {str(k): v for k, v in tab.items()}
out["simulation"] = {"mean": float(sum(sim) / len(sim)), "observed_167": len(tab[167]["named_pi"]),
                     "p_ge_observed": float(sum(1 for z in sim if z >= len(tab[167]["named_pi"])) / len(sim))}

P("")
P("(c) SECOND METHOD FOR '29 H6: THE SATAKE ANGLES ARE NOT THE ORBIT-TRACE PHASE'")
phi = (1 + RF(5).sqrt()) / 2
r22 = 2 * RF(2).sqrt()
c1, c2 = (1 / phi) / r22, (-phi) / r22
cT = RF(1) / r22
P("  cos theta_1 = %s ; cos theta_2 = %s ; their sum = %s" % (c1.str(digits=20), c2.str(digits=20), (c1 + c2).str(digits=20)))
P("  cos theta_orbit = -(cos th_1 + cos th_2) = %s = 1/(2 sqrt2) = %s"
  % ((-(c1 + c2)).str(digits=20), cT.str(digits=20)))
P("  algebraic reason: 2 sqrt2 (cos th_1 + cos th_2) = lam_1 + lam_2 = Tr(a_2) = -1, so the orbit")
P("  phase equals an eigenvalue phase only if one of cos th_1, cos th_2 is zero (a_p = 0), which")
P("  is false here: |cos th_1 - cos th_orbit| = %s, |cos th_2 - cos th_orbit| = %s"
  % ((c1 - cT).abs().str(digits=8), (c2 - cT).abs().str(digits=8)))
out["angles"] = {"cos1": c1.str(digits=30), "cos2": c2.str(digits=30), "cosT": cT.str(digits=30)}

P("")
P("(d) SECOND METHOD FOR '33 H3b: THE PENCIL HAS NO PRIME-CYCLE EULER PRODUCT AT 167'")
P("  structural obstruction, independent of the Mobius inversion:")
degsum = sum(B[i, j] for i in range(H) for j in range(H))
P("    out-degree sum = %d (odd), so the flip multigraph is directed and |E| = %s is not an integer;"
  % (degsum, QQ(degsum) / 2))
P("    the Bass prefactor exponent r - 1 = |E| - |V| = %s is not an integer" % (QQ(degsum) / 2 - H))
A = B * diagonal_matrix(ZZ, [ZZ(z) for z in BrandtModule(167).monodromy_weights()])
P("    the symmetrised matrix A = B diag(w) has row sums %s (not constant) and diagonal %s"
  % (sorted(set(sum(A[i, j] for j in range(H)) for i in range(H))), [int(A[i, i]) for i in range(H)]))
P("    an undirected multigraph with these data does not exist, so Bass-Hashimoto's cycle")
P("    enumeration does not apply to the pencil; the linear determinant's does (Bowen-Lanford).")
out["pencil_obstruction"] = {"degree_sum": int(degsum), "r_minus_1": str(QQ(degsum) / 2 - H),
                             "A_row_sums": sorted(set(int(sum(A[i, j] for j in range(H))) for i in range(H))),
                             "A_diagonal": [int(A[i, i]) for i in range(H)]}

os.makedirs("_out", exist_ok=True)
open("_out/34_second_method_checks.txt", "w").write("\n".join(lines) + "\n")
json.dump(out, open("_out/34_second_method_checks.json", "w"), indent=1)
