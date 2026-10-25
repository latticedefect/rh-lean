r"""
57_tower_trace_split_verification.sage

The Atkin-Lehner trace split across the tower, computed two independent ways.
  (1) projector identity  Tr(T_2|W=+-1) = (tr T_2 +- tr(W T_2))/2   [exact, no bases]
  (2) Gram-corrected restriction  R = (Bm Bm^T)^-1 (Bm T_2 Bm^T)    [basis route]
  at p = 167, 197, 263, 349, with dim(W=+-1), tr T_2 and tr(W T_2).
  Also the reachable set of tr(W T_2) at 167 from the charpoly factorisation,
  and Tr(T_q|W=-1) at 167 for q = 2,3,5,7,11,13.

2026-09-04.
"""

import json
out = {}
primes = [167, 197, 263, 349]

print("=== 1-2. trace split across the tower, two routes ===")
print("%5s %5s %7s %7s %7s %9s %9s %9s %9s" %
      ("p", "dim", "d(W=+)", "d(W=-)", "tr T2", "tr(W T2)", "Tr+ (proj)", "Tr- (proj)", "Tr- (Gram)"))
rows = []
for p in primes:
    M = BrandtModule(p)
    T2 = M.hecke_matrix(2)
    W = M.hecke_matrix(p)
    n = T2.nrows()
    assert W * W == identity_matrix(ZZ, n), "W^2 != I"
    assert W * T2 == T2 * W, "[W,T2] != 0"
    I = identity_matrix(QQ, n)
    Wq = W.change_ring(QQ)
    Pp = (I + Wq) / 2
    Pm = (I - Wq) / 2
    dp, dm = Pp.rank(), Pm.rank()
    trT2 = T2.trace()
    trWT2 = (Wq * T2.change_ring(QQ)).trace()
    Trp = (trT2 + trWT2) / 2
    Trm = (trT2 - trWT2) / 2
    # independent basis route, Gram-corrected
    Bm = (Wq + I).right_kernel().basis_matrix()          # W = -1 eigenspace
    G = Bm * Bm.transpose()
    Rm = G.inverse() * (Bm * T2.change_ring(QQ) * Bm.transpose())
    trm_gram = Rm.trace()
    print("%5d %5d %7d %7d %7s %9s %9s %9s %9s" %
          (p, n, dp, dm, trT2, trWT2, Trp, Trm, trm_gram))
    rows.append({'p': int(p), 'dim': int(n), 'dim_Wplus': int(dp), 'dim_Wminus': int(dm),
                 'tr_T2': int(trT2), 'tr_W_T2': int(trWT2),
                 'Tr_plus': str(Trp), 'Tr_minus': str(Trm),
                 'Tr_minus_gram_route': str(trm_gram),
                 'routes_agree': bool(Trm == trm_gram)})
out['tower'] = rows
print()
print("routes agree at every p :", all(r['routes_agree'] for r in rows))
print("sum tr(W T2)            :", sum(r['tr_W_T2'] for r in rows), "  (h(E_8) = 30)")
print("sum Tr(T2|W=+1)         :", sum(QQ(r['Tr_plus']) for r in rows))
print("sum Tr(T2|W=-1)         :", sum(QQ(r['Tr_minus']) for r in rows))
print("sum dim(W=+1), dim(W=-1):", sum(r['dim_Wplus'] for r in rows), sum(r['dim_Wminus'] for r in rows))
out['sum_tr_W_T2'] = int(sum(r['tr_W_T2'] for r in rows))
out['sum_Tr_plus'] = str(sum(QQ(r['Tr_plus']) for r in rows))
out['sum_Tr_minus'] = str(sum(QQ(r['Tr_minus']) for r in rows))

# ---------------------------------------- 3. reachable set of tr(W T2) at 167
print()
print("=== 3. reachable tr(W T_2) at 167 from the charpoly ===")
M = BrandtModule(167)
T2 = M.hecke_matrix(2)
cp = T2.charpoly()
T = cp.parent().gen()
gold = T**2 + T - 1
orbb = cp // ((T - 3) * gold)
print("charpoly factors traces: Eisenstein 3, orbit-a", -gold[1], ", orbit-b", -orbb[orbb.degree() - 1])
tr_a = -gold[1]
tr_b = -orbb[orbb.degree() - 1]
reach = []
for sa in [1, -1]:
    for sb in [1, -1]:
        twt = 3 + sa * tr_a + sb * tr_b
        reach.append((twt, (T2.trace() + twt) / 2, (T2.trace() - twt) / 2))
print("(tr(W T2), Tr+, Tr-) over the four sign choices:")
for r in sorted(set(reach)):
    print("   ", r)
print("is (Tr+,Tr-) = (6,-2) reachable? :", any(r[1] == 6 and r[2] == -2 for r in reach))
print("is (Tr+,Tr-) = (5,-1) reachable? :", any(r[1] == 5 and r[2] == -1 for r in reach))
out['reachable_167'] = [[str(a), str(b), str(c)] for a, b, c in sorted(set(reach))]

# --------------------------------------------- 4. Tr(T_q | W = -1) at 167
print()
print("=== 4. Tr(T_q | W=-1) at 167 ===")
W = M.hecke_matrix(167)
n = W.nrows()
I = identity_matrix(QQ, n)
Wq = W.change_ring(QQ)
print("%4s %10s %14s" % ("q", "tr T_q", "Tr(T_q|W=-1)"))
tq = []
for q in [2, 3, 5, 7, 11, 13]:
    Tq = M.hecke_matrix(q).change_ring(QQ)
    trq = Tq.trace()
    trm = (trq - (Wq * Tq).trace()) / 2
    print("%4d %10s %14s" % (q, trq, trm))
    tq.append({'q': int(q), 'tr_Tq': str(trq), 'Tr_minus': str(trm)})
out['Tq_minus_167'] = tq

with open("/Users/tbids/Projects/New Physics/thesis_final/11_qm_brandt_arithmetic/sage/_out/57_tower_trace_split_verification.json", 'w') as fh:
    json.dump(out, fh, indent=1)
print()
print("json written")
