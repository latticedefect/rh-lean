# 170_euler_product_over_prime_flip_orbits.sage (2026-09-07)
# (1) Directed flip multigraph B = B_2(167) (rows = source, entries = number of 2-isogenies): Bowen-Lanford zeta
#     1/det(I - uB) = prod_{prime directed cycles} (1 - u^{len})^{-1}; prime-cycle counts pi_d by Mobius inversion of tr(B^k)
#     and by brute-force enumeration of primitive closed labelled-edge walks up to rotation (d <= 8).
# (2) Hecke pencil det(I - uB + 2u^2 I) with prefactor (1 - u^2)^e for e in {0, 7, 15/2, 8, 83/24}: Mobius-inverted "counts",
#     their denominators against the automorphism orders {2, 4, 6} of the cells (Eichler mass 83/12).
# (3) Same at levels 197, 263, 349 for (1).
# output: _out/170_euler_product_over_prime_flip_orbits.txt / .json
import json, os, itertools
lines = []
def P(s=""):
    print(s); lines.append(str(s))
N = 24
R.<u> = PowerSeriesRing(QQ, default_prec=N+2)
def mobius_counts(logZ_coeffs, N):
    # logZ = sum_k c_k u^k with c_k = sum_{d|k} d*pi_d / k  =>  k c_k = sum_{d|k} d pi_d
    pi = {}
    for d in range(1, N+1):
        s = sum(moebius(d//e) * e * logZ_coeffs[e] for e in divisors(d))  # e*c_e = sum_{d'|e} d' pi_{d'}
        pi[d] = s / d
    return pi
out = {}
for p in [167, 197, 263, 349]:
    B = matrix(ZZ, BrandtModule(p).hecke_matrix(2)); H = B.nrows()
    tr = [0] + [ (B**k).trace() for k in range(1, N+1) ]
    logZ = [0] + [ QQ(tr[k])/k for k in range(1, N+1) ]
    pi = mobius_counts(logZ, N)
    ok_int = all(pi[d] in ZZ and pi[d] >= 0 for d in pi)
    # Euler product check as power series
    Z = R(1)
    for d in range(1, N+1):
        Z *= (1 - u**d)**(-pi[d])
    detu = (identity_matrix(R, H) - u*B.change_ring(R)).det()
    ok_prod = (Z * detu).truncate(N+1) == 1
    P("level %d  H = %d  tr(B^k) k=1..10: %s" % (p, H, tr[1:11]))
    P("  prime directed cycle counts pi_d, d=1..12: %s   all nonneg integers: %s   prod(1-u^d)^-pi_d == 1/det(I-uB) to O(u^%d): %s" % ([pi[d] for d in range(1,13)], ok_int, N+1, ok_prod))
    out[str(p)] = {"tr": [int(t) for t in tr[1:]], "pi": [int(pi[d]) if pi[d] in ZZ else str(pi[d]) for d in range(1, N+1)], "all_nonneg_int": bool(ok_int), "euler_product_ok": bool(ok_prod)}
    if p == 167:
        # brute force: labelled edges (i -> j) with multiplicity B[i,j]; primitive closed walks up to rotation
        edges = [(i, j, m) for i in range(H) for j in range(H) for m in range(B[i, j])]
        out_edges = {i: [e for e in edges if e[0] == i] for i in range(H)}
        def count_prime_cycles(d):
            seen = set(); cnt = 0
            def rec(start, cur, path):
                nonlocal cnt
                if len(path) == d:
                    if cur == start:
                        key = min(tuple(path[r:] + path[:r]) for r in range(d))
                        if key not in seen:
                            # primitive: no smaller period
                            prim = all(any(path[k] != path[(k + per) % d] for k in range(d)) for per in divisors(d) if per < d)
                            if prim:
                                seen.add(key); cnt += 1
                    return
                for e in out_edges[cur]:
                    rec(start, e[1], path + [e])
            for s0 in range(H):
                rec(s0, s0, [])
            return cnt
        brute = {d: count_prime_cycles(d) for d in range(1, 8)}
        P("  brute-force primitive closed labelled-edge walks up to rotation, d=1..7: %s   match Mobius: %s" % ([brute[d] for d in range(1,8)], all(brute[d] == pi[d] for d in brute)))
        out[str(p)]["brute"] = {str(int(d)): int(brute[d]) for d in brute}
        # (2) the Hecke pencil with prefactors
        pen = (identity_matrix(R, H) - u*B.change_ring(R) + 2*u**2*identity_matrix(R, H)).det()
        w = BrandtModule(p).monodromy_weights(); auts = [2*int(x) for x in w]
        P("  cell automorphism orders |Aut|: %s   Eichler mass sum 1/|Aut| = %s = (p-1)/24: %s" % (auts, sum(QQ(1)/a for a in auts), sum(QQ(1)/a for a in auts) == QQ(p-1)/24))
        for e in [QQ(0), QQ(7), QQ(15)/2, QQ(8), QQ(83)/24, -QQ(83)/24]:
            logZ = -e*(1 - u**2).log() - pen.log()
            c = [0] + [logZ[k] for k in range(1, N+1)]
            pi2 = mobius_counts(c, N)
            dens = sorted(set(int(pi2[d].denominator()) for d in pi2))
            neg = [d for d in pi2 if pi2[d] < 0]
            P("  pencil with prefactor (1-u^2)^%s: pi_d d=1..12 = %s ; denominators %s ; negative at d = %s" % (e, [pi2[d] for d in range(1,13)], dens, neg[:6]))
            out[str(p)]["pencil_e_%s" % e] = {"pi": [str(pi2[d]) for d in range(1, N+1)], "denominators": dens, "negative_d": [int(d) for d in neg]}
os.makedirs("_out", exist_ok=True)
open("_out/170_euler_product_over_prime_flip_orbits.txt", "w").write("\n".join(lines) + "\n")
json.dump(out, open("_out/170_euler_product_over_prime_flip_orbits.json", "w"), indent=1)
