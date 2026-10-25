"""
20_vacuum_vs_electron_gr_comparison.sage
========================================
Raw spectral data of B_2(167) and B_2(197) at all Hecke operators
T_q for primes q = 2, 3, 5, 7, ..., up to p.

Date: 2026-06-29
"""

def spectral_profile(p):
    """Compute and print full Hecke profile for B_2(p)."""
    print("=" * 72)
    print(f"  B_2({p})  —  Hecke profile at ALL primes q up to {p}")
    print("=" * 72)

    M = BrandtModule(p)
    B2 = M.hecke_matrix(2)
    dim = B2.nrows()
    B2_QQ = matrix(QQ, B2)

    print(f"\n  dim = H({p}) = {dim}")
    print(f"  det(B_2) = {B2.det()}")

    # eigenvalues of T_2
    eigs = sorted([RR(e) for e in B2.change_ring(RDF).eigenvalues()], reverse=True)
    print(f"\n  T_2 eigenvalues:")
    for i, e in enumerate(eigs):
        print(f"    lambda_{i:2d} = {e:+10.6f}")

    # Krein
    n_plus = sum(1 for e in eigs if e > 1e-10)
    n_minus = sum(1 for e in eigs if e < -1e-10)
    print(f"\n  Krein: ({n_plus}, {n_minus}), product = {n_plus * n_minus}")

    # golden test
    T = polygen(QQ, 'T')
    cp = B2.charpoly(T)
    golden = T**2 + T - 1
    print(f"  T^2+T-1 divides charpoly: {cp % golden == 0}")

    # walk counts sigma_k
    print(f"\n  Walk counts sigma_k = Tr(B_2^k):")
    Bpow = identity_matrix(QQ, dim)
    sigmas = {}
    for k in range(1, 9):
        Bpow = Bpow * B2_QQ
        sigmas[k] = ZZ(Bpow.trace())
        print(f"    sigma_{k} = {sigmas[k]}")

    # non-backtracking via Bass-Hashimoto
    q_isog = 2
    pm2 = matrix(QQ, identity_matrix(ZZ, dim))
    pm1 = matrix(QQ, B2)
    NB = {0: dim, 1: ZZ(B2.trace())}
    for k in range(2, 9):
        pk = B2_QQ * pm1 - q_isog * pm2
        NB[k] = ZZ(pk.trace())
        pm2, pm1 = pm1, pk

    print(f"\n  Non-backtracking NB_k:")
    for k in range(0, 9):
        print(f"    NB_{k} = {NB[k]}")

    # resolvent at beta = 137
    res = sum(e / (137 - e) for e in eigs)
    print(f"\n  Resolvent at beta=137: {res:.12f}")
    print(f"  137 + resolvent = {137 + res:.12f}")

    # ── Hecke operators T_q for all primes q < p ──
    primes_up_to_p = prime_range(2, p)

    print(f"\n  Hecke operators T_q for all {len(primes_up_to_p)} primes q < {p}:")
    print(f"  {'q':>5}  {'Tr(T_q)':>8}  {'det(T_q)':>14}  {'min eig':>10}  {'max eig':>10}")
    print(f"  {'─'*5}  {'─'*8}  {'─'*14}  {'─'*10}  {'─'*10}")

    for q in primes_up_to_p:
        Tq = M.hecke_matrix(q)
        tr = ZZ(Tq.trace())
        det_tq = ZZ(Tq.det()) if Tq.det() in ZZ else Tq.det()
        tq_eigs = sorted([RR(e) for e in Tq.change_ring(RDF).eigenvalues()])
        print(f"  {q:5d}  {tr:+8d}  {str(det_tq):>14s}  {tq_eigs[0]:+10.4f}  {tq_eigs[-1]:+10.4f}")

    # also T_p (the Atkin-Lehner)
    print(f"\n  T_{p} (Atkin-Lehner at the level):")
    Tp = M.hecke_matrix(p)
    print(f"    Tr = {Tp.trace()}, det = {Tp.det()}")
    tp_eigs = sorted([RR(e) for e in Tp.change_ring(RDF).eigenvalues()])
    print(f"    eigenvalues: {[round(e, 6) for e in tp_eigs]}")

    return {'p': p, 'dim': dim, 'sigmas': sigmas, 'NB': NB, 'eigs': eigs}


r167 = spectral_profile(167)

print("\n\n")

r197 = spectral_profile(197)
