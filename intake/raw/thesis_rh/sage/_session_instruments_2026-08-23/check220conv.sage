# Convention check: Tr(T_n | S2(Gamma0(p))) = Tr(Brandt T_n) - sigma_1(n) ?
# Ground truth via modular symbols (cuspidal, sign 0 gives 2x; use sign +1... use dimension-matched newform traces)
for p in [11, 37, 101]:
    B = BrandtModule(p)
    S = CuspForms(Gamma0(p), 2)
    print("p=%d  dim S2=%d  brandt dim=%d" % (p, S.dimension(), B.dimension()))
    for n in [2, 3, 4, 5, 9, 25]:
        if n % p == 0: continue
        tb = ZZ(B.hecke_matrix(n).trace()) - sigma(n, 1)
        tm = ZZ(S.hecke_matrix(n).trace())
        flag = "OK" if tb == tm else "MISMATCH"
        print("  n=%2d  brandt-eis=%5d  cuspforms=%5d  %s" % (n, tb, tm, flag))
