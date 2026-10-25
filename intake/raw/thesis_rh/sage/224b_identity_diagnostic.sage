"""
224b_identity_diagnostic.sage (2026-08-30)
Per-cell exact residual of the classical-guess identity
  Tr = (p+1)/12 [sq] - 1/2 (SH + SHchi) - lam'(n) - sqrt(n)[sq] + sigma1(n)
and an exact solve restricted to non-degenerate cells (SHp = 0).
"""
def hur(N): return QQ(-1)/12 if N == 0 else (QQ(0) if N < 0 else QQ(pari(N).qfbhclassno()))
def channels(n, p):
    SH = QQ(0); SHchi = QQ(0); SHp = QQ(0)
    t = -floor(2*sqrt(n))
    while t*t < 4*n:
        N = 4*n - t*t; h = hur(N)
        SH += h; SHchi += h*kronecker(-N, p)
        if N % p == 0: SHp += h
        t += 1
    lamp = sum(min(d, n//d) for d in divisors(n) if d != n//d)
    return SH, SHchi, SHp, QQ(lamp)
print("=== classical-guess residual, p=11, n=2..37 (res = Tr - pred):")
data = {}
for p in [11, 37, 101, 211]:
    S = CuspForms(Gamma0(p), 2)
    for n in range(2, 38):
        if n % p == 0: continue
        SH, SHchi, SHp, lamp = channels(n, p)
        sq = 1 if ZZ(n).is_square() else 0
        rt = ZZ(sqrt(n)) if sq else 0
        tr = QQ(S.hecke_matrix(n).trace())
        pred = QQ(p+1)/12*sq - (SH + SHchi)/2 - lamp - rt*sq + sigma(n,1)
        data[(p,n)] = (tr, pred, SH, SHchi, SHp, lamp, sq)
        if p == 11:
            print(" n=%2d tr=%4s res=%8s  SHp=%6s  sq=%d" % (n, tr, tr - pred, SHp, sq))
print("=== nonzero residuals elsewhere:")
for (p,n),(tr,pred,SH,SHchi,SHp,lamp,sq) in sorted(data.items()):
    if p != 11 and tr != pred:
        print(" p=%3d n=%2d res=%8s SHp=%6s sq=%d" % (p, n, tr - pred, SHp, sq))
print("=== exact solve on SHp=0 cells only (9-basis):")
rows=[]; vals=[]; cls=[]
for (p,n),(tr,pred,SH,SHchi,SHp,lamp,sq) in sorted(data.items()):
    if SHp != 0: continue
    rt = ZZ(sqrt(n)) if sq else 0
    rows.append([QQ((p+1)*sq), QQ(sq), QQ(rt), SH, SHchi, SHp, lamp, QQ(sigma(n,1)), QQ(1)])
    vals.append(tr); cls.append((p,n))
M = matrix(QQ, rows); v = vector(QQ, vals)
print("cells:", len(cls), "rank:", M.rank())
try:
    piv = M.pivot_rows()
    Msub = M.matrix_from_rows(piv); vsub = vector(QQ,[vals[i] for i in piv])
    sol = Msub.solve_right(vsub)
    res = M*sol - v
    nb = sum(1 for r in res if r != 0)
    print("consistent on all SHp=0 cells:", nb == 0, "(bad:", nb, ")")
    names = ["(p+1)sq","sq","rt.sq","SH","SHchi","SHp","lam'","sigma1","const"]
    for nm,x in zip(names,sol): print("  %-8s %s" % (nm, x))
except Exception as e:
    print("solve failed:", e)
