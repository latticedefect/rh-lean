# ga_lvals.sage -- central values for the Gross-Waldspurger test at a Brandt level p (p = 2 mod 3).
# Usage: sage ga_lvals.sage p  -> ga_lvals_<p>.json
# For every newform f of level p (PARI mf, every real embedding): L(f (x) rho, 1) [rho = 2-dim Artin rep of Q(2^(1/3)),
# L(rho) = zeta_{Q(cbrt2)}/zeta = L(eta), conductor 108], L(Sym^2 f, 2) [arith. normalisation, ~ Petersson norm], L(f,1),
# L(f (x) chi_{-3}, 1). Each L-function built from Euler factors, functional equation checked by lfuncheckfeq.
import sys, json, time
p = int(sys.argv[1])
t0 = time.time()
def log(*a): print("[p=%d %6.1fs]" % (p, time.time() - t0), *a, flush=True)
pari.allocatemem(6 * 10**9)
pari.set_real_precision(int(sys.argv[2]) if len(sys.argv) > 2 else 10)
N4 = 108**2 * p**2
X4 = int(pari('lfuncost(lfuncreate([n->vector(n,i,1), 0, [0,1,0,1], 2, %d, 1]), [1], 0)[1]' % N4)) + 50
XS = int(pari('lfuncost(lfuncreate([n->vector(n,i,1), 0, [0,0,1], 3, %d, 1]), [2], 0)[1]' % (p**2))) + 50
X2 = int(pari('lfuncost(lfuncreate([n->vector(n,i,1), 0, [0,1], 2, %d, 1]), [1], 0)[1]' % (9 * p))) + 50
X = max(X4, XS, X2)
log("coefficients needed: deg4 %d, sym2 %d, twist %d" % (X4, XS, X2))
pari('mf = mfinit([%d,2],0); EB = mfeigenbasis(mf); FLD = mffields(mf)' % p)
nf = int(pari('#EB'))
log("eigenforms (Galois orbits):", nf, pari('FLD'))
# a_rho(l) and chi_{-3}(l) for l <= X
pari('Xc = %d; Pr = primes([2, Xc]); arho = vector(Xc); chi3 = vector(Xc, n, kronecker(-3, n))' % X)
pari('for(i=1, #Pr, my(l=Pr[i]); if(l<=3, arho[l]=0, if(l%3==2, arho[l]=0, arho[l] = if(#polrootsmod(x^3-2, l)==3, 2, -1))))')
log("rho data done")
out = []
for k in range(1, nf + 1):
    t1 = time.time()
    pari('F = EB[%d]; c = mfcoefs(F, Xc); fp = FLD[%d]' % (k, k))
    deg = int(pari('poldegree(fp)'))
    log("orbit %d: degree %d, mfcoefs %.1fs" % (k, deg, time.time() - t1))
    pari('cl = vector(Xc, n, liftpol(c[n+1]))')
    roots = int(pari('#polroots(fp)')) if deg > 1 else 1
    for e in range(1, roots + 1):
        if deg > 1:
            pari('r = real(polroots(fp)[%d]); A = vector(Xc, n, real(subst(cl[n], y, r)))' % e)
        else:
            pari('A = vector(Xc, n, cl[n] * 1.)')
        ap = int(round(float(pari('A[%d]' % p))))
        a2, a3, a5, a7 = [float(pari('A[%d]' % q)) for q in (2, 3, 5, 7)]
        # (1) L(f x rho): local factor det(1 - T A_f(x)A_rho) ; at l = 2,3: 1 ; at p: 1 - T^2
        pari('''D4 = direuler(l=2, %d, if(l<=3, 1, if(l==%d, 1/(1 - X^2),
               my(a=A[l], t=arho[l], d=chi3[l]); 1/(1 - a*t*X + (a^2*d + t^2*l - 2*l*d)*X^2 - a*t*l*d*X^3 + l^2*d^2*X^4))))''' % (X4, p))
        pari('L4 = lfuncreate([D4, 0, [0,1,0,1], 2, %d, 1])' % N4)
        fe4 = float(pari('lfuncheckfeq(L4)'))
        v4 = float(pari('real(lfun(L4, 1))'))
        # (2) Sym^2 f, arithmetic normalisation: good l: (1-a^2... ) ; at p: 1/(1 - X)
        pari('''DS = direuler(l=2, %d, if(l==%d, 1/(1 - X), my(a=A[l]); 1/(1 - (a^2-l)*X + l*(a^2-l)*X^2 - l^3*X^3)))''' % (XS, p))
        pari('LS = lfuncreate([DS, 0, [0,0,1], 3, %d, 1])' % (p**2))
        feS = float(pari('lfuncheckfeq(LS)'))
        vS = float(pari('real(lfun(LS, 2))'))
        # (3) L(f,1), L(f x chi_-3, 1)
        eps = -ap if False else ap   # root number of L(f,s) = a_p (W eigenvalue), checked by lfuncheckfeq
        pari('L1 = lfuncreate([A[1..%d], 0, [0,1], 2, %d, %d])' % (X2, p, eps))
        fe1 = float(pari('lfuncheckfeq(L1)'))
        v1 = float(pari('real(lfun(L1, 1))'))
        best = None
        for et in (1, -1):
            pari('Lt = lfuncreate([vector(%d, n, A[n]*chi3[n]), 0, [0,1], 2, %d, %d])' % (X2, 9 * p, et))
            fet = float(pari('lfuncheckfeq(Lt)'))
            if best is None or fet < best[0]:
                best = (fet, et, float(pari('real(lfun(Lt, 1))')))
        rec = dict(orbit=k, degree=deg, emb=e, a2=a2, a3=a3, a5=a5, a7=a7, a_p=ap,
                   L_f_rho_1=v4, feq_f_rho=fe4, L_sym2_2=vS, feq_sym2=feS, L_f_1=v1, feq_f=fe1,
                   L_f_chi3_1=best[2], eps_f_chi3=best[1], feq_f_chi3=best[0])
        out.append(rec)
        log("  emb %d: a2 %+.6f a_p %+d | L(f x rho,1) %.12g (feq %.0f) | L(Sym2,2) %.12g (feq %.0f) | L(f,1) %.6g (feq %.0f) | L(f x chi3,1) %.6g eps %+d (feq %.0f)" % (
            e, a2, ap, v4, fe4, vS, feS, v1, fe1, best[2], best[1], best[0]))
json.dump(dict(p=p, X=dict(deg4=X4, sym2=XS, twist=X2), forms=out, seconds=time.time() - t0), open("ga_lvals_%d.json" % p, "w"), indent=1, default=float)
log("done")
