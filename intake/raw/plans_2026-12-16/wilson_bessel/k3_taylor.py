import sympy as sp
n, j = sp.symbols('n j')
R = sp.Rational
top = [ ((n+1)*(n+2)**2/64, 4*n-1), (-(n**3+2*n**2-3*n-3)/32, 4*n+1), ((n-1)*(n**2-2)/64, 4*n+3),
        ((n+1)*(n**3+3*n**2+4*n+1)/32, 2*n-3), (-3*(2*n**4+5*n**3+n**2+2*n+2)/64, 2*n-1),
        ((6*n**4+7*n**3-13*n**2-22*n-14)/64, 2*n+1), (-(2*n**4+n**3-3*n**2+6*n+6)/64, 2*n+3), (n**2*(n-1)/64, 2*n+5),
        ((8*n**4+21*n**3+19*n**2+18*n+6)/64, 1), (-3*(n**4+2*n**3-2*n**2-3*n-1)/32, 3), (n**2*(n+1)*(2*n+1)/64, 5) ]
for jj in range(0, 9):
    f = sp.factor(sp.expand(sum(cf*k**(2*jj+1) for cf, k in top)))
    vals = [f.subs(n, v) for v in (2, 3, 4, 10)]
    print(jj, f if jj < 5 else '', vals)
