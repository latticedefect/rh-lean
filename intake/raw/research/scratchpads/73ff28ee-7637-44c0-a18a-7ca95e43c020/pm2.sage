import time, sys
sys.stdout.reconfigure(line_buffering=True)
from sage.schemes.elliptic_curves.mod_poly import classical_modular_polynomial
def phi_at(ell, jx, F, p):
    k = F.prime_subfield()
    xs = [k(i) for i in range(1, ell + 3)]
    R = PolynomialRing(F, 'Y')
    V = [R([F(c) for c in pari.polmodular(ell, 0, pari.Mod(int(x), p), 'y').Vecrev()]) for x in xs]
    for i, x in enumerate(xs):
        if F(x) == jx: return V[i]
    w = [1 / prod(xs[i] - xs[m] for m in range(len(xs)) if m != i) for i in range(len(xs))]
    num = prod(jx - F(x) for x in xs)
    return sum(V[i] * (F(w[i]) * num / (jx - F(xs[i]))) for i in range(len(xs)))
p = 1013; F = GF(p^2, 'b')
rts = PolynomialRing(F, 'X')(hilbert_class_polynomial(-108)).roots()
for r, _ in rts:
    print("check j =", r, ":", phi_at(7, r, F, p) == classical_modular_polynomial(7, r).change_variable_name('Y'))
for ell, q in [(101, 50021), (307, 50021), (593, 50021)]:
    t = time.time(); pari.polmodular(ell, 0, pari.Mod(5, q), 'y'); dt = time.time() - t
    print("ell=%d: one PARI eval %.3fs, so about %.0fs per (p, ell)" % (ell, dt, dt * (ell + 2)))
