# 05_atkin_lehner_trace_split_tower.sage  (2026-09-03)
# Settles the W-split traces of T_2 on the Brandt module at the four framework
# levels p in {167, 197, 263, 349}.  W is constructed as in the thesis receipts
# experiments/sage/ch12_cosmology/time_mirror_projected_test.sage and
# entropy_from_time_mirror.sage:  W = BrandtModule(p).hecke_matrix(p).
# Reports: W^2 = I, [W, T_2] = 0, tr W, dim of W = +-1 eigenspaces, the T_2
# eigenvalues in each, Tr(T_2 | W=+1), Tr(T_2 | W=-1), tr(W T_2), the exact
# check 1/phi - phi = -1, and the tower sums.  Numbers only.
from sage.all import *

R = RealField(60)
x = polygen(QQ, 'x')
levels = [167, 197, 263, 349]
S_plus = 0; S_minus = 0; N_plus_tot = 0; N_minus_tot = 0
for p in levels:
    B = BrandtModule(p)
    T2 = B.hecke_matrix(2)
    W = B.hecke_matrix(p)
    n = T2.nrows()
    I = identity_matrix(QQ, n)
    print("=" * 70)
    print("p =", p, " dim =", n, " tr T2 =", T2.trace(), " tr W =", W.trace(),
          " W^2 == I:", W*W == I, " [W,T2] == 0:", W*T2 == T2*W)
    Vp = (W - I).right_kernel()
    Vm = (W + I).right_kernel()
    print("  dim(W=+1) =", Vp.dimension(), " dim(W=-1) =", Vm.dimension())
    Tp = T2.restrict(Vp) if Vp.dimension() > 0 else matrix(QQ, 0)
    Tm = T2.restrict(Vm) if Vm.dimension() > 0 else matrix(QQ, 0)
    trp = Tp.trace() if Vp.dimension() > 0 else 0
    trm = Tm.trace() if Vm.dimension() > 0 else 0
    print("  Tr(T2|W=+1) =", trp, "  Tr(T2|W=-1) =", trm, "  sum =", trp + trm,
          "  tr(W T2) =", (W*T2).trace(), "  (check trp - trm =", trp - trm, ")")
    if Vm.dimension() > 0:
        cp = Tm.charpoly(x)
        print("  charpoly(T2|W=-1) =", cp.factor())
        print("  T2|W=-1 eigenvalues:", sorted([R(e) for e in Tm.change_ring(RDF).eigenvalues()]))
    if Vp.dimension() > 0:
        print("  T2|W=+1 eigenvalues:", sorted([R(e) for e in Tp.change_ring(RDF).eigenvalues()]))
    S_plus += trp; S_minus += trm; N_plus_tot += Vp.dimension(); N_minus_tot += Vm.dimension()

print("=" * 70)
print("tower: sum Tr(T2|W=+1) =", S_plus, "  sum Tr(T2|W=-1) =", S_minus,
      "  sum N+ =", N_plus_tot, "  sum N- =", N_minus_tot)
K = QuadraticField(5, 'r5'); r5 = K.gen(); phi = (1 + r5)/2
print("exact: 1/phi - phi =", 1/phi - phi, "   1/phi + (-phi) as roots of x^2 + x - 1:",
      (x**2 + x - 1).change_ring(K).roots(multiplicities=False))
print("thesis §12.4.1 claim (+6, -2): 1/(2*|Tr-|) =", 1/(2*abs(-2)),
      ";  with Tr- as computed at 167: 1/(2*|Tr-|) =", "undefined" if S_minus == 0 else None)
