# 12_orientation_module_and_class_numbers.sage  (2026-09-03)
# Re-verifies write-up §3 Faces 1 and 3 (thesis receipts 05_brandt_hamiltonian/sage/05; Ch12 Lean):
# BrandtModule(p, 2) dimensions at p in {167, 197, 263, 349}; multiplicities of the eigenvalues +1 and
# -1 of its T_2 (via charpoly factorisation over Z), the Eisenstein value, and dim - #(+1); the class
# numbers h(Q(sqrt(-p))) and their sum.  Numbers only.
from sage.all import *
x = polygen(QQ, 'x')
tot = 0
for p in [167, 197, 263, 349]:
    M = BrandtModule(p, 2); T = M.hecke_matrix(2); n = T.nrows()
    cp = T.charpoly(x); fac = dict(cp.factor())
    m_plus = fac.get(x - 1, 0); m_minus = fac.get(x + 1, 0)
    lin = [(str(f), e) for f, e in fac.items() if f.degree() == 1]
    g = Gamma0(p).genus()
    print("p = %d: dim BrandtModule(p,2) = %d = 1 + 2g + orient? (g = %d, 1 + 2g = %d, rest = %d) ; #(+1) = %d, #(-1) = %d ; linear factors %s ; dim - #(+1) = %d" % (
        p, n, g, 1 + 2*g, n - 1 - 2*g, m_plus, m_minus, lin, n - m_plus))
    h = QuadraticField(-p).class_number(); tot += h
    print("   h(Q(sqrt(-%d))) = %d" % (p, h))
print("sum of class numbers:", tot)
print("thesis quotes: dims 42, 49, 66, 87 ; splits (6,7), (8,8), (10,11), (15,15) ; 42 - 6 = 36 ; h = 11, 10, 13, 14, sum 48")
