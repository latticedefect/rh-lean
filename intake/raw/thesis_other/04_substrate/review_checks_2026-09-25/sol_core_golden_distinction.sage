from sage.all import *

B = BrandtModule(167).hecke_matrix(2)
core = [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14]
C = B.matrix_from_rows_and_columns(core, core)
R = PolynomialRing(QQ, 'T')
T = R.gen()
gold = T*T + T - 1

print('original_core_edges', sum(1 for i in range(12) for j in range(i+1, 12) if C[i,j] or C[j,i]))
print('original_core_det', C.det())
print('original_core_golden_remainder', R(C.charpoly()) % gold)
print('original_core_charpoly_factorization', R(C.charpoly()).factor())

# This is only the original matrix with the dying triangle edge removed;
# the nonlinear flow endpoint also reweights all surviving edges.
D = matrix(QQ, C)
i, j = core.index(7), core.index(8)
D[i,j] = 0
D[j,i] = 0
print('cut_original_core_edges', sum(1 for i in range(12) for j in range(i+1, 12) if D[i,j] or D[j,i]))
print('cut_original_core_golden_remainder', R(D.charpoly()) % gold)
