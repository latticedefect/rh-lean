# =============================================================================
# Receipt 240: Yang-Mills from Ricci flow — the T₃ operator
# =============================================================================
#
# The framework says YM = α machinery at q=3 (Ch15 §15.1).
# The Ricci flow on B₂(167) at q=2 gives: UV saddle 137, IR saddle 12.3.
# Question: what does the flow on B₃(167) at q=3 give?
#
# B₃(167) = BrandtModule(167).hecke_matrix(3) — the 3-isogeny operator.
# It's 4-regular (q+1 = 4). The curvature quantum would be 1/4 = 1/σ₁.
# =============================================================================
from sage.all import *

phi = (1 + sqrt(RDF(5))) / 2

# Build both operators at p=167
B2 = BrandtModule(167).hecke_matrix(2)
B3 = BrandtModule(167).hecke_matrix(3)
n = B2.nrows()  # 15 for both

print('YM: COMPARING T_2 (EM) AND T_3 (STRONG) AT p=167')
print()

# Basic properties
print('T_2 (q=2, EM):')
print('  Row sums: ' + str(sorted(set([sum(int(B2[i,j]) for j in range(n)) for i in range(n)]))))
print('  Trace: ' + str(int(B2.trace())))
print('  Det: ' + str(int(B2.det())))
eigs2 = sorted([float(e.real()) for e in Matrix(RDF, B2).eigenvalues()])
print('  Eigenvalues: ' + str([round(e, 4) for e in eigs2]))
print('  Ramanujan bound 2√2 = ' + str(round(float(2*sqrt(RDF(2))), 4)))
print('  Gap Δ(2) = 3 - 2√2 = ' + str(round(3 - float(2*sqrt(RDF(2))), 6)))
print()

print('T_3 (q=3, STRONG):')
rs3 = sorted(set([sum(int(B3[i,j]) for j in range(n)) for i in range(n)]))
print('  Row sums: ' + str(rs3))
print('  Trace: ' + str(int(B3.trace())))
print('  Det: ' + str(int(B3.det())))
eigs3 = sorted([float(e.real()) for e in Matrix(RDF, B3).eigenvalues()])
print('  Eigenvalues: ' + str([round(e, 4) for e in eigs3]))
print('  Ramanujan bound 2√3 = ' + str(round(float(2*sqrt(RDF(3))), 4)))
print('  Gap Δ(3) = 4 - 2√3 = ' + str(round(4 - float(2*sqrt(RDF(3))), 6)))
print('  Max cuspidal: ' + str(round(max(e for e in eigs3 if e < max(eigs3) - 0.1), 6)))
print()

# Spectral gaps (normalised Laplacian)
for label, B_mat, q in [('T_2 (EM)', B2, 2), ('T_3 (strong)', B3, 3)]:
    P = Matrix(RDF, B_mat) / float(q+1)
    L = identity_matrix(RDF, n) - P
    L_eigs = sorted([float(e.real()) for e in L.eigenvalues()])
    print(label + ':')
    print('  Laplacian spectral gap λ₁ = ' + str(round(L_eigs[1], 8)))
    print('  Deligne gap Δ(q)/(q+1) = ' + str(round(float((sqrt(RDF(q))-1)**2 / (q+1)), 8)))
    print()

# The strong backbone
sigma2_T3 = int((B3*B3).trace())
print('Strong backbone: σ₂(T₃) = Tr(B₃²) = ' + str(sigma2_T3))
print('  α_s⁻² = σ₂(T₃) = ' + str(sigma2_T3))
print('  α_s⁻¹ = √' + str(sigma2_T3) + ' = ' + str(round(float(sqrt(RDF(sigma2_T3))), 6)))
print('  α_s = 1/√' + str(sigma2_T3) + ' = ' + str(round(1/float(sqrt(RDF(sigma2_T3))), 6)))
print()

# Resolvent on T₃
print('RESOLVENT ON T₃:')
backbone3 = float(sqrt(RDF(sigma2_T3)))
for beta in [6, 8, 8.485, 9, 10, 12, 20]:
    try:
        R = Matrix(RDF, B3) * (float(beta)*identity_matrix(RDF, n) - Matrix(RDF, B3)).inverse()
        tr = float(R.trace())
        print('  beta=' + str(beta) + ': Tr[R]=' + str(round(tr, 6)) +
              ', beta+Tr=' + str(round(beta+tr, 6)))
    except Exception:
        print('  beta=' + str(beta) + ': singular')

# Banach fixed point on T₃
print()
beta = backbone3
for _ in range(30):
    try:
        R = Matrix(RDF, B3) * (beta*identity_matrix(RDF, n) - Matrix(RDF, B3)).inverse()
        beta = backbone3 + float(R.trace())
    except Exception:
        break
print('T₃ Banach fixed point (backbone √72 = ' + str(round(backbone3, 4)) + '): β* = ' + str(round(beta, 8)))
print()

# Compare T₂ and T₃ fixed points
beta2 = 137.0
for _ in range(30):
    R = Matrix(RDF, B2) * (beta2*identity_matrix(RDF, n) - Matrix(RDF, B2)).inverse()
    beta2 = 137.0 + float(R.trace())
print('T₂ Banach fixed point: β* = ' + str(round(beta2, 8)) + ' (= α⁻¹)')
print('T₃ Banach fixed point: β* = ' + str(round(beta, 8)) + ' (= α_s⁻¹)')
print('Ratio: ' + str(round(beta2/beta, 4)))
print()

# The four condensates
print('THE FOUR CONDENSATES:')
for q in [2, 3, 5, 7]:
    Bq = BrandtModule(167).hecke_matrix(q)
    perron = max([float(e.real()) for e in Matrix(RDF, Bq).eigenvalues()])
    max_cusp = max(e for e in sorted([float(e.real()) for e in Matrix(RDF, Bq).eigenvalues()]) if e < perron - 0.1)
    gap = perron - max_cusp
    sigma2 = int((Bq * Bq).trace())
    print('  q=' + str(q) + ': Perron=' + str(round(perron, 4)) +
          ', max_cusp=' + str(round(max_cusp, 4)) +
          ', gap=' + str(round(gap, 4)) +
          ', σ₂=' + str(sigma2) +
          ', backbone=√' + str(sigma2) + '=' + str(round(float(sqrt(RDF(sigma2))), 4)))
