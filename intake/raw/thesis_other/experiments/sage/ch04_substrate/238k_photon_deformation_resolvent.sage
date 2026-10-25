# =============================================================================
# Receipt 238k: Photon deformation on curved core + resolvent saddle at Z_A
# =============================================================================
from sage.all import *
import math

B = BrandtModule(167).hecke_matrix(2)
n = 15
phi = (1 + sqrt(RDF(5))) / 2
core = [1,2,3,4,5,6,7,8,9,10,13,14]
nc = len(core)

B_core = Matrix(ZZ, nc, nc)
for i_idx, i in enumerate(core):
    for j_idx, j in enumerate(core):
        B_core[i_idx, j_idx] = B[i, j]

eigs_core = sorted([float(e.real()) for e in Matrix(RDF, B_core).eigenvalues()], reverse=True)
pf = eigs_core[0]
shift = 3.0 - pf

print('PHOTON DEFORMATION ON THE CURVED CORE')
print()
print('Full graph photon: lambda = 3 (exact Goldstone)')
print('Core Perron eigenvalue: ' + str(round(pf, 8)))
print('Photon mass shift: ' + str(round(shift, 8)))
print()
print('Core eigenvalues:')
for e in eigs_core:
    tag = ''
    if abs(abs(e) - float(phi)) < 0.01: tag = ' <- golden'
    if abs(abs(e) - float(1/phi)) < 0.01: tag = ' <- golden'
    if e == eigs_core[0]: tag = ' <- Perron-Frobenius'
    print('  ' + str(round(e, 8)) + tag)
print()

# Perron eigenvector (deformed photon)
core_degs = [sum(int(B_core[i,j]) for j in range(nc)) for i in range(nc)]
eig_data = Matrix(RDF, B_core).eigenvectors_right()
pf_vec = None
for (ev, vecs, mult) in eig_data:
    if abs(float(ev.real()) - pf) < 0.01:
        pf_vec = vecs[0]
        break

norm = math.sqrt(sum(float(v)**2 for v in pf_vec))
pf_norm = [float(v)/norm for v in pf_vec]
uniform = 1.0/math.sqrt(nc)

print('Deformed photon (Perron eigenvector):')
for i, v in enumerate(core):
    print('  v=' + str(v) + ' deg=' + str(core_degs[i]) +
          ': psi=' + str(round(pf_norm[i], 6)) + ' (uniform=' + str(round(uniform, 6)) + ')')

w2 = sum(pf_norm[i]**2 for i in range(nc) if core_degs[i] == 2)
w3 = sum(pf_norm[i]**2 for i in range(nc) if core_degs[i] == 3)
print()
print('|psi|^2 on deg-2: ' + str(round(w2, 6)) + ' (uniform: ' + str(round(3.0/12, 6)) + ')')
print('|psi|^2 on deg-3: ' + str(round(w3, 6)) + ' (uniform: ' + str(round(9.0/12, 6)) + ')')
print('Avoidance ratio: ' + str(round((w3/9)/(w2/3), 4)))
print()

# Core resolvent
print('CORE RESOLVENT:')
for beta in [10, 12, 12.3, 13, 15, 20, 50, 137]:
    R = Matrix(RDF, B_core) * (float(beta)*identity_matrix(RDF, nc) - Matrix(RDF, B_core)).inverse()
    tr = float(R.trace())
    print('  beta=' + str(beta) + ': Tr[R]=' + str(round(tr, 8)) +
          ', beta+Tr=' + str(round(beta+tr, 6)))

print()
beta = 12.0
for _ in range(30):
    R = Matrix(RDF, B_core) * (beta*identity_matrix(RDF, nc) - Matrix(RDF, B_core)).inverse()
    beta = 12.0 + float(R.trace())
print('Core Banach fixed point (backbone 12): ' + str(round(beta, 8)))

beta = 137.0
for _ in range(30):
    R = Matrix(RDF, B_core) * (beta*identity_matrix(RDF, nc) - Matrix(RDF, B_core)).inverse()
    beta = 137.0 + float(R.trace())
print('Core Banach fixed point (backbone 137): ' + str(round(beta, 8)))
