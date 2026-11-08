M3 = BrandtModule(167, 3); M1 = BrandtModule(167, 1)
def data(M):
    B = M.hecke_matrix(2).change_ring(QQ); w = M.monodromy_weights(); n = len(w)
    m = vector(QQ, [6/wi for wi in w])           # masses 12/|Aut| = 6/w
    W = M.atkin_lehner_operator(167).matrix()
    return B, m, W, n
B1, m1, W1, n1 = data(M1); B3, m3, W3, n3 = data(M3)
print("sum m:", sum(m1), sum(m3))
for (B, m, W, n, nm) in [(B1, m1, W1, n1, '167'), (B3, m3, W3, n3, '501')]:
    sa = all(m[i]*B[i,j] == m[j]*B[j,i] for i in range(n) for j in range(n))
    perm = all(sorted(r) == [0]*(n-1)+[1] for r in W.rows())
    print(nm, "self-adjoint m_i B_ij = m_j B_ji:", sa, " AL167 is a permutation:", perm, " AL^2=1:", W*W == 1, " AL B = B AL:", W*B == B*W)
D = M1.degeneracy_map(M3.level(), 1).matrix()     # rows: classes at 167, cols: classes at 501 (Sage row action v |-> v D)
D3 = M1.degeneracy_map(M3.level(), 3).matrix()
print("D shape", D.dimensions(), " row sums", set(sum(r) for r in D.rows()), " D3 row sums", set(sum(r) for r in D3.rows()))
print("Sage-equivariance D*B3 == B1*D:", D*B3 == B1*D, " D3:", D3*B3 == B1*D3)
# column convention of FillM8: T = B^T on column vectors x (x = mass-weighted), photon m, Lap = (3 - B) diag(1/m)
def K(B, m, a, b):
    n = len(m); J = matrix(QQ, n, n, [1]*(n*n)); Lap = (3*identity_matrix(QQ, n) - B) * diagonal_matrix([1/x for x in m])
    return a*J - b*Lap
K1 = K(B1, m1, 1, 1)
for name, E in [("D^T", D.transpose()), ("diag(m3) D^T diag(1/m1)", diagonal_matrix(m3)*D.transpose()*diagonal_matrix([1/x for x in m1]))]:
    E = E.change_ring(QQ)
    print(name, ": E m1 == m3:", E*m1 == m3, " E B1^T == B3^T E:", E*B1.transpose() == B3.transpose()*E)
    for a, b in [(1/16, 1/4), (1, 1), (1/4, 1/4)]:
        print("   K3 = %s J - %s Lap: isometry E^T K3 E == K1:" % (a, b), E.transpose()*K(B3, m3, a, b)*E == K1)
    # Fricke: W acts on rows in Sage; on columns as W^T
    print("   Fricke E W1^T == W3^T E:", E*W1.transpose() == W3.transpose()*E)
