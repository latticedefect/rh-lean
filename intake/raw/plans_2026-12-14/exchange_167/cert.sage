B2=matrix(ZZ,[[1,2,0,0,0,0,0,0,0,0,0,0,0,0,0],[1,0,1,1,0,0,0,0,0,0,0,0,0,0,0],[0,1,0,0,0,0,0,0,0,1,0,1,0,0,0],[0,1,0,0,1,0,1,0,0,0,0,0,0,0,0],[0,0,0,1,0,1,0,0,1,0,0,0,0,0,0],[0,0,0,0,1,0,1,0,0,0,1,0,0,0,0],[0,0,0,1,0,1,0,1,0,0,0,0,0,0,0],[0,0,0,0,0,0,1,0,1,0,0,0,0,1,0],[0,0,0,0,1,0,0,1,0,0,0,0,0,1,0],[0,0,1,0,0,0,0,0,0,0,1,0,1,0,0],[0,0,0,0,0,1,0,0,0,1,0,0,0,0,1],[0,0,3,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,1,0,0,2,0,0],[0,0,0,0,0,0,0,1,1,0,0,0,0,0,1],[0,0,0,0,0,0,0,0,0,0,1,0,0,1,1]])
B3=matrix(ZZ,[[0,0,0,0,0,2,0,0,0,0,2,0,0,0,0],[0,0,0,0,1,0,1,0,0,1,0,0,0,0,1],[0,0,1,0,0,0,0,1,1,0,0,0,0,0,1],[0,0,0,2,0,0,0,0,0,0,0,0,1,1,0],[0,1,0,0,0,0,1,1,0,0,0,0,1,0,0],[1,0,0,0,0,0,0,1,1,0,0,0,1,0,0],[0,1,0,0,1,0,0,0,1,0,0,0,1,0,0],[0,0,1,0,1,1,0,0,0,1,0,0,0,0,0],[0,0,1,0,0,1,1,0,0,1,0,0,0,0,0],[0,1,0,0,0,0,0,1,1,0,1,0,0,0,0],[1,0,0,0,0,0,0,0,0,1,0,0,0,2,0],[0,0,0,0,0,0,0,0,0,0,0,1,0,3,0],[0,0,0,1,1,1,1,0,0,0,0,0,0,0,0],[0,0,0,1,0,0,0,0,0,0,2,1,0,0,0],[0,1,1,0,0,0,0,0,0,0,0,0,0,0,2]])
def cusp(B):
    return matrix(ZZ,14,14,lambda i,k: B[i,k]-B[14,k])
for (B,r) in [(B2,3),(B3,4)]:
    C=cusp(B)
    print("charpoly check", B.charpoly() == (x-r)*C.charpoly())
    M=r*identity_matrix(ZZ,14)-C
    print("det", M.det(), factor(M.det()))
    print("leading minors", [M[:k,:k].det() for k in range(1,15)])
    # LU over QQ without pivoting
    Mq=M.change_ring(QQ)
    U=copy(Mq); Linv=identity_matrix(QQ,14)
    for c in range(14):
        piv=U[c,c]
        assert piv!=0
        for rr in range(c+1,14):
            f=U[rr,c]/piv
            U.add_multiple_of_row(rr,c,-f)
            Linv.add_multiple_of_row(rr,c,-f)
    assert Linv*Mq==U
    d=[lcm([a.denominator() for a in Linv.row(i)]) for i in range(14)]
    E=diagonal_matrix(QQ,d)*Linv
    R=E*Mq
    assert all(a.is_integral() for a in E.list()) and all(a.is_integral() for a in R.list())
    E=E.change_ring(ZZ); R=R.change_ring(ZZ)
    print("E diag", E.diagonal(), "R diag", R.diagonal())
    print("maxE", max(abs(a) for a in E.list()), "maxR", max(abs(a) for a in R.list()))
    print("prodE", prod(E.diagonal()), "prodR", prod(R.diagonal()), "ratio", prod(R.diagonal())/prod(E.diagonal()))
    print("E=", [list(row) for row in E.rows()])
    print("R=", [list(row) for row in R.rows()])
