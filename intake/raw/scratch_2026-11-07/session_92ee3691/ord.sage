B.<i,j,k> = QuaternionAlgebra(QQ, -1, -167)
e = [B(1), i, (1+j)/2, (i+k)/2]
M = matrix(QQ, [list(x) for x in e])          # rows: coordinates of e_r in 1,i,j,k
O = B.quaternion_order(e)
print("order:", O.discriminant(), "maximal (disc = 167):", O.discriminant() == 167)
for r in range(4):
    for s in range(4):
        c = M.solve_left(vector(QQ, list(e[r]*e[s])))
        assert all(x in ZZ for x in c)
        print(r, s, list(c))
