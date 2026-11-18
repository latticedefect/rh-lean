# Helper (not a test): quotients (LHS - RHS) / (t^2 - t - 1) for the matrix identities stated in H4Fold.lean,
# so each entry is closed by `linear_combination q * ht`.
R.<t> = QQ[]
u = t^2 - t - 1
s = t - 1
H = matrix(R, [[t,0,0,0,s^2,0,0,0],[0,s,1,0,0,-s,1,0],[0,1,0,s,0,1,0,-s],[0,0,s,1,0,0,-s,1],
               [s^2,0,0,0,t,0,0,0],[0,-s,1,0,0,s,1,0],[0,1,0,-s,0,1,0,s],[0,0,-s,1,0,0,s,1]])
E = matrix(R, [[0,-1,1,0,0,-1,1,0],[0,0,0,1,0,0,0,1],[0,1,1,0,0,1,1,0],[1,0,0,0,1,0,0,0],
               [0,0,1,-1,0,0,-1,1],[0,0,-1,-1,0,0,1,1],[0,-1,0,0,0,1,0,0],[-1,0,0,0,1,0,0,0]])
D = diagonal_matrix(R, [-2,2,2,2,-2*s,2*s,2*s,2*s])
J = matrix(R, 8, 8, lambda i,j: 1 if j == (i+4) % 8 else 0)
def quots(M):
    qs = set()
    for x in M.list():
        q, r = x.quo_rem(u)
        assert r == 0, (x, r)
        qs.add(q)
    return qs
print("E H - D E :", quots(E*H - D*E))
print("H H - ((6-2t) 1 + (2t-2) J) :", quots(H*H - ((6-2*t)*identity_matrix(R,8) + (2*t-2)*J)))
T = H[:4,:]
print("T T^T - (6-2t) 1 :", quots(T*T.transpose() - (6-2*t)*identity_matrix(R,4)))
print("E E^T :", (E*E.transpose()).diagonal(), (E*E.transpose()).is_diagonal())
print("det form:", ((4*s)^3*(t^2 - s^4) - 256*s^4).quo_rem(u))
print("prod eVal:", prod(D.diagonal()).quo_rem(u), " vs 256 s^4:", (256*s^4).quo_rem(u))
