# Proof hints for FillM8 Part 4 (map23_67), 2026-11-06. Sage 10.9, run once; output = the linear_combination
# coefficients (multiples of s^2 - 5) and the q values used in Part 4. Every identity is re-checked by the Lean kernel.
R.<s,a0,a1,a2,b0,b1,b2> = PolynomialRing(QQ)
K23 = matrix(QQ,[[-1/2,1,3/2],[1,1/3,4/3],[3/2,4/3,2/3]])
K67 = matrix(QQ,[[1/3,4/3,1,1,1,1],[4/3,1/2,7/6,1,1,7/6],[1,7/6,1/2,7/6,1,7/6],[1,1,7/6,1/2,4/3,1],[1,1,1,4/3,1/2,7/6],[1,7/6,7/6,1,7/6,1/2]])
B23 = matrix(QQ,[[0,0,3],[0,1,2],[1,1,1]]); B67 = matrix(QQ,[[1,2,0,0,0,0],[1,0,1,0,0,1],[0,1,0,1,0,1],[0,0,1,0,2,0],[0,0,0,2,0,1],[0,1,1,0,1,0]])
x = [vector(R,[2,3,6]), vector(R,[3+3*s,-9-3*s,6]), vector(R,[3-3*s,-9+3*s,6])]
y = [vector(R,[1,2,2,2,2,2]), vector(R,[-12/5*s,-6+18/5*s,6,-3-3/5*s,-3-3/5*s,6]), vector(R,[12/5*s,-6-18/5*s,6,-3+3/5*s,-3+3/5*s,6])]
lam = [3, (-1+s)/2, (-1-s)/2]
I = R.ideal(s^2-5)
def cert(D):
    D = R(D); q, r = D.quo_rem(s^2-5)
    assert r == 0, ("not divisible", D)
    return q
def B(K,u,v): return u*K.change_ring(R)*v
a = vector(R,[a0,a1,a2]); b = vector(R,[b0,b1,b2])
q1 = -195-57*s; q2 = -195+57*s
# parseval: K(a,b)*21780*121 = 21780*B(x0,a)B(x0,b) + 121*(B(x1,a)B(x1,b) q2 + B(x2,a)B(x2,b) q1)
D = B(K23,a,b)*21780*121 - (21780*B(K23,x[0],a)*B(K23,x[0],b) + 121*(B(K23,x[1],a)*B(K23,x[1],b)*q2 + B(K23,x[2],a)*B(K23,x[2],b)*q1))
print("PARS", cert(D))
print("Q1Q2", cert(q1*q2-21780))
for k in range(3):
  for l in range(3):
    print("O23",k,l, R(B(K23,x[k],x[l])).reduce(I), "cert", cert(B(K23,x[k],x[l]) - R(B(K23,x[k],x[l])).reduce(I)))
for k in range(3):
  for l in range(3):
    print("O67",k,l, R(B(K67,y[k],y[l])).reduce(I), "cert", cert(B(K67,y[k],y[l]) - R(B(K67,y[k],y[l])).reduce(I)))
for k in range(3):
  v = B23.transpose().change_ring(R)*x[k] - lam[k]*x[k]; print("E23",k,[ (cert(2*c)) for c in v])
  w = B67.transpose().change_ring(R)*y[k] - lam[k]*y[k]; print("E67",k,[ (cert(2*c)) for c in w])
print("A1", cert((5/2+s)*(-162+42*s) - q1), "A2", cert((5/2-s)*(-162-42*s) - q2))
