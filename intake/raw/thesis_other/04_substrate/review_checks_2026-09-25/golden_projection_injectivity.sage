"""Exact E8 Coxeter projection check; independent of receipt 71's norm-only test."""

from sage.all import *
from itertools import product

roots = []
for i in range(8):
    for j in range(i+1,8):
        for u,v in product((-1,1), repeat=2):
            w = [0]*8
            w[i],w[j] = u,v
            roots.append(vector(QQ,w))
for signs in product((-1,1), repeat=8):
    if prod(signs) == 1:
        roots.append(vector(QQ,[QQ(s)/2 for s in signs]))
assert len(roots) == 240

simple = [vector(QQ,[1,-1,-1,-1,-1,-1,-1,1])/2,
          vector(QQ,[1,1,0,0,0,0,0,0])]
for k in range(6):
    v=[0]*8
    v[k]=-1
    v[k+1]=1
    simple.append(vector(QQ,v))

C=identity_matrix(QQ,8)
for v in simple:
    C *= identity_matrix(QQ,8)-v.column()*v.row() # norm squared 2
assert C**30 == identity_matrix(QQ,8)
assert all(C**j != identity_matrix(QQ,8) for j in (1,2,3,5,6,10,15))
M=C**6+C**24
assert M*M+M-identity_matrix(QQ,8) == 0
K = QuadraticField(5,'sqrt5')
sqrt5 = K.gen()
phi=(1+sqrt5)/2
P=(M.change_ring(K)+phi*identity_matrix(K,8))/sqrt5
assert P*P == P
assert P.rank() == 4

images = [tuple(P*vector(K,x)) for x in roots]
print('roots',len(roots),'distinct projected images',len(set(images)))
assert len(set(images)) == 240

# Stronger reason: M is rational. A rational vector in ker(P) would satisfy
# Mv=-phi*v, impossible for nonzero rational v because -phi is irrational.
print('injectivity is true; receipt 71 checked only nonzero root images, which is insufficient')
