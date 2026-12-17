from sage.all import *
ps=[p for p in prime_range(2,400) if Gamma0(p).genus()==14]
print("primes with genus X0(p)=14:", ps)
for p in ps:
    dims=sorted([f.hecke_eigenvalue_field().degree() for f in Newforms(p,names='a')])
    print(p, "newform orbit dims:", dims)
