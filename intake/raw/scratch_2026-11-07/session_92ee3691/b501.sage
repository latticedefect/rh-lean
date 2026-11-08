import time
t=time.time()
M3 = BrandtModule(167, 3); M1 = BrandtModule(167, 1)
print("dim level 167*3:", M3.dimension(), " dim level 167:", M1.dimension())
T2 = M3.hecke_matrix(2); print("T2 row sums:", set(sum(r) for r in T2.rows()))
print("charpoly T2 @501 factored:", T2.charpoly().factor())
print("charpoly T2 @167:", M1.hecke_matrix(2).charpoly().factor())
print([m for m in dir(M3) if any(k in m for k in ('degen','ideal','pairing','weight','order','monodromy','eisen','old','new','atkin','fricke'))])
print("secs", time.time()-t)
