B = BrandtModule(11)
I = B.right_ideals()
print(len(I))
for J in I:
    O = J.right_order()
    th = O.unit_ideal().theta_series(12)
    print(th)
print(B.hecke_matrix(2))
print(B.hecke_matrix(3))
