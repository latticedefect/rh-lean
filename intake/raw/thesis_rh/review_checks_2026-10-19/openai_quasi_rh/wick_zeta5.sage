# Wick = generator of Gal(Q(zeta5)/Q); golden pair = zeta5 periods (exact)
K.<z> = CyclotomicField(5)
G = K.galois_group()
s2 = [g for g in G if g(z) == z^2][0]
conj = [g for g in G if g(z) == z^4][0]
print("order of sigma_2:", s2.order(), "| sigma_2^2 == complex conjugation:", s2^2 == conj)
p1, p2 = z + z^-1, z^2 + z^-2
print("sigma_2(z+1/z) == z^2+1/z^2:", s2(p1) == p2, "| sigma_2(z^2+1/z^2) == z+1/z:", s2(p2) == p1)
R.<T> = QQ[]
print("min poly of z+1/z:", p1.minpoly(), "| of z^2+1/z^2:", p2.minpoly())
B = BrandtModule(167).hecke_matrix(2)
cp = B.charpoly().change_variable_name("T"); cp = R(cp); print("B2(167) charpoly factors:", cp.factor())
print("orbit-a factor T^2+T-1 divides charpoly:", (cp % (T^2+T-1)) == 0)
print("2 mod 5 is a primitive root (Frob_2 generates Gal):", Mod(2,5).multiplicative_order() == 4)
