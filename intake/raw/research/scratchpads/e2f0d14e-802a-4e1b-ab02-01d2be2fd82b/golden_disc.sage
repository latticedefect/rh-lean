K.<r5> = QuadraticField(5); phi = (1 + r5)/2
R.<s> = K[]
f = s^2 + (149/6896*r5 - 199379/103440)*s - 61769/3310080*r5 + 9138209/9930240   # golden, x=0 front, margin 0
disc = f.discriminant()
print("discriminant in Q(sqrt5):", disc, "| is a square in Q(sqrt5):", disc.is_square())
print("norm of discriminant to Q:", disc.norm().factor())
print("f irreducible over Q(sqrt5):", f.is_irreducible())
