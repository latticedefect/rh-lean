# Gross lattice of Lam0 (j = 0): Q(b,c,d) = 3b^2 + 4bd + 4p c^2 + 4p cd + 4(p+1)/3 d^2 ; successive minima by brute force
import itertools
for p in [5, 11, 17, 23, 29, 41, 47, 167]:
    k = 4*(p+1)//3
    Q = lambda b, c, d: 3*b*b + 4*b*d + 4*p*c*c + 4*p*c*d + k*d*d
    R = 12
    vs = sorted(((Q(b,c,d), (b,c,d)) for b,c,d in itertools.product(range(-R,R+1), repeat=3) if (b,c,d) != (0,0,0)))
    # greedy successive minima
    import fractions
    basis = []
    def rank(vecs):
        import copy
        M = [list(map(fractions.Fraction, v)) for v in vecs]
        r = 0
        for col in range(3):
            piv = next((i for i in range(r, len(M)) if M[i][col] != 0), None)
            if piv is None: continue
            M[r], M[piv] = M[piv], M[r]
            for i in range(len(M)):
                if i != r and M[i][col] != 0:
                    f = M[i][col] / M[r][col]
                    M[i] = [a - f*b for a, b in zip(M[i], M[r])]
            r += 1
        return r
    mins = []
    for q, v in vs:
        if rank(basis + [v]) > len(basis):
            basis.append(v); mins.append((q, v))
        if len(basis) == 3: break
    print(p, "minima", [m[0] for m in mins], "vectors", [m[1] for m in mins], "(4p+1)/3 =", (4*p+1)/3)
