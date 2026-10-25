import mpmath as mp
mp.mp.dps = 30
forms = BinaryQF_reduced_representatives(-108, primitive_only=True)
NT = 600
rT = [0] * (NT + 1)
for Q in forms:
    a, b, c = Q[0], Q[1], Q[2]
    for x in range(-50, 51):
        for y in range(-50, 51):
            v = a*x*x + b*x*y + c*y*y
            if 1 <= v <= NT: rT[v] += 1
bT = [mp.mpf(r) / 2 for r in rT]
sq108 = mp.sqrt(108)
def Lstar(s):
    s = mp.mpc(s); tot = mp.mpc(0)
    for n in range(1, NT + 1):
        if bT[n] == 0: continue
        z = 2 * mp.pi * n / sq108
        tot += bT[n] * ((sq108/(2*mp.pi*n))**s * mp.gammainc(s, z) + (sq108/(2*mp.pi*n))**(1-s) * mp.gammainc(1-s, z))
    return (tot + mp.mpf(3)/2/(s-1) - mp.mpf(3)/2/s) / ((sq108/(2*mp.pi))**s * mp.gamma(s))
def zK(s):  # zeta(s) L(s, chi_-3)
    return mp.zeta(s) * mp.dirichlet(s, [0, 1, -1])
for s in [mp.mpc(2, 0), mp.mpc(3, 0), mp.mpc(0.7, 5), mp.mpc(1.5, -2)]:
    r = Lstar(s) / zK(s)
    # candidate Euler factor at 2 (inert in Q(sqrt-3)) and 3 (ramified), conductor-6 order
    E2 = 1 - 2**(-2*s)
    E3 = 1 - 3**(-s)
    cand = 3 * E2 * E3 + 0
    print("s =", mp.nstr(s, 4), " Lstar/(zeta L) =", mp.nstr(r, 15))
