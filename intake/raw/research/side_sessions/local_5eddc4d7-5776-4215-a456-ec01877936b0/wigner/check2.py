exec(open('check.py').read().split('print("Λ check')[0])
mp.mp.dps = 20
x = mp.mpf(2)
s = 1 + 2j*x
for j in [1, 2, 4, 16, 64, 256, 1024]:
    print("C_j(1+2ix), j=%d:" % j, mp.nstr(C(j, s), 10), " C_{1/j}:", mp.nstr(C(mp.mpf(1)/j, s), 10) if j in (2,16) else "")
