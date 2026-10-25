import json, sys
sys.stdout.reconfigure(line_buffering=True)
N = 4000
zl = NumberField(polygen(QQ) ** 3 - 3, 't').zeta_coefficients(N)
aL = [0] * (N + 1)
for d in range(1, N + 1):
    if moebius(d) == 0: continue
    for m in range(1, N // d + 1): aL[d * m] += moebius(d) * zl[m - 1]
Ld = Dokchitser(conductor=243, gammaV=[0, 1], weight=1, eps=1, prec=53)
Ld.init_coeffs([int(a) for a in aL[1:]])
print("FE check conductor 243:", abs(Ld.check_functional_equation()))
ts = [k * 0.04 for k in range(int(30 / 0.04) + 1)]
vals = [abs(complex(Ld(0.5 + t * I))) for t in ts]
zeros = [ts[k] for k in range(1, len(ts) - 1) if vals[k] < vals[k - 1] and vals[k] < vals[k + 1] and vals[k] < 0.08]
json.dump([float(z) for z in zeros], open("zeros_243.json", "w"))
print("zeros 243:", zeros)
