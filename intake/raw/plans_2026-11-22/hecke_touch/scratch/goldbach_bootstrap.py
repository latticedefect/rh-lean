# Quick test: how far does RH's prime-counting bound push PNT+'s door even_to_odd_goldbach?
# Door (PNT+ Goldbach.lean): a prime in (x(1-1/D), x] for all x >= x0, even Goldbach to H, odd Goldbach to x0 + 4
#   => odd Goldbach to (H - 4) D + 4.
# RH input (Carneiro et al. 2019, cited in PNT+ SecondarySummary, `sorry` there): a prime in (x - (22/25) sqrt(x) log x, x]
# for x >= 4. It sits inside (x(1-1/D), x] once x/D >= 0.88 sqrt(x) log x, i.e. sqrt(x)/log(x) >= 0.88 D; sqrt(x)/log(x)
# increases for x > e^2, so D = sqrt(h)/(0.88 log h) works for every x >= h.
import math
H = 4e18            # even Goldbach verified (PNT+ e_silva_herzog_piranian_goldbach, `sorry` there)
h = 1.1325e26       # odd Goldbach height already in PNT+ (helfgott_odd_goldbach_finite)
for k in range(20):
    D = math.sqrt(h - 4) / (0.88 * math.log(h - 4))
    hn = (H - 4) * D + 4
    print(f"step {k}: odd Goldbach to {h:.4e}  ->  D = {D:.4e}  ->  odd Goldbach to {hn:.4e}")
    if hn <= h * (1 + 1e-9):
        break
    h = hn
print(f"fixed point ~ {h:.4e} (log10 = {math.log10(h):.2f})")
