"""
hurwitz_check.sage (2026-09-27)
Z_j(N) = zeta(j, N + 1/4) (mpmath, 50 digits) against HurwitzTail.zTail_bounds (first order, every j) and
zTail_three_bounds (second order, j = 3), at N in {500, 40000}.
"""
import mpmath as mp
mp.mp.dps = 50
for N in [500, 40000]:
    for j in [3, 5, 7, 9, 11, 13]:
        m = j - 1
        z = mp.zeta(j, N + mp.mpf(1)/4)
        lo = 1 / (m * (N + mp.mpf(1)/4) ** m); hi = 1 / (m * (N - mp.mpf(3)/4) ** m)
        line = f"N={N} j={j} Z={mp.nstr(z, 20)} first-order [{mp.nstr(lo, 12)}, {mp.nstr(hi, 12)}] rel.width={mp.nstr((hi-lo)/z, 4)} ok={lo <= z <= hi}"
        if j == 3:
            u = N + mp.mpf(1)/4
            lo2 = 1/(2*u**2) + 1/(2*u**3); hi2 = 1/(2*(u - mp.mpf(1)/2)**2)
            line += f" | second-order width={mp.nstr(hi2-lo2, 4)} ok={lo2 <= z <= hi2}"
        print(line)
