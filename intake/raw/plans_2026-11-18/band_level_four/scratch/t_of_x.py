"""Quick test (not a receipt): the band reduction's far floor mu = k(T) - 2 S(x) > 0 needs k(T) > 2 S(x),
S(x) = sum_{2 <= n <= x} Lambda(n) n^(-1/2) (265's S; 'edge' = the same over n < x), k(T) = Re psi(1/4 + iT/2) - log pi.
Prints the smallest T with mu > 0 at each integer level, and log(T/2pi) against 2 S."""
import mpmath as mp
def vm(n):
    for p in range(2, n + 1):
        if n % p == 0:
            m = n
            while m % p == 0: m //= p
            return mp.log(p) if m == 1 else 0
    return 0
def S(x, strict=False):
    return sum(vm(n) / mp.sqrt(n) for n in range(2, int(x) + 1) if (n < x if strict else True))
k = lambda T: mp.re(mp.digamma(mp.mpf(1)/4 + 1j*T/2)) - mp.log(mp.pi)
def Tmin(s):
    return mp.findroot(lambda T: k(T) - 2*s, 2*mp.pi*mp.e**(2*s))
print("x   S(x)    T_min    | S(n<x)  T_min(edge-free)")
for x in [mp.mpf(7)/2, 4, 5, 6, 7, 8, 10, 12, 16, 20, 30]:
    s1, s2 = S(x), S(x, True)
    print(f"{float(x):5.1f} {float(s1):7.4f} {float(Tmin(s1)):12.4g} | {float(s2):7.4f} {float(Tmin(s2)):12.4g}")
