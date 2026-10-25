#!/usr/bin/env sage
"""
Test: do the cascade rung walk counts, dims, or determinants connect
to Fibonacci/Lucas numbers? And do the cascade primes themselves have
Fibonacci structure?

Cascade primes: {23, 67, 107, 167}
Dims: {3, 6, 10, 15} = {T_2, T_3, T_4, T_5}
"""

# Fibonacci and Lucas sequences
def fib(n): return fibonacci(n)
def lucas(n): return lucas_number2(n, 1, -1)

fibs = [fib(i) for i in range(20)]
lucs = [lucas(i) for i in range(20)]
print("Fibonacci:", fibs[:16])
print("Lucas:", lucs[:16])

cascade_p = [23, 67, 107, 167]
cascade_dim = [3, 6, 10, 15]
cascade_det = [-3, -6, -24, -27]
cascade_nb6 = [131, 127, 113, 144]
cascade_s3 = [23, 13, 13, 34]

print("\n=== CASCADE PRIMES vs FIBONACCI/LUCAS ===")
for p in cascade_p:
    in_fib = p in fibs
    in_luc = p in lucs
    # Differences from nearest
    fib_near = min(fibs[2:], key=lambda f: abs(f-p))
    luc_near = min(lucs[2:], key=lambda l: abs(l-p))
    print(f"  p={p}: fib?={in_fib} (nearest F={fib_near}, gap={p-fib_near}), "
          f"lucas?={in_luc} (nearest L={luc_near}, gap={p-luc_near})")

print("\n=== CASCADE DIMS vs FIBONACCI ===")
for d in cascade_dim:
    in_fib = d in fibs
    print(f"  dim={d}: in Fibonacci? {in_fib}")

print("\n=== INTER-PRIME GAPS ===")
gaps = [cascade_p[i+1] - cascade_p[i] for i in range(3)]
print(f"  Gaps: {gaps}")
for g in gaps:
    in_fib = g in fibs
    in_luc = g in lucs
    print(f"  gap={g}: fib?={in_fib}, lucas?={in_luc}")

print("\n=== PRIME SUMS/PRODUCTS ===")
s = sum(cascade_p)
pr = 1
for p in cascade_p: pr *= p
print(f"  Sum of cascade primes: {s}")
print(f"  {s} in Fibonacci? {s in fibs}")
print(f"  {s} in Lucas? {s in lucs}")
print(f"  {s} = 364 = ? framework: 364 = 4*91 = sigma_1 * b*N+ = {4*91}")
print(f"  Pairwise sums: {[cascade_p[i]+cascade_p[j] for i in range(4) for j in range(i+1,4)]}")

print("\n=== CASCADE PRIMES mod 5 (golden field) ===")
for p in cascade_p:
    print(f"  p={p}: mod 5 = {p % 5}, splits in Q(sqrt5)? {'split' if p%5 in [1,4] else 'inert' if p%5 in [2,3] else 'ramified'}")

print("\n=== RATIOS ===")
for i in range(3):
    r = cascade_p[i+1] / cascade_p[i]
    print(f"  {cascade_p[i+1]}/{cascade_p[i]} = {float(r):.4f}  (phi={float((1+sqrt(5))/2):.4f}, phi^2={float(((1+sqrt(5))/2)^2):.4f})")

print("\n=== DET SEQUENCE {-3,-6,-24,-27} ===")
dets = [3, 6, 24, 27]
for i in range(3):
    print(f"  {dets[i+1]}/{dets[i]} = {dets[i+1]/dets[i]:.2f}")
print(f"  Products: 3*6={3*6}, 24*27={24*27}, 3*27={3*27}=n_c^4")
print(f"  6*24={6*24}=Z_A*Z_A=144=NB_6")

print("\n=== NB6 SEQUENCE {131,127,113,144} ===")
nb6s = [131, 127, 113, 144]
print(f"  131 prime? {is_prime(131)}")
print(f"  127 = 2^7 - 1 = 2^b - 1 (Mersenne at b)")
print(f"  113 prime? {is_prime(113)}")
print(f"  144 = 12^2 = Z_A^2 = F_12")
print(f"  Diffs: {[nb6s[i+1]-nb6s[i] for i in range(3)]}")
print(f"  131+113 = {131+113} = ?")
print(f"  127+144 = {127+144} = ?")
print(f"  Sum = {sum(nb6s)}")

print("\nDONE")
