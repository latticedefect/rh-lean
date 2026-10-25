# data only: the Mertens function M(x) = sum_{n<=x} mu(n), and M(x)/sqrt(x).
import math
N = 10**7
mob = [1]*(N+1)
is_comp = [False]*(N+1)
primes = []
for i in range(2, N+1):
    if not is_comp[i]:
        primes.append(i); mob[i] = -1
    for p in primes:
        ip = i*p
        if ip > N: break
        is_comp[ip] = True
        if i % p == 0:
            mob[ip] = 0; break
        else:
            mob[ip] = -mob[i]
acc = 0
targets = {10**k for k in range(2, 8)}
# also track running max|M|/sqrt(x)
maxratio = 0.0; argmax = 0
print("x        M(x)     M(x)/sqrt(x)    runmax|M|/sqrt")
for n in range(1, N+1):
    acc += mob[n]
    r = abs(acc)/math.sqrt(n)
    if r > maxratio:
        maxratio = r; argmax = n
    if n in targets:
        print("%-8d %-8d %-15.5f %.5f" % (n, acc, acc/math.sqrt(n), maxratio))
print("global max |M(x)|/sqrt(x) for x<=%d: %.5f at x=%d" % (N, maxratio, argmax))
