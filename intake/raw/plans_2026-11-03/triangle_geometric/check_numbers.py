# Receipt-style numerical checks for NOTES.md (stdlib only; run with /usr/bin/python3 -I check_numbers.py).
# Proposal (written before the run): (i) int ellipticKernel_m dr = (m^2-1)/(6m), i.e. twice the Selberg elliptic term, whose
# integral is (m-1/m)/12 (cone-point heat constant); (ii) for h = exp(-r^2/2), D_n = int h (-(r tanh pi r)/(2n) + K_n/2 - log n/(2pi))
# tends to -(1/2pi) int h (Re psi(1/2+ir) + log 2pi); (iii) cuspDiff(0) = log(4/pi), cuspDiff(r) -> -log(pi) as r -> infinity.
import cmath, math

def digamma(z):
    # recurrence to Re z >= 20, then asymptotic series
    s = 0
    while z.real < 20:
        s -= 1 / z
        z += 1
    z2 = 1 / (z * z)
    B = [1/12, -1/120, 1/252, -1/240, 1/132, -691/32760, 1/12]
    series = cmath.log(z) - 1 / (2 * z)
    p = z2
    for b in B:
        series -= b * p
        p *= z2
    return s + series

def K(n, r):
    c = math.cosh(math.pi * r)
    tot = 0.0
    for k in range(1, n):
        a = math.pi - 2 * math.pi * k / n
        # cosh(a r)/cosh(pi r) computed stably
        t = math.exp(abs(a * r) - math.pi * abs(r)) * (1 + math.exp(-2 * abs(a * r))) / (1 + math.exp(-2 * math.pi * abs(r)))
        tot += t / (2 * n * math.sin(math.pi * k / n))
    return tot

def integrate(f, a, b, N):
    # Simpson
    h = (b - a) / N
    s = f(a) + f(b)
    for i in range(1, N):
        s += f(a + i * h) * (4 if i % 2 else 2)
    return s * h / 3

out = []
out.append("(i) normalisation: int K_m dr  vs (m^2-1)/(6m);  half of it vs (m-1/m)/12")
for m in (2, 3, 7):
    I = integrate(lambda r: K(m, r), -40, 40, 8000)
    out.append(f"  m={m}: int K_m = {I:.10f}  (m^2-1)/(6m) = {(m*m-1)/(6*m):.10f}  half = {I/2:.10f}  (m-1/m)/12 = {(m-1/m)/12:.10f}")

h = lambda r: math.exp(-r * r / 2)
lim = integrate(lambda r: h(r) * (-(digamma(complex(0.5, r)).real + math.log(2 * math.pi)) / (2 * math.pi)), -12, 12, 4000)
out.append("(ii) h = exp(-r^2/2): D_n = int h (-(r tanh pi r)/(2n) + K_n/2 - log n/(2pi)) dr")
for n in (50, 200, 800):
    Dn = integrate(lambda r: h(r) * (-(r * math.tanh(math.pi * r)) / (2 * n) + K(n, r) / 2 - math.log(n) / (2 * math.pi)), -12, 12, 800)
    out.append(f"  n={n}: D_n = {Dn:.8f}")
out.append(f"  limit  -(1/2pi) int h (Re psi(1/2+ir)+log 2pi) = {lim:.8f}")

cd = lambda r: digamma(complex(1, r)).real - digamma(complex(0.5, r)).real - math.log(math.pi)
out.append("(iii) cuspDiff(r) = Re psi(1+ir) - Re psi(1/2+ir) - log pi")
out.append(f"  cuspDiff(0) = {cd(0.0):.10f}   log(4/pi) = {math.log(4/math.pi):.10f}   -log pi = {-math.log(math.pi):.10f}")
for r in (0.5, 1, 2, 5, 20, 100, 1000):
    d = digamma(complex(1, r)).real - digamma(complex(0.5, r)).real
    out.append(f"  r={r}: Re psi(1+ir)-Re psi(1/2+ir) = {d:.10f}  cuspDiff = {cd(r):.10f}  8 r^2 * diff = {8*r*r*d:.6f}")
g = integrate(lambda r: h(r) * cd(r), -12, 12, 4000) / (2 * math.pi)
out.append(f"  (1/2pi) int h cuspDiff (h = exp(-r^2/2)) = {g:.8f};  g(0) = (1/2pi) int h = {integrate(h,-12,12,4000)/(2*math.pi):.8f}")
open('check_numbers_out.txt', 'w').write("\n".join(out) + "\n")
print("\n".join(out))

# (iv) Gauss-type representation (classical, NOT in Lean): psi(1+z) - psi(1/2+z) = int_0^inf e^{-zt}/(e^{t/2}+1) dt, hence
# (1/2pi) int h [Re psi(1+ir) - Re psi(1/2+ir)] dr = int_0^inf g(u)/(e^{u/2}+1) du,  g(u) = (1/2pi) int h(r) e^{-iru} dr.
out2 = ["(iv) Gauss representation of psi(1+ir) - psi(1/2+ir) (classical; numerical check only)"]
for r in (0.0, 1.0, 3.0):
    lhs = digamma(complex(1, r)) - digamma(complex(0.5, r))
    rhs = integrate(lambda t: cmath.exp(-1j * r * t) / (math.exp(t / 2) + 1), 0, 80, 40000)
    out2.append(f"  r={r}: psi(1+ir)-psi(1/2+ir) = {lhs.real:.9f}{lhs.imag:+.9f}i   int_0^inf e^(-irt)/(e^(t/2)+1) dt = {rhs.real:.9f}{rhs.imag:+.9f}i")
lhs = integrate(lambda r: h(r) * (digamma(complex(1, r)).real - digamma(complex(0.5, r)).real), -12, 12, 4000) / (2 * math.pi)
rhs = integrate(lambda u: math.exp(-u * u / 2) / math.sqrt(2 * math.pi) / (math.exp(u / 2) + 1), 0, 12, 4000)
out2.append(f"  h = exp(-r^2/2), g(u) = e^(-u^2/2)/sqrt(2pi): (1/2pi) int h (Re psi(1+ir) - Re psi(1/2+ir)) = {lhs:.8f}   int_0^inf g/(e^(u/2)+1) du = {rhs:.8f}")
open('check_numbers_out.txt', 'a').write("\n".join(out2) + "\n")
print("\n".join(out2))
