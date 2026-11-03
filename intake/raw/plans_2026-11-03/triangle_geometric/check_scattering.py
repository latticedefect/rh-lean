# Receipt-style check (stdlib only; /usr/bin/python3 -I check_scattering.py).
# Proposal (written before the run): for phi(s) = Lam(2s-1)/Lam(2s), Lam(s) = pi^(-s/2) Gamma(s/2) zeta(s):
#   |phi(1/2+ir)| = 1,  phi'/phi(1/2+ir) is real, and
#   phi'/phi(1/2+ir) = 2 log pi - 2 Re psi(1/2+ir) - 4 Re zeta'/zeta(1+2ir)     (functional equation Lam(s) = Lam(1-s)).
import cmath, math

def lgamma(z):
    shift = 0
    while z.real < 20:
        shift -= cmath.log(z); z += 1
    z2 = 1 / (z * z)
    B = [1/12, -1/360, 1/1260, -1/1680, 1/1188, -691/360360, 1/156]
    s = (z - 0.5) * cmath.log(z) - z + 0.5 * math.log(2 * math.pi)
    p = 1 / z
    for b in B:
        s += b * p; p *= z2
    return s + shift

def digamma(z):
    s = 0
    while z.real < 20:
        s -= 1 / z; z += 1
    z2 = 1 / (z * z)
    B = [1/12, -1/120, 1/252, -1/240, 1/132, -691/32760, 1/12]
    series = cmath.log(z) - 1 / (2 * z); p = z2
    for b in B:
        series -= b * p; p *= z2
    return s + series

BERN = [1/6, -1/30, 1/42, -1/30, 5/66, -691/2730, 7/6, -3617/510]   # B_2 .. B_16
def zeta(s, N=40):
    t = sum(n ** (-s) for n in range(1, N))
    t += N ** (1 - s) / (s - 1) + 0.5 * N ** (-s)
    poch = s; fact = 2.0
    for k, b in enumerate(BERN, start=1):
        t += b / fact * poch * N ** (-s - 2 * k + 1)
        poch *= (s + 2 * k - 1) * (s + 2 * k)
        fact *= (2 * k + 1) * (2 * k + 2)
    return t

def logLam(s):
    return -s / 2 * math.log(math.pi) + lgamma(s / 2) + cmath.log(zeta(s))

def logphi(s):
    return logLam(2 * s - 1) - logLam(2 * s)

out = []
d = 1e-5
for r in (1.0, 3.0, 7.0):
    s = complex(0.5, r)
    dlog = (logphi(s + d) - logphi(s - d)) / (2 * d)
    phi = cmath.exp(logphi(s))
    dz = (cmath.log(zeta(1 + 2j * r + 2 * d)) - cmath.log(zeta(1 + 2j * r - 2 * d))) / (4 * d)   # zeta'/zeta(1+2ir)
    formula = 2 * math.log(math.pi) - 2 * digamma(complex(0.5, r)).real - 4 * dz.real
    out.append(f"r={r}: |phi| = {abs(phi):.10f}   phi'/phi = {dlog.real:.8f}{dlog.imag:+.2e}i   formula = {formula:.8f}")
open('check_scattering_out.txt', 'w').write("\n".join(out) + "\n")
print("\n".join(out))
