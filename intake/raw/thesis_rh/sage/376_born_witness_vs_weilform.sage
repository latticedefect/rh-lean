"""
Can the finite Born zero-side reach the Weil form? 2026-09-21.

bornWitness(bl,g) = 2 * sum_i ghat(arccos(lam_i/(2 sqrt 2)))^2
weilForm(x,g)     = 2 M0(g)^2 + (1/pi) int_0^inf ghat(t)^2 k(t) dt
                       - 2 sum_{n<=x} Lambda(n) n^{-1/2} A_g(log n)
arccos lands in [0,pi], so the left side samples ghat only on a BOUNDED
angle range. This run measures both sides at level 167 for real windows.
"""
import json, math
from mpmath import mp, digamma

RR = RealField(80)

B = BrandtModule(167).hecke_matrix(2)
print("Brandt B_2(167):", B.nrows(), "x", B.ncols(), " row sums:", sorted(set(sum(r) for r in B.rows())))
ev = sorted([float(z) for z in B.change_ring(RDF).eigenvalues()])
print("eigenvalues:", [round(z,6) for z in ev])

TWO_RT2 = 2*math.sqrt(2)
def satake(lam):
    x = lam/TWO_RT2
    x = max(-1.0, min(1.0, x))
    return math.acos(x)
theta = [satake(l) for l in ev]
print("satake angles (q=2):", [round(t,6) for t in theta])
print("angle range: [%.4f, %.4f]  (arccos range is [0, %.4f])"
      % (min(theta), max(theta), math.pi))

H = float(0.002); 
def bump(a):
    def f(w):
        if abs(w) >= a: return 0.0
        return math.exp(-1/(1-(w/a)**2))
    return f

def ghat(g, a, tau):
    n = int(2*a/H)+1; h = 2*a/n; s = 0.0
    for i in range(n+1):
        w = -a + i*h
        s += g(w)*math.cos(tau*w)*(h if 0 < i < n else h/2)
    return s

def M0(g, a):
    n = int(2*a/H)+1; h = 2*a/n; s = 0.0
    for i in range(n+1):
        w = -a + i*h
        s += g(w)*math.exp(-w/2)*(h if 0 < i < n else h/2)
    return s

def autocorr(g, a, t):
    n = int(4*a/H)+1; h = 4*a/n; s = 0.0
    for i in range(n+1):
        w = -2*a + i*h
        s += g(w)*g(w+t)*(h if 0 < i < n else h/2)
    return s

mp.dps = 20
def kfun(tau):
    return float(digamma(mp.mpf(0.25) + 1j*mp.mpf(tau)/2).real) - math.log(math.pi)

rows = []
for x in [float(3.0), float(10.0), float(50.0)]:
    a = math.log(x)/2; g = bump(a)
    born = 2*sum(ghat(g,a,t)**2 for t in theta)
    m0 = M0(g,a)
    TAUMAX = float(400.0); NT = 8000; ht = TAUMAX/NT
    arch = 0.0
    for j in range(1, NT+1):
        tau = j*ht
        gh = ghat(g,a,tau)
        if gh != 0.0: arch += gh*gh*kfun(tau)*ht
    arch /= math.pi
    prime = 0.0
    n = 2
    while n <= x:
        m = Integer(n)
        if m.is_prime_power():
            L = float(RR(m.prime_factors()[0]).log())
            prime += L/math.sqrt(n)*autocorr(g,a,math.log(n))
        n += 1
    W = 2*m0*m0 + arch - 2*prime
    # how much ghat^2 mass lies beyond the reachable angle range
    reach = max(theta)
    tail = 0.0
    for j in range(1, NT+1):
        tau = j*ht
        if tau > reach:
            gh = ghat(g,a,tau)
            tail += gh*gh*abs(kfun(tau))*ht
    tail /= math.pi
    rows.append(dict(x=float(x), born=float(born), weil=float(W),
                     arch=float(arch), prime=float(prime), M0=float(m0),
                     ghat0=float(ghat(g,a,0.0)),
                     tail_beyond_reach=float(tail)))
    print("x %5.1f  born %.6e   weil %.6e   born/weil %.4f"
          % (x, born, W, born/W if W else float('nan')))
    print("        ghat(0) %.6e   |ghat|^2 k mass beyond tau=%.3f : %.6e"
          % (ghat(g,a,0.0), reach, tail))

json.dump(dict(eigenvalues=[float(z) for z in ev],
               theta=[float(t) for t in theta], rows=rows),
          open("sage/_out/376_born_witness_vs_weilform.json","w"), indent=1)
print("WROTE sage/_out/376_born_witness_vs_weilform.json")
