# Lower bound for lambda_1 of the rung-2 pole-free form: lambda_1(Q) >= lambda_1(Qtilde) (Q >= Qtilde proved in Lean).
from mpmath import mp, mpf, mpc, psi, log, pi, sqrt, cos, besselj, besseli, matrix, eigsy, gauss_quadrature
import time
mp.dps = 30
a = log(3)/2; l2 = log(2); S2 = sqrt(2)*l2
def K2(t): return psi(0, mpc(mpf(1)/4, t/2)).real - log(pi) - S2*cos(t*l2)
def sj(n, x): return sqrt(pi/(2*x))*besselj(n + mpf(1)/2, x)      # spherical j_n
def si(n, x): return sqrt(pi/(2*x))*besseli(n + mpf(1)/2, x)      # modified spherical i_n
# Gauss-Legendre nodes on [0,1]
from mpmath import legendre
import mpmath
def gl(nq):
    xs, ws = [], []
    # mpmath's internal Gauss-Legendre via quad's rule
    rule = mpmath.calculus.quadrature.GaussLegendre(mp)
    nodes = rule.calc_nodes(7, mp.prec)   # degree-7 level: 3*2^(7-1) nodes on [-1,1]
    return nodes
nodes = gl(7)
print("nodes per unit interval:", len(nodes))
t0 = time.time()
taus, wts = [], []
for k in range(45):
    for (x, w) in nodes:
        taus.append(k + (x + 1)/2); wts.append(w/2)
K = [K2(t) for t in taus]
print("kernel at %d nodes: %.1fs" % (len(taus), time.time() - t0))
Nmax = 32
t0 = time.time()
P = [[2*a*(-1)**i*sj(2*i, a*t) for t in taus] for i in range(Nmax)]
print("transforms: %.1fs" % (time.time() - t0))
k45 = psi(0, mpc(mpf(1)/4, mpf(45)/2)).real - log(pi)
for m1, lab in [(log(mpf(45)/(2*pi)) - mpf(17)/45 - S2, "m1 sealed 17/tau bound"), (k45 - S2, "m1 = k(45) - sqrt2 log2")]:
    for N in [16, 24, 32]:
        G = [2*a/(4*i + 1) for i in range(N)]
        M = matrix(N, N)
        for i in range(N):
            for j in range(i, N):
                s = mp.fsum(wts[q]*P[i][q]*P[j][q]*(K[q] - m1) for q in range(len(taus)))/pi
                M[i, j] = M[j, i] = s + (m1*G[i] if i == j else 0)
        v = [2*a*si(2*i, a/2) for i in range(N)]
        # normalise: beta = G^{1/2} alpha; A = G^{-1/2} M G^{-1/2}; constraint u = G^{-1/2} v
        A = matrix(N, N)
        for i in range(N):
            for j in range(N):
                A[i, j] = M[i, j]/sqrt(G[i]*G[j])
        u = matrix([v[i]/sqrt(G[i]) for i in range(N)])
        u = u/mp.norm(u)
        # orthonormal basis of u-perp by Householder
        e1 = matrix([1] + [0]*(N - 1))
        h = u - e1 if mp.norm(u - e1) > mpf(10)**(-20) else u + e1
        h = h/mp.norm(h)
        H = mp.eye(N) - 2*h*h.T
        B = H.T*A*H
        Bs = matrix(N - 1, N - 1)
        for i in range(N - 1):
            for j in range(N - 1):
                Bs[i, j] = B[i + 1, j + 1]
        ev = eigsy(Bs, eigvals_only=True)
        evs = sorted([ev[i] for i in range(N - 1)])
        print("%-26s N=%-3d lambda_1(Qtilde) = %s   lambda_2 = %s" % (lab, N, mp.nstr(evs[0], 12), mp.nstr(evs[1], 6)), flush=True)
