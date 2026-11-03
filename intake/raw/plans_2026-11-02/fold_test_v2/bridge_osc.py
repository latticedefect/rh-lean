# E8 on both sides: absorption side (Weil form of zeta, sum over zeros) vs Hodge side (folded E8 form P_8, theta only),
# linked by the 3/2 shift U h = e^{c x} h, which moves the zero line Re w = 1/2 (c = +3/2) or 7/2 (c = -3/2) onto the
# E8 unitary line Re w = 2. (Uh)^(t) = hhat(t - i c). Photon: (Uh)^(2i) = hhat(i/2) for c = 3/2, so a zeta-photon-free
# window (hhat(i/2) = 0) has zero E8 photon, and -P_8(Uh) = (1/2pi) Int |hhat(t - ic)|^2 |Lam_8(2+it)| dt  (> 0).
# Question: is W(h) = Sum_rho |hhat(gamma)|^2 equal (or proportional) to -P_8(Uh) on photon-free windows?
import math, cmath, json, sys, runpy
ns = runpy.run_path('fold2_lib.py'); Lam = ns['Lam']; D, Th = ns['lattices']['E8']
gam = [g for g in json.load(open('zeros_zeta.json'))['zeros'] if g < 700]
TT = [0.02*k for k in range(0, 1301)]                     # t in [0, 26]
L8 = [-Lam(8, Th, t) for t in TT]                          # |Lam_8(2+it)|, > 0
assert min(L8) > 0

def hhat_g(s, z):   # h_s(x) = exp(-x^2/(2 s^2)): hhat(z) = s sqrt(2 pi) exp(-s^2 z^2/2), z complex
    return s*math.sqrt(2*math.pi)*cmath.exp(-s*s*z*z/2)
SIG = 0.35
def hhat(om, z):   # h(x) = exp(-x^2/(2 SIG^2)) cos(om x)
    return 0.5*(hhat_g(SIG, z - om) + hhat_g(SIG, z + om))

def forms(S, c, photon_at):
    n = len(S)
    # photon-free basis: b_j = h_{S[j]} - (k_j/k_0) h_{S[0]}, k_j = hhat_j(photon_at)
    k = [hhat(s, photon_at).real for s in S]
    B = [[(1.0 if i == j else 0.0) - (k[j]/k[0] if i == 0 else 0.0) for i in range(n)] for j in range(1, n)]
    def fh(coef, z): return sum(a*hhat(s, z) for a, s in zip(coef, S))
    m = len(B)
    W = [[0.0]*m for _ in range(m)]; Q = [[0.0]*m for _ in range(m)]
    Wv = [[fh(B[a], g).real for g in gam] for a in range(m)]
    Qv = [[fh(B[a], t - 1j*c) for t in TT] for a in range(m)]
    dt = TT[1] - TT[0]
    for a in range(m):
        for b in range(m):
            W[a][b] = 2*sum(x*y for x, y in zip(Wv[a], Wv[b]))
            integ = [(Qv[a][i]*Qv[b][i].conjugate()).real*L8[i] for i in range(len(TT))]
            Q[a][b] = 2*(sum(integ) - 0.5*(integ[0] + integ[-1]))*dt/(2*math.pi)
    return W, Q

def chol(A):
    n = len(A); L = [[0.0]*n for _ in range(n)]
    for i in range(n):
        for j in range(i+1):
            s = A[i][j] - sum(L[i][k]*L[j][k] for k in range(j))
            L[i][j] = math.sqrt(s) if i == j else s/L[j][j]
    return L
def jacobi(A):
    n = len(A); A = [r[:] for r in A]
    for _ in range(200):
        off = sum(A[i][j]**2 for i in range(n) for j in range(n) if i != j)
        if off < 1e-30: break
        for p in range(n):
            for q in range(p+1, n):
                if abs(A[p][q]) < 1e-300: continue
                th = (A[q][q] - A[p][p])/(2*A[p][q]); t = (1 if th >= 0 else -1)/(abs(th) + math.sqrt(th*th + 1))
                cs = 1/math.sqrt(t*t + 1); sn = t*cs
                for k in range(n):
                    akp, akq = A[k][p], A[k][q]; A[k][p] = cs*akp - sn*akq; A[k][q] = sn*akp + cs*akq
                for k in range(n):
                    apk, aqk = A[p][k], A[q][k]; A[p][k] = cs*apk - sn*aqk; A[q][k] = sn*apk + cs*aqk
    return sorted(A[i][i] for i in range(n))
def gen_eigs(W, Q):   # eigenvalues of Q^{-1} W
    L = chol(Q); n = len(L)
    def solveL(b):
        y = [0.0]*n
        for i in range(n): y[i] = (b[i] - sum(L[i][k]*y[k] for k in range(i)))/L[i][i]
        return y
    Li_W = [solveL([W[i][j] for i in range(n)]) for j in range(n)]          # columns of L^{-1} W
    M = [solveL([Li_W[j][i] for j in range(n)]) for i in range(n)]          # L^{-1} W L^{-T}
    M = [[(M[i][j] + M[j][i])/2 for j in range(n)] for i in range(n)]
    return jacobi(M)

out = []
def say(s): print(s); out.append(s)
say(f'zeros used: {len(gam)} (gamma < 700); |Lam_8(2+it)| on t in [0,16]: min {min(L8):.3g}, at 0: {L8[0]:.6f} (5/6 = {5/6:.6f})')
for S in ([0.0, 6.0, 12.0], [0.0, 4.0, 8.0, 12.0, 16.0], [0.0, 3.0, 6.0, 9.0, 12.0, 15.0, 18.0]):
    for c, ph, lab in ((1.5, 0.5j, 'c=+3/2 (zero line 1/2 -> 2), photon hhat(i/2)=0'),
                       ):
        W, Q = forms(S, c, ph)
        ev = gen_eigs(W, Q)
        diag = [W[i][i]/Q[i][i] for i in range(len(W))]; say('   W diag ' + str([f'{W[i][i]:.3g}' for i in range(len(W))]) + '  -P8U diag ' + str([f'{Q[i][i]:.3g}' for i in range(len(W))]))
        say(f'omegas={S}, sigma={SIG} {lab}\n   W/(-P8 U) generalized eigenvalues: {[f"{e:.4g}" for e in ev]}   diagonal ratios: {[f"{d:.4g}" for d in diag]}')
open(sys.argv[1], 'w').write('\n'.join(out) + '\n')
