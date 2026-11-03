#!/usr/bin/python3
"""
step4: the *mixture cone* -- the cleanest common frame.  For g even on R, g >= 0 (here two Gaussian bumps at x = +-a, width sigma):
   f_g(x) = int e^{-pi s |x|^2} s^{D/4} g(ln s) ds/s     (positive mixture of Gaussians => positive definite on R^D, and fhat = f because g is even)
   Phi(w) = int e^{-x (w - D/4)} g(x) dx = 2 sigma sqrt(2pi) exp(sigma^2 z^2/2) cosh(a z),   z = w - D/4     [entire, Gaussian decay: admissible]
   P_D[g]  = sum_{v in L_D} f_g(v) = int Theta_D(s) s^{D/4} g(ln s) ds/s  > 0        (g >= 0 pointwise  <=>  Theta_D > 0)
   W_D[g]  = sum_{rho : zeros of Lam_D} Phi(rho)                                      (Fourier-side object)
   explicit formula:  W = 2 Phi(0) + A + Pr ,  A = (1/2pi) int 2 Phi(D/4+it) (Re psi(D/4+it) + a0 - ln pi) dt ,  Pr = sum_x a(x) 2 x^{-D/4} g(ln x)
   Poisson:           2P = 2 Phi(0) + K_P,  K_P = 2 sum_{m>=1} r_D(m) calG(m),  calG(m) = int exp(-pi m e^x + (D/4) x) g(x) dx  (> 0)
"""
import sys, math, cmath
sys.path.insert(0, ".")
from fold_lib import *
out = open("step4_output.txt", "w")
def P_(*a):
    s = " ".join(str(x) for x in a); print(s); out.write(s + "\n"); out.flush()

DIMS = [1, 2, 4, 8, 16]
SIG = 0.15
XMAX = 4000

class Mix:
    def __init__(self, D, sig=SIG):
        self.D = D; self.sig = sig
        self.pos = zero_positions(D)
        self.a0, self.co = logder_coeffs(D, XMAX)
        self.r = r_table_fast(D, 3000) if D in (2, 4) else r_table(D, 3000)
        self.rn = [(m, self.r[m]) for m in range(1, 3001) if self.r[m]]
        h = 0.02; n = int(12.0 / sig / h)
        self.h = h; self.ts = [j * h for j in range(-n, n + 1)]
        self.psi = [digamma_c(complex(D / 4.0, t)).real + self.a0 - math.log(PI) for t in self.ts]
    def Phi(self, w, a):
        z = w - self.D / 4.0; s = self.sig
        return 2 * s * math.sqrt(2 * PI) * cmath.exp(s * s * z * z / 2) * cmath.cosh(a * z)
    def g(self, x, a):
        s = self.sig
        return math.exp(-(x - a) ** 2 / (2 * s * s)) + math.exp(-(x + a) ** 2 / (2 * s * s))
    def pole(self, a):
        return 2 * self.Phi(0.0, a).real
    def arch(self, a):
        s = self.sig; acc = 0.0
        for t, ps in zip(self.ts, self.psi):
            acc += 2 * 2 * s * math.sqrt(2 * PI) * math.exp(-s * s * t * t / 2) * math.cos(a * t) * ps
        return acc * self.h / (2 * PI)
    def prime(self, a):
        D = self.D
        return sum(c * 2 * x ** (-D / 4.0) * self.g(math.log(x), a) for x, c in self.co)
    def Wzero(self, a):
        tot = 0.0; fam = {}
        for w, name in self.pos:
            v = self.Phi(w, a)
            v = v.real if w.imag == 0 else 2 * v.real
            tot += v; fam[name] = fam.get(name, 0.0) + v
        return tot, fam
    def calG(self, m, a):
        s = self.sig; D = self.D; dx = s / 8.0
        lo = -a - 12 * s; hi = a + 12 * s
        n = int((hi - lo) / dx); acc = 0.0
        for j in range(n + 1):
            x = lo + j * dx
            e = -PI * m * math.exp(x) + (D / 4.0) * x
            if e < -700: continue
            acc += math.exp(e) * self.g(x, a)
        return acc * dx
    def KP(self, a):
        tot = 0.0
        for m, r in self.rn:
            c = self.calG(m, a)
            tot += r * c
            if c * r < 1e-18 * max(tot, 1e-300) and m > 4: break
        return 2 * tot
    def F0(self, a):
        s = self.sig; D = self.D; dx = s / 8.0
        lo = -a - 12 * s; hi = a + 12 * s; n = int((hi - lo) / dx)
        return dx * sum(math.exp((D / 4.0) * (lo + j * dx)) * self.g(lo + j * dx, a) for j in range(n + 1))

if __name__ == "__main__":
    P_("== mixture cone: g = N(x-a) + N(x+a), sigma = %.2f.  First zero ordinates (effective): D=1: gamma/2 = 7.07 ; D=2: 6.02 (L(chi4)) ; D>=4: 14.13" % SIG)
    for D in DIMS:
        M = Mix(D)
        P_("\n---- D = %d  (zeros used %d; lines: %s)" % (D, len(M.pos), ",".join(sorted(set("%s@%.1f" % (n, w.real) for w, n in M.pos if n != "4-factor")))))
        a = 0.2
        P_("  consistency at a=%.2f: Phi(0) closed %.10f vs quadrature %.10f" % (a, M.Phi(0.0, a).real, M.F0(a)))
        P_("   a  | pole=2Phi(0)    A (arch)       Pr (primes)   pole+A+Pr     W (zeros)     |diff|  | K_P (Poisson/lattice)   2P=pole+K_P | W/2P     | sign(W)")
        rows = []
        for a in [0.0, 0.1, 0.2, 0.3, 0.4, 0.5, 0.6, 0.8, 1.0, 1.2]:
            pole = M.pole(a); A = M.arch(a); Pr = M.prime(a); Wz, fam = M.Wzero(a); KP = M.KP(a)
            twoP = pole + KP
            P_("  %.2f | %12.6f %13.6f %13.6f %13.6e %13.6e %.1e | %14.6f %14.6f | %9.2e | %s" % (
                a, pole, A, Pr, pole + A + Pr, Wz, abs(pole + A + Pr - Wz), KP, twoP, Wz / twoP, "+" if Wz > 0 else "-"))
        # sign map on a fine grid
        neg = []; prev = None
        grid = [0.01 * j for j in range(0, 151)]
        sg = []
        for a in grid:
            Wz, _ = M.Wzero(a); sg.append(Wz)
        changes = sum(1 for i in range(len(sg) - 1) if sg[i] * sg[i + 1] < 0)
        fracneg = sum(1 for v in sg if v < 0) / len(sg)
        P_("  fine a-grid [0,1.5]: sign changes of W: %d ; fraction of a with W < 0: %.2f ; min W %.3e at a = %.2f ; max W %.3e" % (
            changes, fracneg, min(sg), grid[sg.index(min(sg))], max(sg)))
        # P on the same grid is positive: report min of 2P over a coarse sub-grid
        twoPs = []
        for a in [0.0, 0.2, 0.5, 1.0, 1.5]:
            twoPs.append(M.pole(a) + M.KP(a))
        P_("  2P > 0 on sub-grid: min %.4f, max %.4f" % (min(twoPs), max(twoPs)))
