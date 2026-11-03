#!/usr/bin/python3
"""
step2: the linear (L-) frame, every rung D = 1, 2, 4, 8, 16.
Test datum: f = f_lam(x) = F(lam^2 |x|^2),  F(u) = (1+u)^{-N}  (Matern / Bessel-K family: positive definite on R^D for N > D/2,
 Fourier transform G(u) = (pi^{D/2}/Gamma(N)) 2 (pi^2 u)^{nu/2} K_nu(2 pi sqrt u), nu = N - D/2 > 0, G > 0 ;  f = h*h~ with hhat = sqrt(G)).
Mellin dictionary:  Phi_F(w) = pi^w M_F(w)/Gamma(w) = pi^w Gamma(N-w)/Gamma(N)   [dilation: Phi_lam(w) = lam^{-2w} Phi(w)],
  Phi_G(w) = Phi_F(D/2 - w),   Phi(0) = F(0) = 1,  Phi(D/2) = G(0).
  P[f]  = sum_{v in L_D} f(v) = sum_v ghat(v) >= 0 ;       2P = [Phi(0)+Phi(D/2)] + sum_{m>=1} r_D(m) (F+G)(m)      (Poisson)
  W[f]  = sum_{rho : zeros of Lam_D} Phi_f(rho)             (zero side, both signs of Im rho)
  W     = [Phi(0)+Phi(D/2)] + A + Pr ,   A = (1/2pi) int phi~(D/4+it) (Re psi(D/4+it) + a0 - ln pi) dt ,  Pr = sum_x a(x) K(x),
  phi~(w) = Phi(w)+Phi(D/2-w),  K(x) = (1/2 pi i) int_c phi~(w) x^{-w} dw = (1/Gamma(N)) [ (pi/(x lam^2))^N e^{-pi/(x lam^2)}
                                  + lam^{-D} pi^{D/2} (pi x/lam^2)^{N-D/2} e^{-pi x/lam^2} ],   Z'/Z(w) = a0 + sum_x a(x) x^{-w}.
"""
import sys, math, cmath, time
sys.path.insert(0, ".")
from fold_lib import *

out = open("step2_output.txt", "w")
def P_(*a):
    s = " ".join(str(x) for x in a); print(s); out.write(s + "\n"); out.flush()

DIMS = [1, 2, 4, 8, 16]
XMAX = 4000
MF = 20000

class Rung:
    def __init__(self, D, noff=4.0):
        self.D = D; self.N = D / 2 + noff; self.nu = noff
        self.lgN = lgamma_c(complex(self.N)).real
        self.pos = zero_positions(D)
        self.a0, self.co = logder_coeffs(D, XMAX)
        self.r = r_table_fast(D, MF) if D in (2, 4) else r_table(D, MF)
        self.rn = [(m, self.r[m]) for m in range(1, MF + 1) if self.r[m]]
        # Phi0 at zeros
        self.Phi0z = [(w, cmath.exp(w * math.log(PI) + lgamma_c(self.N - w) - self.lgN)) for w, _ in self.pos]
        # arch grid
        h = 0.02; T = 50.0; n = int(T / h)
        self.ts = [j * h for j in range(-n, n + 1)]; self.h = h
        c0 = D / 4.0
        self.arch_pre = []
        for t in self.ts:
            w = complex(c0, t)
            Ph = cmath.exp(w * math.log(PI) + lgamma_c(self.N - w) - self.lgN)
            wt = digamma_c(w).real + self.a0 - math.log(PI)
            self.arch_pre.append((t, Ph, wt))
    # ---- pieces
    def pole(self, lam):
        return 1.0 + lam ** (-self.D) * math.exp((self.D / 2) * math.log(PI) + lgamma_c(complex(self.nu)).real - self.lgN)
    def W_zero(self, lam):
        ll = math.log(lam); s = 0.0
        for w, ph in self.Phi0z:
            s += (1 if w.imag == 0 else 2) * (cmath.exp(-2 * w * ll) * ph).real
        return s
    def W_zero_by_family(self, lam):
        ll = math.log(lam); d = {}
        for (w, name), (w2, ph) in zip(self.pos, self.Phi0z):
            d[name] = d.get(name, 0.0) + (1 if w.imag == 0 else 2) * (cmath.exp(-2 * w * ll) * ph).real
        return d
    def arch(self, lam):
        ll = math.log(lam); D = self.D; s = 0.0
        for t, Ph, wt in self.arch_pre:
            ph = 2 * (cmath.exp(-2 * complex(D / 4.0, t) * ll) * Ph).real
            s += ph * wt
        return s * self.h / (2 * PI)
    def Kfun(self, x, lam):
        N = self.N; D = self.D
        y = PI / (x * lam * lam); z = PI * x / (lam * lam)
        t1 = math.exp(N * math.log(y) - y - self.lgN)
        t2 = math.exp(-D * math.log(lam) + (D / 2) * math.log(PI) + (N - D / 2) * math.log(z) - z - self.lgN)
        return t1 + t2
    def prime(self, lam):
        return sum(a * self.Kfun(x, lam) for x, a in self.co)
    def prime_split(self, lam):
        pos = neg = 0.0
        for x, a in self.co:
            v = a * self.Kfun(x, lam)
            if v > 0: pos += v
            else: neg += v
        return pos, neg
    def P_F(self, lam):
        l2 = lam * lam
        return 1.0 + sum(r * (1 + m * l2) ** (-self.N) for m, r in self.rn)
    def G_unit(self, u):
        if u == 0.0:
            return PI ** (self.D / 2) * math.exp(lgamma_c(complex(self.nu)).real - self.lgN)
        z = 2 * PI * math.sqrt(u)
        return PI ** (self.D / 2) / math.exp(self.lgN) * 2 * (PI * PI * u) ** (self.nu / 2) * besselK(self.nu, z)
    def P_G(self, lam):
        l2 = lam * lam; s = self.G_unit(0.0); 
        for m, r in self.rn:
            u = m / l2
            if 2 * PI * math.sqrt(u) > 110: break
            s += r * self.G_unit(u)
        return lam ** (-self.D) * s
    def KP(self, lam):
        """sum_{m>=1} r(m) (F+G)(m) using F-side numbers and G-side numbers (G(m) at norm m for the dilated datum)"""
        l2 = lam * lam; sF = sG = 0.0
        for m, r in self.rn:
            sF += r * (1 + m * l2) ** (-self.N)
            u = m / l2
            if 2 * PI * math.sqrt(u) < 110:
                sG += r * lam ** (-self.D) * self.G_unit(u)
        return sF, sG

if __name__ == "__main__":
    P_("== L-frame, Matern family F=(1+lam^2 u)^-N, N = D/2 + 4.  zero sets: positive-ordinate zeros listed, mirror counted by 2Re")
    for D in DIMS:
        R = Rung(D)
        P_("\n---- D = %d   N = %g   zeros used: %d  (%s)   primes/positions <= %d: %d   a0 = %.4f" % (
            D, R.N, len(R.pos), ",".join(sorted(set(n for _, n in R.pos))), XMAX, len(R.co), R.a0))
        # Poisson check
        for lam in (1.0, 1.7):
            pf = R.P_F(lam); pg = R.P_G(lam)
            P_("  Poisson check lam=%.1f : sum_v f(v) = %.12f   sum_v fhat(v) = %.12f   rel diff %.1e  (F-side tail beyond m=%d ~ poly)" % (
                lam, pf, pg, abs(pf - pg) / pf, MF))
        P_("  lam |  pole      A (arch)        Pr (primes)      pole+A+Pr      W (zeros)      |diff|     K_P=sum r(F+G)   2P_G   | W/2P")
        for lam in (0.6, 0.8, 1.0, 1.3, 1.7, 2.2):
            pole = R.pole(lam); A = R.arch(lam); Pr = R.prime(lam); Wz = R.W_zero(lam)
            sF, sG = R.KP(lam)
            twoP = 2 * R.P_G(lam)
            P_("  %.1f | %9.5f %12.6f %14.6f %14.9f %14.9f %.1e  %14.6f %14.6f | %9.2e" % (
                lam, pole, A, Pr, pole + A + Pr, Wz, abs(pole + A + Pr - Wz), sF + sG, twoP, Wz / twoP))
