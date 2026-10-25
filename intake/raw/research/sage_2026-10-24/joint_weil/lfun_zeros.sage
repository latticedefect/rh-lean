# lfun_zeros.sage -- step 2 inputs of the joint Weil test (2026-10-24)
# (a) L(eta) = L(f,s), f the weight-1 newform of level 108, character chi_{-3}: Sage's CuspForms(chi,1) and the
#     eta product q prod (1-q^{6n})(1-q^{18n}) against a_eta from zeta_{Q(2^(1/3))}/zeta.
# (b) Dokchitser functional-equation checks: L(eta) with (conductor 108, gammaV [0,1] = Gamma_C(s), eps +1), and the
#     trivial-row object Z_0 = zeta_K (1+2*4^-s)(1-3^-s+3*9^-s) with the same data plus a simple pole at s=1;
#     wrong conductors for contrast.
# (c) zeros 1/2 + i gamma, 0 < gamma <= TMAX, of L(eta), L(chi_{-3}) (Dokchitser, Hardy Z sign changes + bisection),
#     zeta (mpmath.zetazero), and the local factors' zeros (closed form).
# Usage: sage lfun_zeros.sage [TMAX=40]
import sys, os, json
import mpmath
TMAX = float(sys.argv[1]) if len(sys.argv) > 1 else 40.0
HERE = os.path.dirname(os.path.abspath(sys.argv[0]))
NC = 40000
NCHK = 6000
PREC = 192   # bits for the zero search: Dokchitser loses ~ pi t/2 / log 10 digits at height t
R.<x> = QQ[]
F.<b> = NumberField(x^3 - 2)
# a_eta multiplicative: trace of Frobenius in the 2-dim rep of S3 (0 for p = 2 mod 3; 2 or -1 for p = 1 mod 3 by
# whether 2 is a cube mod p), local factor 1 at 2, 3.  Checked below against zeta_F/zeta and the eta product.
aeta = [0] * (NC + 1); aeta[1] = 1
loc = {}
for q in prime_range(2, NC + 1):
    if q in (2, 3):
        continue
    chi = kronecker_symbol(-3, q)
    t = 0 if q % 3 == 2 else (2 if power_mod(2, (q - 1) // 3, q) == 1 else -1)
    seq = [1, t]
    while q^len(seq) <= NC:
        seq.append(t * seq[-1] - chi * seq[-2])
    loc[q] = seq
for n in range(2, NC + 1):
    fa = factor(n); v = 1
    for q, e in fa:
        if q in (2, 3): v = 0; break
        v *= loc[q][e]
    aeta[n] = v
zF = F.zeta_coefficients(NCHK)
aF = [0] + list(zF)
aeta_chk = [0] * (NCHK + 1)
for d in range(1, NCHK + 1):
    if aF[d]:
        for m in range(1, NCHK // d + 1):
            aeta_chk[d * m] += aF[d] * moebius(m)
out = {}
# (a)
eps = [c for c in DirichletGroup(108) if c.conductor() == 3 and c(-1) == -1][0]
S = CuspForms(eps, 1)
fq = S.basis()[0].qexp(400)
out['S1_108_chi-3_dim'] = int(S.dimension())
out['newform_vs_aeta_n<400'] = all(fq[n] == aeta[n] for n in range(1, 400))
out['multiplicative_aeta_vs_zetaF/zeta_n<=6000'] = all(aeta_chk[n] == aeta[n] for n in range(1, NCHK + 1))
Q.<q> = PowerSeriesRing(ZZ, default_prec=NCHK + 1)
etaprod = q * prod((1 - q^(6 * n)) * (1 - q^(18 * n)) for n in range(1, NCHK // 6 + 2))
out['etaproduct_vs_aeta_n<=6000'] = all(etaprod[n] == aeta[n] for n in range(1, NCHK + 1))
# Z_0 coefficients: zeta_K * P * R  (zeta_K = sum_{d|n} chi_{-3}(d))
zK = [0] + [sum(kronecker_symbol(-3, dd) for dd in divisors(n)) for n in range(1, NCHK + 1)]
PR = {1: 1, 3: -1, 9: 3, 4: 2, 12: -2, 36: 6}       # (1+2*4^-s)(1-3^-s+3*9^-s)
a0 = [0] * (NCHK + 1)
for m, c in PR.items():
    for n in range(1, NCHK // m + 1):
        a0[m * n] += c * zK[n]
# (b) functional equations
def dok(cond, gV, coeffs, poles=None, prec=53):
    L = Dokchitser(conductor=cond, gammaV=gV, weight=1, eps=1, poles=poles if poles else [], prec=prec)
    M = L.num_coeffs()
    assert M <= len(coeffs) - 1, M
    L.init_coeffs(coeffs[1:M + 1])
    return L, M
fe = {}
for cond in [108, 36, 27, 216]:
    L, M = dok(cond, [0, 1], aeta)
    fe['L(eta) cond %d' % cond] = float(abs(L.check_functional_equation()))
for cond in [108, 3, 36]:
    L, M = dok(cond, [0, 1], a0, poles=[1])
    fe['Z_0 cond %d (pole at 1)' % cond] = float(abs(L.check_functional_equation()))
out['functional_equation_residual'] = fe
for k, v in out.items():
    print('%-40s %s' % (k, v))
# (c) zeros
def hardy_zeros(L, cond, gV, tmax, step=0.05):
    CF = ComplexField(PREC)
    def Lam(t):
        s = CF(0.5, t)
        g = CF(cond)^(s / 2)
        for mu in gV:
            g *= CF(pi)^(-(s + mu) / 2) * ((s + mu) / 2).gamma()
        return g * CF(L(s))
    ts = [step * k for k in range(int(tmax / step) + 2)]
    vals = [Lam(t) for t in ts]
    maxim = max(abs(v.imag()) / max(abs(v), 1e-300) for v in vals)
    zs = []
    for k in range(len(ts) - 1):
        a, bb = vals[k].real(), vals[k + 1].real()
        if a == 0:
            zs.append(ts[k]); continue
        if a * bb < 0:
            lo, hi, flo = ts[k], ts[k + 1], a
            for _ in range(45):
                mid = (lo + hi) / 2; fm = Lam(mid).real()
                if fm * flo <= 0: hi = mid
                else: lo, flo = mid, fm
            zs.append((lo + hi) / 2)
    return zs, float(maxim), complex(CDF(Lam(0.0)))
set_verbose(-2)
Leta, _ = dok(108, [0, 1], aeta, prec=PREC)
out['L(eta) FE residual at prec %d' % PREC] = float(abs(Leta.check_functional_equation()))
zeta_eta, im_eta, lam_half = hardy_zeros(Leta, 108, [0, 1], TMAX)
print('L(eta): %d zeros in (0,%g], max |Im Lambda|/|Lambda| on line %.1e, Lambda(1/2) = %s, L(eta,1/2) = %s'
      % (len(zeta_eta), TMAX, im_eta, lam_half, CDF(Leta(0.5))))
chi = [0] + [kronecker_symbol(-3, n) for n in range(1, NC + 1)]
print('num_coeffs L(eta) at prec %d: %d' % (PREC, Leta.num_coeffs()))
Lchi = Dokchitser(conductor=3, gammaV=[1], weight=1, eps=1, prec=PREC)
Lchi.init_coeffs(chi[1:Lchi.num_coeffs() + 1])
out['L(chi_-3) FE residual'] = float(abs(Lchi.check_functional_equation()))
zeta_chi, im_chi, _ = hardy_zeros(Lchi, 3, [1], TMAX)
print('L(chi_-3): %d zeros, FE %.1e, Im ratio %.1e' % (len(zeta_chi), out['L(chi_-3) FE residual'], im_chi))
mpmath.mp.dps = 20
zz = []; k = 1
while True:
    g = float(mpmath.zetazero(k).imag)
    if g > TMAX: break
    zz.append(g); k += 1
# local-factor zeros (exact): P: gamma = (2k+1) pi / log 4 ; R: 3^{-s} = (1 +- i sqrt 11)/6
phi = float(atan(sqrt(11.0)))
zP = [float((2 * k + 1) * pi / log(4.0)) for k in range(0, 200) if (2 * k + 1) * pi / log(4.0) <= TMAX]
zR = sorted([g for k in range(-50, 50) for g in [float((2 * pi * k + phi) / log(3.0)), float((2 * pi * k - phi) / log(3.0))] if 0 < g <= TMAX])
out['zeros'] = {'L_eta': zeta_eta, 'L_chi-3': zeta_chi, 'zeta': zz, 'P_2': zP, 'R_3': zR, 'TMAX': TMAX}
print('first L(eta) zeros:', ['%.10f' % z for z in zeta_eta[:6]])
print('first L(chi) zeros:', ['%.10f' % z for z in zeta_chi[:4]])
print('counts: L_eta %d, L_chi %d, zeta %d, P %d, R %d' % (len(zeta_eta), len(zeta_chi), len(zz), len(zP), len(zR)))
json.dump(out, open(os.path.join(HERE, 'lfun_zeros.json'), 'w'), indent=1, default=lambda o: float(o))
print('saved lfun_zeros.json')
