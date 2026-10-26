"""funcs.py -- registry of the functions whose window forms are built: archimedean data + Lambda_f(n) for n <= NMAXL (mp, 60 digits)."""
import mpmath as mp
from common import *

NMAXL = 470

def lambdas_eta(nmax):
    """Lambda of L(eta) = zeta_{Q(2^(1/3))}/zeta, copied from mp_window.py lambdas() (key 'eta')."""
    sieve = [True] * (nmax + 1); sieve[0] = sieve[1] = False
    for i in range(2, int(nmax ** 0.5) + 1):
        if sieve[i]:
            for j in range(i * i, nmax + 1, i): sieve[j] = False
    le = {}
    for q in range(2, nmax + 1):
        if not sieve[q]: continue
        lq = mp.log(q)
        cube = (q % 3 == 1) and pow(2, (q - 1) // 3, q) == 1
        k, n = 1, q
        while n <= nmax:
            if q in (2, 3): te = 0
            elif q % 3 == 2: te = 2 if k % 2 == 0 else 0
            elif cube: te = 2
            else: te = 2 if k % 3 == 0 else -1
            if te: le[n] = te * lq
            k += 1; n *= q
    return [mp.mpf(0), mp.mpf(0)] + [le.get(n, mp.mpf(0)) for n in range(2, nmax + 1)]

def build(dps=60):
    mp.mp.dps = dps
    R = {}
    R['zeta']  = dict(arch=('R', 0, 1), pole=True,  lam=lambda_from_coef(lambda n: 1, NMAXL), label='zeta (Gamma_R, q=1)')
    R['eta']   = dict(arch=('C', 108), pole=False, lam=lambdas_eta(NMAXL), label='L(eta) (Gamma_C, q=108)')
    R['zK20']  = dict(arch=('C', 20), pole=True,  lam=lambda_from_coef(coef_zk, NMAXL), label='zeta_K, K=Q(sqrt-5) [c=1] (Gamma_C, q=20)')
    R['L2_20'] = dict(arch=('C', 20), pole=False, lam=lambda_from_coef(coef_L2, NMAXL), label='L(chi-4)L(chi5) [c=-1] (Gamma_C, q=20)')
    R['chi-4'] = dict(arch=('R', 1, 4),  pole=False, lam=lambda_from_coef(coef_chi4, NMAXL), label='L(s,chi_-4) (Gamma_R(s+1), q=4)')
    R['DH']    = dict(arch=('R', 1, 5),  pole=False, lam=lambda_from_coef(coef_DH, NMAXL), label='Davenport-Heilbronn (Gamma_R(s+1), q=5)')
    R['B3']    = dict(arch=('C', 20), pole=True,  lam=lambda_from_coef(lambda n: coef_B(n, 3), NMAXL), label='B c=3: (Z1+3Z2)/2 (Gamma_C, q=20)')
    R['B0.5']  = dict(arch=('C', 20), pole=True,  lam=lambda_from_coef(lambda n: coef_B(n, mp.mpf(1) / 2), NMAXL), label='B c=1/2: (Z1+Z2/2)/2 (Gamma_C, q=20)')
    return R

if __name__ == '__main__':
    R = build()
    # sanity: zeta Lambda = von Mangoldt
    print([mp.nstr(R['zeta']['lam'][n], 6) for n in range(1, 13)])
    print([mp.nstr(R['DH']['lam'][n], 6) for n in range(1, 13)])
    print([mp.nstr(R['B3']['lam'][n], 6) for n in range(1, 13)])
    print([mp.nstr(R['zK20']['lam'][n], 6) for n in range(1, 13)], 'zK: Lambda(2)=log2*(1)?')
    # eta check against independent recursion? zeta_{Q(2^(1/3))}/zeta = L(eta): compare Lambda_eta vs mp_window's: same code.
