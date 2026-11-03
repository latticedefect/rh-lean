"""Smooth laws for horn_dissolve (run with `sage -python`): E_m, K_n, W_n(R), the PSL2(Z) scattering quantities from mpmath.
Usage: sage -python smooth.py <receipt_dir>   -> writes data/smooth_tables.npz and prints the cont_density_split check (V3 part)."""
import sys, math, numpy as np, mpmath as mp
from scipy.integrate import quad
PI = math.pi

def E_m(m, r):
    """ellipticTerm m (r), r >= 0 array: sum_{k=1}^{m-1} [e^{-2 pi r k/m} + e^{-2 pi r (1-k/m)}] / ((1+e^{-2 pi r}) 4 m sin(pi k/m))."""
    r = np.atleast_1d(np.asarray(r, float))
    k = np.arange(1, m)
    ek = np.exp(-2 * PI * np.outer(r, k / m))
    el = np.exp(-2 * PI * np.outer(r, 1 - k / m))
    w = 1.0 / (4 * m * np.sin(PI * k / m))
    return ((ek + el) * w[None, :]).sum(axis=1) / (1 + np.exp(-2 * PI * r))

def K_n(n, r):
    """nhKernel 2 3 n (n=None: PSL2(Z), the cusp).  r >= 0."""
    r = np.asarray(r, float)
    if n is None:
        A = PI / 3
    else:
        A = 2 * PI * (1 / 6 - 1 / n)
    k = A / (4 * PI) * r * np.tanh(PI * r) + E_m(2, r) + E_m(3, r)
    if n is not None:
        k = k + E_m(n, r)
    return k

def W_n(n, R):
    """W_n(R) = 2 int_0^R K_n(r) dr (R scalar or array)."""
    Rs = np.atleast_1d(R)
    out = []
    for R1 in Rs:
        out.append(2 * quad(lambda x: float(K_n(n, x)[0]) if np.ndim(K_n(n, x)) else float(K_n(n, x)), 0, R1, epsabs=1e-12, epsrel=1e-12, limit=400)[0])
    return np.array(out)

def elliptic_const(n):
    f = lambda m: (m - 1.0 / m) / 12
    return f(2) + f(3) + (f(n) if n else 0)

def scatter_tables(rmax=31.0, h=0.002):
    mp.mp.dps = 20
    rs = np.arange(0.0, rmax + h / 2, h)
    reZ = np.zeros(len(rs)); reP1 = np.zeros(len(rs)); reP12 = np.zeros(len(rs)); cdir = np.zeros(len(rs))
    for i, r in enumerate(rs):
        r_ = mp.mpf(r)
        if r == 0:
            reZ[i] = float(mp.re(mp.zeta(1 + 2j * 1e-12, derivative=1) / mp.zeta(1 + 2j * 1e-12)))
        else:
            s = 1 + 2j * r_
            reZ[i] = float(mp.re(mp.zeta(s, derivative=1) / mp.zeta(s)))
        reP1[i] = float(mp.re(mp.digamma(1 + 1j * r_)))
        reP12[i] = float(mp.re(mp.digamma(mp.mpf(1) / 2 + 1j * r_)))
        if r > 0:
            # Lambda'/Lambda(s) = -log(pi)/2 + psi(s/2)/2 + zeta'/zeta(s);  phi'/phi(s) = 2 L'/L(2s-1) - 2 L'/L(2s)
            def LL(z):
                return -mp.log(mp.pi) / 2 + mp.digamma(z / 2) / 2 + mp.zeta(z, derivative=1) / mp.zeta(z)
            s0 = mp.mpf(1) / 2 + 1j * r_
            phip = 2 * LL(2 * s0 - 1) - 2 * LL(2 * s0)
            cdir[i] = float(-mp.re(phip) / (4 * mp.pi))
        else:
            cdir[i] = np.nan
    return rs, reZ, reP1, reP12, cdir

if __name__ == '__main__':
    R = sys.argv[1]
    rs, reZ, reP1, reP12, cdir = scatter_tables()
    split = (reP12 - math.log(PI)) / (2 * PI) + reZ / PI
    d = np.nanmax(np.abs(cdir[1:] - split[1:]))
    print("cont_density_split numeric: max |c_direct - (Gamma+zeta split)| over r in (0,31] =", d)
    np.savez_compressed(f"{R}/data/smooth_tables.npz", rs=rs, reZ=reZ, reP1=reP1, reP12=reP12, cdir=cdir, split=split)
