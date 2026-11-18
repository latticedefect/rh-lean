# tail.py -- quick test (zero_side_minima, 2026-11-17). The zeros above a height T0 replaced by the smooth Riemann-von
# Mangoldt density rho(t) = log(t/2pi)/(2pi):  Ts = 2 int_{T0}^inf e(t) e(t)^T rho(t) dt, as a J x J matrix, exactly in the
# basis. Uses the finite expansion of the spherical Bessel functions,
#   (-1)^i j_{2i}(z) = [sin z sigma_i(1/z) + cos z kappa_i(1/z)] / z,
#   sigma_i(u) = sum_k (-1)^k a_{2k}(2i) u^{2k},  kappa_i(u) = sum_k (-1)^k a_{2k+1}(2i) u^{2k+1},  a_m(n) = (n+m)!/(2^m m!(n-m)!),
# so e_i(t) = (2/t)[sin(at) sigma_i + cos(at) kappa_i](u = 1/(at)) and
#   e_i e_j = (2/t^2) sum u^{m+n} [(SS + KK) + (KK - SS) cos 2at + (SK + KS) sin 2at].
# Moments: M0[p] = int (2/t^2) u^p rho dt (closed form); Mc + i Ms = int (2/t^2) u^p rho e^{2iat} dt by the convergent-in-practice
# asymptotic series of int_T^inf t^-q log(t/2pi) e^{iwt} dt = (e^{iwT} T^-q/(iw)) sum_k (q)_k (H_k(q) - L(T)) / (iwT)^k.
from math import factorial
from fractions import Fraction


def coeffs(J):
    """S[i][k] = (-1)^k a_{2k}(2i) (power u^{2k}),  K[i][k] = (-1)^k a_{2k+1}(2i) (power u^{2k+1}); exact integers."""
    def am(n, m):
        return factorial(n + m) // (2 ** m * factorial(m) * factorial(n - m)) if m <= n else 0
    S = [[(-1) ** k * am(2 * i, 2 * k) for k in range(J)] for i in range(J)]
    K = [[(-1) ** k * am(2 * i, 2 * k + 1) for k in range(J)] for i in range(J)]
    return S, K


def moments(mp, a, T, pmax, tol_digits=None):
    """M0[p], Mc[p], Ms[p] for p = 0..pmax."""
    tol = mp.mpf(10) ** (-(tol_digits or mp.mp.dps + 5))
    L = mp.log(T / (2 * mp.pi))
    w = 2 * a
    iw = mp.mpc(0, 1) * w
    eT = mp.expj(w * T)
    M0, Mc, Ms = [], [], []
    for p in range(pmax + 1):
        q = p + 2
        # non-oscillatory: (1/pi) a^-p T^-(1+p) [L/(1+p) + 1/(1+p)^2]
        M0.append(a ** (-p) * T ** (-(1 + p)) * (L / (1 + p) + mp.mpf(1) / (1 + p) ** 2) / mp.pi)
        # oscillatory series
        s = mp.mpc(0); term_poch = mp.mpf(1); H = mp.mpf(0); z = iw * T; zk = mp.mpc(1); k = 0; last = None
        while True:
            t = term_poch * (H - L) / zk
            s += t
            if k > 5 and abs(t) < tol * abs(s): break
            if last is not None and abs(t) > abs(last) and k > 10: raise RuntimeError(f'series diverging at p={p}, k={k}')
            last = t
            H += mp.mpf(1) / (q + k); term_poch *= (q + k); zk *= z; k += 1
            if k > 4000: raise RuntimeError('no convergence')
        I = eT * T ** (-q) / iw * s           # int_T^inf t^-q log(t/2pi) e^{iwt} dt
        v = a ** (-p) * I / mp.pi             # (2/t^2) rho = log/(pi t^2); u^p = (at)^-p
        Mc.append(v.real); Ms.append(v.imag)
    return M0, Mc, Ms


def smooth_tail(mp, a, J, T):
    S, K = coeffs(J)
    M0, Mc, Ms = moments(mp, a, T, 4 * J)
    Se = mp.matrix([[mp.mpf(S[i][k]) for k in range(J)] for i in range(J)])
    Ko = mp.matrix([[mp.mpf(K[i][k]) for k in range(J)] for i in range(J)])
    def hank(M, off):
        H = mp.matrix(J, J)
        for k in range(J):
            for l in range(J): H[k, l] = M[2 * k + 2 * l + off]
        return H
    # SS: powers 2k+2l; KK: 2k+2l+2; SK: 2k+(2l+1)
    A = Se * hank(M0, 0) * Se.T + Ko * hank(M0, 2) * Ko.T
    B = Ko * hank(Mc, 2) * Ko.T - Se * hank(Mc, 0) * Se.T
    SK = Se * hank(Ms, 1) * Ko.T
    C = SK + SK.T
    Ts = 2 * (A + B + C)
    return (Ts + Ts.T) / 2


def Ns(mp, t):
    return t / (2 * mp.pi) * mp.log(t / (2 * mp.pi * mp.e)) + mp.mpf(7) / 8


def pick_T0(mp, gN, gN1, N):
    """T0 in (gamma_N, gamma_{N+1}) with N_s(T0) = N if it exists there, else the midpoint."""
    try:
        T = mp.findroot(lambda t: Ns(mp, t) - N, (gN + gN1) / 2)
        if gN < T < gN1: return T, 'Ns=N'
    except Exception:
        pass
    return (gN + gN1) / 2, 'mid'


def W(mp, a, T, pmax, omega, uselog):
    """W[p] = int_T^inf t^-(2+p) a^-p [log(t/2pi) or 1] e^{i omega t} dt, p = 0..pmax (omega = 0: closed form)."""
    L = mp.log(T / (2 * mp.pi))
    out = []
    if omega == 0:
        for p in range(pmax + 1):
            v = T ** (-(1 + p)) * ((L / (1 + p) + mp.mpf(1) / (1 + p) ** 2) if uselog else mp.mpf(1) / (1 + p))
            out.append(mp.mpc(a ** (-p) * v))
        return out
    tol = mp.mpf(10) ** (-(mp.mp.dps + 5))
    iw = mp.mpc(0, 1) * omega; eT = mp.expj(omega * T); z = iw * T
    for p in range(pmax + 1):
        q = p + 2
        s = mp.mpc(0); poch = mp.mpf(1); H = mp.mpf(0); zk = mp.mpc(1); k = 0; last = None
        while True:
            t = poch * ((H - L) if uselog else mp.mpf(-1)) / zk
            s += t
            if k > 5 and abs(t) < tol * abs(s): break
            if last is not None and abs(t) > abs(last) and k > 10: raise RuntimeError(f'W diverging p={p} k={k}')
            last = t
            H += mp.mpf(1) / (q + k); poch *= (q + k); zk *= z; k += 1
        out.append(a ** (-p) * eT * T ** (-q) / iw * s)
    return out


def landau_tail(mp, a, J, T, beta):
    """2 int_T^inf e e^T (-beta cos(2at)) dt: the resonant prime-power term of the zero density at n = x = e^{2a}
    (beta = Lambda(x)/(pi sqrt(x))), the one term of -(1/pi) sum_n Lambda(n) n^-1/2 cos(t log n) with a non-oscillating
    product against e e^T."""
    S, K = coeffs(J)
    w = 2 * a
    W0 = W(mp, a, T, 4 * J, 0, False); W1 = W(mp, a, T, 4 * J, w, False); W2 = W(mp, a, T, 4 * J, 2 * w, False)
    # (2/t^2) u^p times: cos(wt) -> 2 Re W1; cos^2(wt) -> W0 + Re W2; sin(wt)cos(wt) -> Im W2
    m1 = [2 * t.real for t in W1]; m2 = [W0[p].real + W2[p].real for p in range(len(W0))]; m3 = [t.imag for t in W2]
    Se = mp.matrix([[mp.mpf(S[i][k]) for k in range(J)] for i in range(J)])
    Ko = mp.matrix([[mp.mpf(K[i][k]) for k in range(J)] for i in range(J)])
    def hank(M, off):
        H = mp.matrix(J, J)
        for k in range(J):
            for l in range(J): H[k, l] = M[2 * k + 2 * l + off]
        return H
    A = Se * hank(m1, 0) * Se.T + Ko * hank(m1, 2) * Ko.T
    B = Ko * hank(m2, 2) * Ko.T - Se * hank(m2, 0) * Se.T
    SK = Se * hank(m3, 1) * Ko.T
    Tl = -2 * beta * (A + B + SK + SK.T)
    return (Tl + Tl.T) / 2
