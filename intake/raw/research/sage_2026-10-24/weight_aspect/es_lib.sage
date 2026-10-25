# es_lib.sage -- Cohen's Eichler-Selberg trace formula on S_k(Gamma0(N)), trivial character (loaded by es_identity.sage,
# weight_tower.sage). Tr T_n = A1 + A2 + A3 + A4; see es_identity.sage header for the formula.
def psiN(N):
    return N * prod(1 + QQ(1) / q for q in prime_divisors(N))

_HW = {}
def hw(D):
    """weighted class number h(D)/(w(D)/2) of the order of discriminant D < 0 (memoised)."""
    D = ZZ(D)
    if D in _HW: return _HW[D]
    _HW[D] = _hw(D)
    return _HW[D]

def _hw(D):
    if D == -3: return QQ(1) / 3
    if D == -4: return QQ(1) / 2
    return QQ(BinaryQF_reduced_representatives(D, primitive_only=True).__len__())

def chi0(x, N):
    return 1 if gcd(x, N) == 1 else 0

def pk_num(k, tv, nv):
    a, b = ZZ(0), ZZ(1)     # p_1, p_2
    if k == 2: return b
    for _ in range(k - 2):
        a, b = b, tv * b - nv * a
    return b

def A1(N, k, nv):
    if not ZZ(nv).is_square(): return QQ(0)
    s = ZZ(nv).isqrt()
    return QQ(nv) ** (k // 2 - 1) * chi0(s, N) * QQ(k - 1) / 12 * psiN(N)

def mu(N, tv, f, nv):
    Nf = gcd(N, f)
    cnt = sum(chi0(xv, N) for xv in range(N) if (xv * xv - tv * xv + nv) % (N * Nf) == 0)
    return psiN(N) / psiN(N // Nf) * cnt

def A2(N, k, nv, detail=None):
    tot = QQ(0)
    tmax = ZZ(4 * nv).isqrt()
    for tv in range(-tmax, tmax + 1):
        D = tv * tv - 4 * nv
        if D >= 0: continue
        inner = QQ(0)
        for f in ZZ(abs(D)).divisors():
            if D % (f * f) != 0: continue
            d = D // (f * f)
            if d % 4 not in (0, 1): continue
            inner += hw(d) * mu(N, tv, f, nv)
        tot += pk_num(k, tv, nv) * inner
    return -tot / 2

def A3(N, k, nv):
    tot = QQ(0)
    for d in ZZ(nv).divisors():
        e = nv // d
        s = QQ(0)
        for tau in ZZ(N).divisors():
            g = gcd(tau, N // tau)
            if (e - d) % g != 0: continue
            y = crt([d % tau, e % (N // tau)], [tau, N // tau]) if g == 1 else None
            if y is None:
                # g > 1 (not needed for squarefree N); solve y = d mod tau, y = e mod N/tau
                ys = [yy for yy in range(N) if (yy - d) % tau == 0 and (yy - e) % (N // tau) == 0]
                y = ys[0]
            s += euler_phi(g) * chi0(y, N)
        tot += min(d, e) ** (k - 1) * s
    return -tot / 2

def A4(N, k, nv):
    if k != 2: return QQ(0)
    return QQ(sum(tv for tv in ZZ(nv).divisors() if gcd(N, nv // tv) == 1))

def trace_ES(N, k, nv):
    a1, a2, a3, a4 = A1(N, k, nv), A2(N, k, nv), A3(N, k, nv), A4(N, k, nv)
    return a1 + a2 + a3 + a4, (a1, a2, a3, a4)

