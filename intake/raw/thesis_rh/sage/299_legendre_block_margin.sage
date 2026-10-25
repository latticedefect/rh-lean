"""
299_legendre_block_margin.sage (2026-09-04)

Conditioning of the head pencil (blockMat - lam*gram >= 0) that
`RiemannHypothesis/BandKernel.lean:stability_band_299` takes as `hM`, at
(x1, T, J) = (299/100, 45, 45), lam = 2437/10^11, in two bases of the same
space K_J = {even polynomials of degree < 2J on [-a,a]}, a = log(x1)/2:

  monomial   e_j(w) = w^{2j},        G_{jk} = 2 a^{2j+2k+1}/(2j+2k+1)
  Legendre   L_i(w) = P_{2i}(w/a),   Ghat_{ik} = delta_ik * 2a/(4i+1)

Reported per basis: lam_min(M - lam G), the entrywise Gershgorin radius
eps = lam_min/J that a perturbation of M may carry, and eps against the arb
entry radius 259_ball_certificate_multi.sage achieves.

Also computed: the exact rational orthogonality identity
  sum_{j<=i} sum_{l<=k} c_{i,j} c_{k,l} / (2j+2l+1) = [i=k] / (4i+1),
  c_{i,j} = (-1)^{i-j} 2^{-2i} C(2i, i-j) C(2i+2j, 2i),
verified in QQ for all i,k < J (this is the Lean-side statement of Legendre
orthogonality after the box integral is discharged), the change-of-basis
matrix A (w^{2j} = sum_i A_{ji} L_i) and the reconstruction
  sum_i A_{ji} A_{ki} Ghat_i  vs  2 a^{2j+2k+1}/(2j+2k+1),
and a rigorous arb gate on int_{-a}^{a} L_i L_k dw for small (i,k).

The pencil is rebuilt with the construction of 259_ball_certificate_multi.sage
(imported as a module; its module-level helpers used verbatim, its nested
pole-coefficient / spherical-Bessel / Clenshaw-Curtis formulas mirrored).

Usage: sage -python 299_legendre_block_margin.sage [x1num x1den T J prec N]
Receipt: _out/299_legendre_block_margin.json
"""
import json, os, sys, time
import importlib.util, importlib.machinery
import numpy as np
import mpmath as mp
from sage.all import (ComplexBallField, RealBallField, factorial, binomial, QQ, ZZ)

HERE = os.path.dirname(os.path.abspath(__file__))
os.makedirs(os.path.join(HERE, "_out"), exist_ok=True)
OUT = os.path.join(HERE, "_out", "299_legendre_block_margin.json")
out = json.load(open(OUT)) if os.path.exists(OUT) else {"runs": []}


def save():
    with open(OUT, "w") as f:
        json.dump(out, f, indent=1, default=str)


_loader = importlib.machinery.SourceFileLoader(
    "cert259", os.path.join(HERE, "259_ball_certificate_multi.sage"))
_spec = importlib.util.spec_from_loader("cert259", _loader)
c259 = importlib.util.module_from_spec(_spec)
_loader.exec_module(c259)


# ---------------------------------------------------------------- exact side

def leg_even_coeff(i, j):
    """c_{i,j} in QQ: P_{2i}(s) = sum_{j<=i} c_{i,j} s^{2j}."""
    return QQ((-1) ** (i - j)) / QQ(2) ** (2 * i) * QQ(binomial(2 * i, i - j)) \
        * QQ(binomial(2 * i + 2 * j, 2 * i))


def int_monomial_legendre(j, i):
    """int_{-1}^{1} s^{2j} P_{2i}(s) ds in QQ (0 for j < i)."""
    if j < i:
        return QQ(0)
    return QQ(2) ** (2 * i + 1) * QQ(factorial(2 * j)) * QQ(factorial(i + j)) \
        / (QQ(factorial(j - i)) * QQ(factorial(2 * i + 2 * j + 1)))


def rational_orthogonality(J):
    """max |sum_{j,l} c_{i,j} c_{k,l}/(2j+2l+1) - [i=k]/(4i+1)| over i,k < J, in QQ."""
    c = [[leg_even_coeff(i, j) for j in range(i + 1)] for i in range(J)]
    worst = QQ(0)
    fails = []
    for i in range(J):
        for k in range(i, J):
            s = QQ(0)
            for j in range(i + 1):
                for l in range(k + 1):
                    s += c[i][j] * c[k][l] / QQ(2 * j + 2 * l + 1)
            tgt = QQ(1) / QQ(4 * i + 1) if i == k else QQ(0)
            d = abs(s - tgt)
            if d != 0:
                fails.append((int(i), int(k), str(s), str(tgt)))
            worst = max(worst, d)
    return worst, fails


def legendre_coeff_check(J):
    """c_{i,j} against the three-term recurrence for P_{2i}, coefficient by coefficient."""
    R = QQ['s']
    s = R.gen()
    p = [R(1), s]
    for n in range(1, 2 * J):
        p.append(((2 * n + 1) * s * p[n] - n * p[n - 1]) / (n + 1))
    worst = QQ(0)
    for i in range(J):
        poly = p[2 * i]
        for j in range(i + 1):
            worst = max(worst, abs(QQ(poly[2 * j]) - leg_even_coeff(i, j)))
        for m in range(2 * i + 1):
            if m % 2 == 1:
                worst = max(worst, abs(QQ(poly[m])))
    return worst


# ---------------------------------------------------------------- ball pencil

def build_pencil(x1_num, x1_den, T_int, J, PREC, N):
    """Legendre-basis (P, B, Ghat, mu) at level x1 -- 259's construction, matrices kept."""
    t0 = time.time()
    CBF = ComplexBallField(PREC)
    RBF = RealBallField(PREC)
    I = CBF(0, 1)
    PI = RBF.pi()
    LOGPI = PI.log()
    rho = RBF(3) / 2
    x1 = RBF(x1_num) / x1_den
    a = x1.log() / 2
    T = RBF(T_int)
    ns = []
    for n in range(2, int(x1_num // x1_den) + 1):
        p = c259.prime_power(n)
        if p is not None:
            ns.append((n, RBF(p).log() / RBF(n).sqrt()))
    S = sum(w for _, w in ns)
    kT = (CBF(RBF(1) / 4, T / 2).psi()).real() - LOGPI
    mu = kT - 2 * S
    rep = dict(x1=f"{x1_num}/{x1_den}", T=T_int, J=J, prec=PREC, N=N,
               teeth=[int(n) for n, _ in ns], a=str(a), mu=str(mu), S=str(S), k_T=str(kT))

    nodes, weights = c259.cc_nodes_weights(RBF, N)
    okcc, worst = c259.validate_cc(RBF, nodes, weights, N)
    rep["cc_gate_pass"] = bool(okcc)
    rep["cc_gate_worst_abs_dev"] = float(worst)

    def pole_coeff(j, K=80):
        half_a = a / 2
        tot = RBF(0)
        last = RBF(0)
        for k in range(j, j + K):
            term = half_a ** (2 * k) * RBF(factorial(k + j)) / (
                RBF(factorial(k - j)) * RBF(factorial(2 * k + 2 * j + 1)))
            tot += term
            last = term
        r = (half_a * half_a) / 4
        tail = last * r / (1 - r)
        return a * RBF(2) ** (2 * j + 1) * (tot + RBF(0).add_error(tail.upper()))

    P = [pole_coeff(j) for j in range(J)]
    rep["P_max_radius"] = max(float(P[j].rad()) for j in range(J))

    quarter = CBF(RBF(1) / 4)
    logs = [(CBF(RBF(n).log()), CBF(w)) for n, w in ns]

    def F(t):
        return ((quarter + I * t / 2).psi() + (quarter - I * t / 2).psi()) / 2 - CBF(LOGPI)

    def mtilde(t):
        d = CBF(0)
        for ln, w in logs:
            d += w * (t * ln).cos()
        return F(t) - 2 * d - CBF(mu)

    PB_PREC = PREC + int(1.5 * float((a * T).upper())) + 64
    CBFh = ComplexBallField(PB_PREC)
    RBFh = RealBallField(PB_PREC)
    nus = [CBFh(RBFh(2 * j) + RBFh(1) / 2) for j in range(J)]
    two_a = 2 * a

    def phat_vec(t):
        zh = RBFh(a) * RBFh(t)
        zc = CBFh(zh)
        pref = (CBFh.pi() / (2 * zc)).sqrt()
        sz, cz = zh.sin(), zh.cos()
        jr = [sz / zh, sz / (zh * zh) - cz / zh]
        for n in range(1, 2 * J):
            jr.append((2 * n + 1) / zh * jr[n] - jr[n - 1])
        res = []
        for j in range(J):
            va = (pref * zc.bessel_J(nus[j])).real()
            vr = jr[2 * j]
            v = RBF(vr) if float(vr.rad()) < float(va.rad()) else RBF(va)
            res.append(two_a * v if j % 2 == 0 else -two_a * v)
        return res

    npieces = int((T_int + 1) // 2)
    h = T / npieces
    half = h / 2
    bmin = (rho - 1 / rho) / 2
    bmaj = (rho + 1 / rho) / 2
    errconst = RBF(64) / 15 * rho ** (-N) / (rho * rho - 1)
    B = [[RBF(0) for _ in range(J)] for _ in range(J)]
    Mm_max_up = 0.0
    piece_errs = []
    for p in range(npieces):
        mid = h * p + half
        mbox_up = c259.sup_abs_on_box(CBF, RBF, mtilde, mid - half * bmaj,
                                      mid + half * bmaj, half * bmin, 24, 4)
        mreal_up = c259.sup_abs_on_box(CBF, RBF, mtilde, mid - half, mid + half, RBF(0), 24, 1)
        if mbox_up != mbox_up or mreal_up != mreal_up:
            rep["status"] = "box bound NaN on piece %d" % p
            return rep, None
        Mm_max_up = max(Mm_max_up, mreal_up)
        phbound = 2 * a * (a * half * bmin).cosh()
        Mpiece = RBF(mbox_up) * phbound * phbound
        err = (errconst * Mpiece * half / PI).upper()
        piece_errs.append(float(err))
        for k in range(N + 1):
            tk = mid + half * nodes[k]
            wk = weights[k] * half
            if tk.contains_zero():
                slack = (2 * a * a * RBF(tk.rad())).upper()
                ph = [(2 * a if j == 0 else RBF(0)).add_error(slack) for j in range(J)]
            else:
                ph = phat_vec(tk)
            mt = mtilde(CBF(tk)).real()
            wm = wk * mt / PI
            for i in range(J):
                wmi = wm * ph[i]
                for j in range(i, J):
                    B[i][j] += wmi * ph[j]
        for i in range(J):
            for j in range(i, J):
                B[i][j] = B[i][j].add_error(err)
    for i in range(J):
        for j in range(i + 1, J):
            B[j][i] = B[i][j]

    Ghat = [2 * a / (4 * j + 1) for j in range(J)]
    Mhat = [[2 * P[i] * P[j] + B[i][j] + (mu * Ghat[i] if i == j else RBF(0))
             for j in range(J)] for i in range(J)]
    rep["mtilde_max_upper_on_[0,T]"] = Mm_max_up
    rep["piece_error_bound_max"] = max(piece_errs)
    rep["B_max_radius"] = max(float(B[i][j].rad()) for i in range(J) for j in range(J))
    rep["Mhat_max_radius"] = max(float(Mhat[i][j].rad()) for i in range(J) for j in range(J))
    rep["elapsed_pencil_s"] = time.time() - t0
    rep["status"] = "pencil built"
    return rep, dict(a=a, mu=mu, P=P, B=B, Ghat=Ghat, Mhat=Mhat, RBF=RBF, CBF=CBF)


# ---------------------------------------------------------------- linear algebra

def eigmin(M, J, dps):
    mp.mp.dps = dps
    A = mp.matrix(J, J)
    for i in range(J):
        for j in range(J):
            A[i, j] = mp.mpf(str(M[i][j])) if not isinstance(M[i][j], mp.mpf) else M[i][j]
    A = (A + A.T) * mp.mpf("0.5")
    E, _ = mp.eigsy(A)
    ev = sorted([E[k] for k in range(J)])
    return ev


def run(x1_num=299, x1_den=100, T_int=45, J=45, PREC=200, N=160,
        lam_num=2437, lam_den=10 ** 11, DPS=400):
    t0 = time.time()
    rep, pen = build_pencil(x1_num, x1_den, T_int, J, PREC, N)
    rep["lam"] = f"{lam_num}/{lam_den}"
    if pen is None:
        return rep

    mp.mp.dps = DPS
    a_mid = mp.mpf(str(pen["a"].mid()))
    lam = mp.mpf(lam_num) / mp.mpf(lam_den)

    # ---- Legendre basis
    Ghat = [mp.mpf(str(g.mid())) for g in pen["Ghat"]]
    Mhat = [[mp.mpf(str(pen["Mhat"][i][j].mid())) for j in range(J)] for i in range(J)]
    Dif = [[Mhat[i][j] - (lam * Ghat[i] if i == j else mp.mpf(0)) for j in range(J)]
           for i in range(J)]
    ev_leg = eigmin(Dif, J, 80)
    ev_Ghat = sorted(Ghat)
    Rt = [[Mhat[i][j] / mp.sqrt(Ghat[i] * Ghat[j]) for j in range(J)] for i in range(J)]
    ev_Rt = eigmin(Rt, J, 80)

    rep["legendre"] = dict(
        Ghat_first=[mp.nstr(g, 20) for g in Ghat[:3]],
        Ghat_last=mp.nstr(Ghat[-1], 20),
        Ghat_min=mp.nstr(ev_Ghat[0], 20), Ghat_max=mp.nstr(ev_Ghat[-1], 20),
        Ghat_cond=float(ev_Ghat[-1] / ev_Ghat[0]),
        lam_min_M_minus_lamG=float(ev_leg[0]),
        eig_M_minus_lamG_first=[float(e) for e in ev_leg[:4]],
        lam_min_normalized_pencil=float(ev_Rt[0]),
        normalized_margin=float(ev_Rt[0] - lam),
        eps_required=float(ev_leg[0] / J),
        eps_required_normalized=float((ev_Rt[0] - lam) / J),
        digits_required=float(-mp.log(abs(ev_leg[0] / J), 10)))

    # ---- monomial basis, closed form
    mp.mp.dps = DPS
    G = [[2 * a_mid ** (2 * j + 2 * k + 1) / mp.mpf(2 * j + 2 * k + 1) for k in range(J)]
         for j in range(J)]
    ev_G = eigmin(G, J, DPS)

    # A_{ji} : w^{2j} = sum_i A_{ji} L_i
    A = [[mp.mpf(0) for _ in range(J)] for _ in range(J)]
    for j in range(J):
        for i in range(j + 1):
            q = int_monomial_legendre(j, i)
            A[j][i] = a_mid ** (2 * j) * mp.mpf(4 * i + 1) / 2 * \
                (mp.mpf(int(q.numerator())) / mp.mpf(int(q.denominator())))

    # reconstruction of the monomial Gram from the Legendre data
    worst_rel = mp.mpf(0)
    for j in range(J):
        for k in range(J):
            s = mp.mpf(0)
            for i in range(min(j, k) + 1):
                s += A[j][i] * A[k][i] * Ghat[i]
            worst_rel = max(worst_rel, abs(s - G[j][k]) / abs(G[j][k]))
    rep["gram_reconstruction_max_rel_dev"] = float(worst_rel)

    # M_mono = A Mhat A^T, G_mono = A Ghat A^T (= G, up to the deviation above)
    AM = [[sum(A[j][i] * Mhat[i][l] for i in range(j + 1)) for l in range(J)] for j in range(J)]
    Mmono = [[sum(AM[j][l] * A[k][l] for l in range(k + 1)) for k in range(J)] for j in range(J)]
    Dmono = [[Mmono[j][k] - lam * G[j][k] for k in range(J)] for j in range(J)]
    ev_mono = eigmin(Dmono, J, DPS)

    rep["monomial"] = dict(
        G_min=mp.nstr(ev_G[0], 12), G_max=mp.nstr(ev_G[-1], 12),
        G_cond=mp.nstr(ev_G[-1] / ev_G[0], 12),
        lam_min_M_minus_lamG=mp.nstr(ev_mono[0], 12),
        eig_M_minus_lamG_first=[mp.nstr(e, 8) for e in ev_mono[:4]],
        eps_required=mp.nstr(ev_mono[0] / J, 12),
        digits_required=float(-mp.log(abs(ev_mono[0] / J), 10)),
        eps_required_from_gram_alone=mp.nstr(ev_G[0] * lam / J, 12))

    # ---- margin against the arb radius 259 achieves
    r_arb = rep["Mhat_max_radius"]
    rep["margin"] = dict(
        arb_entry_radius=r_arb,
        eps_required_legendre=rep["legendre"]["eps_required"],
        ratio_legendre=float(rep["legendre"]["eps_required"] / r_arb),
        eps_required_monomial=mp.nstr(ev_mono[0] / J, 12),
        ratio_monomial=mp.nstr((ev_mono[0] / J) / mp.mpf(r_arb), 12),
        basis_digit_saving=float(rep["monomial"]["digits_required"]
                                 - rep["legendre"]["digits_required"]))

    # ---- exact rational gates
    t1 = time.time()
    worst_orth, fails = rational_orthogonality(J)
    rep["rational_orthogonality_max_abs_dev"] = str(worst_orth)
    rep["rational_orthogonality_failures"] = fails[:8]
    rep["rational_orthogonality_pairs"] = int(J * (J + 1) // 2)
    rep["legendre_coeff_vs_recurrence_max_abs_dev"] = str(legendre_coeff_check(J))
    rep["elapsed_rational_s"] = time.time() - t1

    # ---- rigorous arb gate on the box integral
    CBF, RBF = pen["CBF"], pen["RBF"]
    aB = pen["a"]
    gate = []
    for (i, k) in [(0, 0), (1, 1), (2, 2), (0, 1), (0, 2), (1, 3), (5, 5), (5, 6)]:
        val = aB * CBF.integral(
            lambda s, an, i=i, k=k: c259.legendre_all(s, 2 * max(i, k))[2 * i]
            * c259.legendre_all(s, 2 * max(i, k))[2 * k], -1, 1).real()
        tgt = 2 * aB / (4 * i + 1) if i == k else RBF(0)
        gate.append(dict(i=int(i), k=int(k), integral=str(val), target=str(tgt),
                         consistent=bool((val - tgt).contains_zero())))
    rep["box_integral_gate"] = gate

    rep["elapsed_s"] = time.time() - t0
    return rep


if __name__ == "__main__":
    args = sys.argv[1:]
    if len(args) >= 6:
        r = run(int(args[0]), int(args[1]), int(args[2]), int(args[3]),
                int(args[4]), int(args[5]))
    else:
        r = run()
    out["runs"].append(r)
    save()
    print(json.dumps(r, indent=1, default=str), flush=True)
