"""
259_ball_certificate_multi.sage (2026-09-01)

Generalization of 258 to any level x1 (all prime-power teeth n <= x1):
  weilForm(x1,g) >= R(g) := 2 M0^2 + mu ||g||^2 + (1/pi) int_0^T ghat^2 (m - mu),
  m(t) = k(t) - 2 sum_{n<=x1} Lambda(n)/sqrt(n) cos(t log n),  mu = k(T) - 2 S.
Even Legendre basis on [-a,a], a = log(x1)/2; Clenshaw-Curtis (N+1 nodes) on
pieces of length 2 with Trefethen's ellipse bound (rho = 3/2); arb balls at
`prec` bits; block positivity by congruence with float (or 60-digit mpmath)
eigenvectors + Gershgorin; tail by Rodrigues bounds; 2x2 Schur.
Usage: sage -python 259_ball_certificate_multi.sage x1num x1den T J prec N [mp_eig]
Receipt: appended to _out/259_ball_certificate_multi.json
"""
import json, os, sys, time
import numpy as np
import mpmath as mp
from sage.all import ComplexBallField, RealBallField, factorial, ZZ

os.makedirs("_out", exist_ok=True)
OUT = "_out/259_ball_certificate_multi.json"
if os.path.exists(OUT):
    out = json.load(open(OUT))
else:
    out = {"runs": []}


def save():
    with open(OUT, "w") as f:
        json.dump(out, f, indent=1, default=str)


def bs(b):
    return str(b)


def prime_power(n):
    """Return p if n = p^k (k >= 1), else None."""
    m, p = n, 2
    while p * p <= m:
        if m % p == 0:
            k = m
            while k % p == 0:
                k //= p
            return p if k == 1 else None
        p += 1
    return m if m >= 2 else None


def cc_nodes_weights(RBF, N):
    PI = RBF.pi()
    nodes = [(RBF(k) * PI / N).cos() for k in range(N + 1)]
    weights = []
    for k in range(N + 1):
        s = RBF(0)
        for j in range(1, N // 2 + 1):
            bj = RBF(1) if j == N // 2 else RBF(2)
            s += bj / RBF(4 * j * j - 1) * (RBF(2 * j * k) * PI / N).cos()
        ck = RBF(1) if (k == 0 or k == N) else RBF(2)
        weights.append(ck / N * (RBF(1) - s))
    return nodes, weights


def validate_cc(RBF, nodes, weights, N):
    ok = True
    worst = 0.0
    for m in range(N + 1):
        q = sum(w * (x ** m) for x, w in zip(nodes, weights))
        exact = RBF(2) / (m + 1) if m % 2 == 0 else RBF(0)
        if not (q - exact).contains_zero():
            ok = False
        worst = max(worst, float((q - exact).abs().upper()))
    return ok, worst


def legendre_all(s, nmax):
    p0, p1 = s.parent()(1), s
    vals = [p0, p1]
    for n in range(1, nmax):
        vals.append(((2 * n + 1) * s * vals[n] - n * vals[n - 1]) / (n + 1))
    return vals


def sup_abs_on_box(CBF, RBF, f, re_lo, re_hi, im_hw, nre, nim, depth=0):
    best = 0.0
    dre = (re_hi - re_lo) / nre
    dim = (2 * im_hw) / nim if nim > 1 else RBF(0)
    for i in range(nre):
        rlo = re_lo + dre * i
        rhi = rlo + dre
        rball = RBF((rlo + rhi) / 2).add_error(((rhi - rlo) / 2).upper())
        for k in range(nim):
            if nim > 1:
                ilo = -im_hw + dim * k
                iball = RBF((ilo + ilo + dim) / 2).add_error((dim / 2).upper())
            else:
                iball = RBF(0)
            fv = float(f(CBF(rball, iball)).abs().upper())
            if fv != fv or fv == float("inf"):
                if depth >= 5:
                    return float("nan")
                sub = sup_abs_on_box(CBF, RBF, f, rlo, rhi, dim / 2 if nim > 1 else RBF(0),
                                     4, 2 if nim > 1 else 1, depth + 1)
                if sub != sub:
                    return float("nan")
                best = max(best, sub)
            else:
                best = max(best, fv)
    return best


def certify(x1_num, x1_den, T_int, J, PREC, N, mp_eig=False):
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
    for n in range(2, -(-x1_num // x1_den)):  # QUICK TEST edge_free: teeth n < x1 only (A_g(log x1) = 0 on level-x1 windows)
        p = prime_power(n)
        if p is not None:
            ns.append((n, RBF(p).log() / RBF(n).sqrt()))
    S = sum(w for _, w in ns)
    kT = (CBF(RBF(1) / 4, T / 2).psi()).real() - LOGPI
    mu = kT - 2 * S
    rep = dict(x1=f"{x1_num}/{x1_den}", T=T_int, J=J, N=N, prec=PREC, mp_eig=mp_eig,
               teeth=[n for n, _ in ns], a=bs(a), mu=bs(mu), k_T=bs(kT), S=bs(S))
    if float(mu.lower()) <= 0:
        rep["status"] = "mu not positive; raise T"
        return rep

    nodes, weights = cc_nodes_weights(RBF, N)
    okcc, worst = validate_cc(RBF, nodes, weights, N)
    rep["cc_gate_pass"] = okcc
    rep["cc_gate_worst_abs_dev"] = worst
    if not okcc:
        rep["status"] = "CC weight validation failed"
        return rep

    # pole coefficients by the exact series
    #   P_j = a * 2^{2j+1} * sum_{k>=j} (a/2)^{2k} (k+j)! / ((k-j)! (2k+2j+1)!)
    # (int_{-1}^1 s^m P_n ds = 2^{n+1} m! ((m+n)/2)! / (((m-n)/2)! (m+n+1)!), m = 2k, n = 2j);
    # positive terms, ratio < (a/2)^2/4, tail bounded geometrically.
    def pole_coeff(j, K=80):
        half_a = a / 2
        tot = RBF(0)
        last = RBF(0)
        for k in range(j, j + K):
            term = half_a ** (2 * k) * RBF(factorial(k + j)) / (RBF(factorial(k - j)) * RBF(factorial(2 * k + 2 * j + 1)))
            tot += term
            last = term
        r = (half_a * half_a) / 4
        tail = last * r / (1 - r)
        return a * RBF(2) ** (2 * j + 1) * (tot + RBF(0).add_error(tail.upper()))
    P = [pole_coeff(j) for j in range(J)]
    # gate: series vs rigorous integration at j = 0..2
    pgate = []
    for j in range(min(3, J)):
        val = a * CBF.integral(lambda s, an, j=j: legendre_all(s, 2 * j)[2 * j] * (a * s / 2).cosh(), -1, 1).real()
        pgate.append(bool((val - P[j]).contains_zero()))
    rep["pole_gate_series_vs_integral"] = pgate
    rep["P_first"] = [bs(P[j]) for j in range(min(J, 3))]
    rep["P_max_radius"] = max(float(P[j].rad()) for j in range(J))
    rep["elapsed_pole_s"] = time.time() - t0

    quarter = CBF(RBF(1) / 4)
    logs = [(CBF(RBF(n).log()), CBF(w)) for n, w in ns]

    def F(t):
        return ((quarter + I * t / 2).psi() + (quarter - I * t / 2).psi()) / 2 - CBF(LOGPI)

    def mtilde(t):
        d = CBF(0)
        for ln, w in logs:
            d += w * (t * ln).cos()
        return F(t) - 2 * d - CBF(mu)

    # Bessel factors need extra precision: the 0F1 series cancels like e^{z}, z = a t <= a T.
    PB_PREC = PREC + int(1.5 * float((a * T).upper())) + 64
    CBFh = ComplexBallField(PB_PREC)
    RBFh = RealBallField(PB_PREC)
    rep["bessel_prec"] = PB_PREC
    nus = [CBFh(RBFh(2 * j) + RBFh(1) / 2) for j in range(J)]
    two_a = 2 * a

    def phat_vec(t):
        """P_hat_j(t) = 2a (-1)^j j_{2j}(a t). Two rigorous evaluations of the spherical
        Bessel functions, the tighter ball kept: (i) arb's J_{nu} (accurate for nu >~ z),
        (ii) the sin/cos recurrence j_{n+1} = (2n+1)/z j_n - j_{n-1} from j_0, j_1
        (accurate for n <~ z; its radius grows past that and is then discarded)."""
        zh = RBFh(a) * RBFh(t)
        zc = CBFh(zh)
        pref = (CBFh.pi() / (2 * zc)).sqrt()
        # recurrence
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

    tchk = RBF(73) / 10
    jchk = min(3, J - 1)
    direct = a * CBF.integral(lambda s, an: legendre_all(s, 2 * jchk)[2 * jchk] * (CBF(a * tchk) * s).cos(), -1, 1).real()
    viaJ = phat_vec(tchk)[jchk]
    rep["phat_gate"] = dict(direct=bs(direct), bessel=bs(viaJ),
                            consistent=bool((direct - viaJ).contains_zero()))

    npieces = int((T_int + 1) // 2)
    h = T / npieces
    half = h / 2
    bmin = (rho - 1 / rho) / 2
    bmaj = (rho + 1 / rho) / 2
    errconst = RBF(64) / 15 * rho ** (-N) / (rho * rho - 1)
    B = [[RBF(0) for _ in range(J)] for _ in range(J)]
    Mm_max_up = 0.0
    node_count = 0
    piece_errs = []
    for p in range(npieces):
        mid = h * p + half
        mbox_up = sup_abs_on_box(CBF, RBF, mtilde, mid - half * bmaj, mid + half * bmaj, half * bmin, 24, 4)
        mreal_up = sup_abs_on_box(CBF, RBF, mtilde, mid - half, mid + half, RBF(0), 24, 1)
        if mbox_up != mbox_up or mreal_up != mreal_up:
            rep["status"] = "box bound NaN on piece %d" % p
            return rep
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
            node_count += 1
        for i in range(J):
            for j in range(i, J):
                B[i][j] = B[i][j].add_error(err)
        if p % 10 == 0:
            print(f"piece {p}/{npieces} done, elapsed {time.time() - t0:.0f}s", flush=True)
    for i in range(J):
        for j in range(i + 1, J):
            B[j][i] = B[i][j]
    rep["nodes_evaluated"] = node_count
    rep["mtilde_max_upper_on_[0,T]"] = Mm_max_up
    rep["piece_error_bound_max"] = max(piece_errs)
    rep["B_max_radius"] = max(float(B[i][j].rad()) for i in range(J) for j in range(J))
    rep["elapsed_head_s"] = time.time() - t0

    G = [2 * a / (4 * j + 1) for j in range(J)]
    Gih = [1 / g.sqrt() for g in G]
    Rt = [[Gih[i] * (2 * P[i] * P[j] + B[i][j] + (mu * G[i] if i == j else RBF(0))) * Gih[j]
           for j in range(J)] for i in range(J)]
    mid_np = np.array([[float(Rt[i][j].mid()) for j in range(J)] for i in range(J)])
    mid_np = 0.5 * (mid_np + mid_np.T)
    ev, V = np.linalg.eigh(mid_np)
    rep["float_eigs_first"] = [float(e) for e in ev[:4]]
    lam_float = float(ev[0])
    if mp_eig or lam_float < 1e-9:
        mp.mp.dps = 60
        Mmp = mp.matrix(J, J)
        for i in range(J):
            for j in range(J):
                Mmp[i, j] = mp.mpf(str(Rt[i][j].mid()))
        E, Q = mp.eigsy(Mmp)
        idx = sorted(range(J), key=lambda k: E[k])
        lam_float = float(E[idx[0]])
        Vb = [[RBF(str(Q[i, idx[j]])) for j in range(J)] for i in range(J)]
        rep["mp_eig_used"] = True
        rep["mp_eigs_first"] = [float(E[idx[k]]) for k in range(4)]
    else:
        Vb = [[RBF(float(V[i, j])) for j in range(J)] for i in range(J)]
        rep["mp_eig_used"] = False
    VtV = [[sum(Vb[k][i] * Vb[k][j] for k in range(J)) for j in range(J)] for i in range(J)]
    dd = min(float((VtV[i][i] - sum(VtV[i][l].abs() for l in range(J) if l != i)).lower())
             for i in range(J))
    rep["VtV_diag_dominance_min"] = dd

    def gersh_min(lam):
        Mm = [[Rt[i][j] - (RBF(lam) if i == j else RBF(0)) for j in range(J)] for i in range(J)]
        MV = [[sum(Mm[i][k] * Vb[k][j] for k in range(J)) for j in range(J)] for i in range(J)]
        W = [[sum(Vb[k][i] * MV[k][j] for k in range(J)) for j in range(J)] for i in range(J)]
        worst = None
        for k in range(J):
            rad = sum(W[k][l].abs() for l in range(J) if l != k)
            low = float((W[k][k] - rad).lower())
            worst = low if worst is None else min(worst, low)
        return worst

    rep["lam_min_block_float"] = lam_float
    if lam_float <= 0:
        rep["lam_cert_block"] = 0.0
        rep["status"] = "R-form block floor not positive at this T (far-band loss exceeds margin); raise T"
        rep["elapsed_s"] = time.time() - t0
        return rep
    lam_try = lam_float * 0.98
    g = gersh_min(lam_try)
    tries = 0
    while g < 0 and lam_try > 0 and tries < 12:
        lam_try *= 0.8
        g = gersh_min(lam_try)
        tries += 1
    lam_cert = lam_try if (g >= 0 and dd > 0) else 0.0
    rep["lam_cert_block"] = lam_cert
    rep["gershgorin_min_at_lam_cert"] = g
    rep["elapsed_block_s"] = time.time() - t0

    def pbound(j):
        return 2 * a * (a / 4) ** (2 * j) * (a / 2).cosh() / RBF(factorial(2 * j))

    def qbound(j):
        return 2 * a * (a * T / 2) ** (2 * j) / RBF(factorial(2 * j))

    NT = 80
    Pt2 = sum(pbound(j) ** 2 * (4 * j + 1) / (2 * a) for j in range(J, J + NT))
    Pt2 = Pt2 + pbound(J + NT) ** 2 * (4 * (J + NT) + 1) / (2 * a) * 2
    Qt = sum(qbound(j) * (RBF(4 * j + 1) / (2 * a)).sqrt() for j in range(J, J + NT))
    Qt = Qt + qbound(J + NT) * (RBF(4 * (J + NT) + 1) / (2 * a)).sqrt() * 2
    Kfac = RBF(Mm_max_up) * T / PI
    Btt = Kfac * Qt * Qt
    PB = sum((P[j] * Gih[j]) ** 2 for j in range(J)).sqrt()
    BBt = Kfac * 2 * a * (sum(RBF(4 * i + 1) / (2 * a) for i in range(J))).sqrt() * Qt
    delta_t = 2 * Pt2 + Btt
    C = 2 * PB * Pt2.sqrt() + BBt
    lhs = RBF(lam_cert) * (mu - delta_t)
    rhs = C * C
    certified = bool(lam_cert > 0 and float((mu - delta_t).lower()) > 0
                     and float(lhs.lower()) > float(rhs.upper()))
    rep.update(dict(tail_Pt2=bs(Pt2), tail_Btt=bs(Btt), coupling_C=bs(C), delta_t=bs(delta_t),
                    schur_lhs=bs(lhs), schur_rhs=bs(rhs), certified=certified,
                    elapsed_s=time.time() - t0))
    rep["status"] = "CERTIFIED" if certified else "NOT certified"
    return rep


if __name__ == "__main__":
    args = sys.argv[1:]
    num, den, T, J, PREC, N = int(args[0]), int(args[1]), int(args[2]), int(args[3]), int(args[4]), int(args[5])
    mp_eig = (len(args) > 6 and args[6] == "1")
    r = certify(num, den, T, J, PREC, N, mp_eig=mp_eig)
    out["runs"].append(r)
    save()
    print(json.dumps(r, indent=1, default=str), flush=True)
