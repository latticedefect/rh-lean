"""
258_ball_certificate.sage (2026-09-01)

Rigorous (arb ball arithmetic) certificate of Stability at level x1 < 3,
all windows, via the tau-split form of 257:
  weilForm(x1,g) >= R(g) := 2 M0^2 + mu ||g||^2 + (1/pi) int_0^T ghat^2 (m - mu),
  mu = k(T) - 2 S,  S = sum_{n<=x1} Lambda(n)/sqrt(n) = log(2)/sqrt(2),
in the even Legendre basis P_{2j}(w/a), a = log(x1)/2, Gram G_jj = 2a/(4j+1):
  R~ = G^{-1/2} (mu G + 2 P P^T + B) G^{-1/2},
  P_j = a int_{-1}^1 P_{2j}(s) cosh(a s/2) ds        (rigorous acb_calc integral),
  B_ij = (1/pi) int_0^T mtilde(t) Phat_i(t) Phat_j(t) dt,
  mtilde(t) = F(t) - 2 (log2/sqrt2) cos(t log 2) - mu,
  F(t) = (psi(1/4 + i t/2) + psi(1/4 - i t/2))/2 - log(pi)   (holomorphic, = k on R),
  Phat_j(t) = 2 a (-1)^j j_{2j}(a t),  j_n(z) = sqrt(pi/(2z)) J_{n+1/2}(z).
Clenshaw-Curtis (N+1 nodes) on pieces of [0,T]; weights validated by exact
integration of s^m (m <= N); error per piece <= (64/15) M rho^{-N}/(rho^2-1)
(Trefethen), rho = 1.5, M from ball evaluation on the Bernstein-ellipse box.
Block positivity: float eigenvectors V, congruence V^T (R~ - lam I) V,
Gershgorin in balls.  Tail (j >= J): |P_j| <= 2a (a/4)^{2j} cosh(a/2)/(2j)!,
|Phat_j(t)| <= 2a (a t/2)^{2j}/(2j)!.  2x2 Schur: lam (mu - delta_t) > ||C||^2.
Receipt: _out/258_ball_certificate.json
"""
import json, os, sys, time
import numpy as np
from sage.all import ComplexBallField, RealBallField, factorial

os.makedirs("_out", exist_ok=True)
OUT = "_out/258_ball_certificate.json"
out = {"runs": []}


def save():
    with open(OUT, "w") as f:
        json.dump(out, f, indent=1, default=str)


PREC = 200
CBF = ComplexBallField(PREC)
RBF = RealBallField(PREC)
I = CBF(0, 1)
PI = RBF.pi()
LOGPI = PI.log()
LOG2 = RBF(2).log()
SQ2 = RBF(2).sqrt()


def bs(b):
    return str(b)


# ---------- Clenshaw-Curtis nodes/weights in balls, validated ----------

def cc_nodes_weights(N):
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


def validate_cc(nodes, weights, N):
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


def sup_abs_on_box(f, re_lo, re_hi, im_hw, nre, nim, depth=0):
    """Rigorous upper bound of |f| on [re_lo,re_hi] x [-im_hw, im_hw] by subdivision."""
    best = 0.0
    dre = (re_hi - re_lo) / nre
    dim = (2 * im_hw) / nim if nim > 1 else RBF(0)
    for i in range(nre):
        rlo = re_lo + dre * i
        rhi = rlo + dre
        rmid = (rlo + rhi) / 2
        rball = RBF(rmid).add_error(((rhi - rlo) / 2).upper())
        for k in range(nim):
            if nim > 1:
                ilo = -im_hw + dim * k
                iball = RBF((ilo + ilo + dim) / 2).add_error((dim / 2).upper())
            else:
                iball = RBF(0)
            v = f(CBF(rball, iball)).abs().upper()
            fv = float(v)
            if fv != fv or fv == float("inf"):
                if depth >= 4:
                    return float("nan")
                sub = sup_abs_on_box(f, rlo, rhi, dim / 2 if nim > 1 else RBF(0), 4, 2 if nim > 1 else 1, depth + 1)
                if sub != sub:
                    return float("nan")
                best = max(best, sub)
            else:
                best = max(best, fv)
    return best


def certify(x1_num, x1_den, T_int, J, N=100, npieces=23):
    t0 = time.time()
    rho = RBF(3) / 2
    x1 = RBF(x1_num) / x1_den
    a = x1.log() / 2
    T = RBF(T_int)
    S = LOG2 / SQ2
    kT = (CBF(RBF(1) / 4, T / 2).psi()).real() - LOGPI
    mu = kT - 2 * S
    rep = dict(x1=f"{x1_num}/{x1_den}", T=T_int, J=J, N=N, npieces=npieces, prec=PREC,
               a=bs(a), mu=bs(mu), k_T=bs(kT), S=bs(S))

    nodes, weights = cc_nodes_weights(N)
    okcc, worst = validate_cc(nodes, weights, N)
    rep["cc_gate_pass"] = okcc
    rep["cc_gate_worst_abs_dev"] = worst
    if not okcc:
        rep["status"] = "CC weight validation failed"
        return rep

    # pole vector, rigorous integration
    P = []
    for j in range(J):
        val = CBF.integral(lambda s, an, j=j: legendre_all(s, 2 * j)[2 * j] * (a * s / 2).cosh(), -1, 1)
        P.append(a * val.real())
    rep["P_first"] = [bs(P[j]) for j in range(min(J, 4))]
    rep["elapsed_pole_s"] = time.time() - t0

    quarter = CBF(RBF(1) / 4)

    def F(t):
        return ((quarter + I * t / 2).psi() + (quarter - I * t / 2).psi()) / 2 - CBF(LOGPI)

    def mtilde(t):
        return F(t) - 2 * CBF(S) * (t * CBF(LOG2)).cos() - CBF(mu)

    def phat_vec(t):
        zc = CBF(a * t)
        pref = (CBF(PI) / (2 * zc)).sqrt()
        res = []
        for j in range(J):
            v = (pref * zc.bessel_J(CBF(RBF(2 * j) + RBF(1) / 2))).real()
            res.append(2 * a * v if j % 2 == 0 else -2 * a * v)
        return res

    # gate on Phat vs direct rigorous integral
    tchk = RBF(73) / 10
    jchk = 3
    direct = a * CBF.integral(lambda s, an: legendre_all(s, 2 * jchk)[2 * jchk] * (CBF(a * tchk) * s).cos(), -1, 1).real()
    viaJ = phat_vec(tchk)[jchk]
    rep["phat_gate"] = dict(direct=bs(direct), bessel=bs(viaJ),
                            consistent=bool((direct - viaJ).contains_zero()))

    # head block by CC on pieces
    B = [[RBF(0) for _ in range(J)] for _ in range(J)]
    h = T / npieces
    bmin = (rho - 1 / rho) / 2
    errconst = RBF(64) / 15 * rho ** (-N) / (rho * rho - 1)
    Mm_max_up = 0.0
    node_count = 0
    piece_errs = []
    for p in range(npieces):
        tlo = h * p
        mid = tlo + h / 2
        half = h / 2
        bmaj = (rho + 1 / rho) / 2
        mbox_up = sup_abs_on_box(mtilde, mid - half * bmaj, mid + half * bmaj, half * bmin, 24, 4)
        mreal_up = sup_abs_on_box(mtilde, mid - half, mid + half, RBF(0), 24, 1)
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
    for i in range(J):
        for j in range(i + 1, J):
            B[j][i] = B[i][j]
    rep["nodes_evaluated"] = node_count
    rep["mtilde_max_upper_on_[0,T]"] = Mm_max_up
    rep["piece_error_bound_max"] = max(piece_errs)
    rep["B_00"] = bs(B[0][0])
    rep["B_max_radius"] = max(float(B[i][j].rad()) for i in range(J) for j in range(J))
    rep["elapsed_head_s"] = time.time() - t0

    # normalized block
    G = [2 * a / (4 * j + 1) for j in range(J)]
    Gih = [1 / g.sqrt() for g in G]
    Rt = [[Gih[i] * (2 * P[i] * P[j] + B[i][j] + (mu * G[i] if i == j else RBF(0))) * Gih[j]
           for j in range(J)] for i in range(J)]
    mid_np = np.array([[float(Rt[i][j].mid()) for j in range(J)] for i in range(J)])
    mid_np = 0.5 * (mid_np + mid_np.T)
    ev, V = np.linalg.eigh(mid_np)
    rep["float_eigs_first"] = [float(e) for e in ev[:4]]
    Vb = [[RBF(float(V[i, j])) for j in range(J)] for i in range(J)]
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

    lam_try = float(ev[0]) * 0.98
    g = gersh_min(lam_try)
    tries = 0
    while g < 0 and lam_try > 0 and tries < 30:
        lam_try *= 0.9
        g = gersh_min(lam_try)
        tries += 1
    lam_cert = lam_try if (g >= 0 and dd > 0) else 0.0
    rep["lam_cert_block"] = lam_cert
    rep["gershgorin_min_at_lam_cert"] = g

    # tail bounds
    def pbound(j):
        return 2 * a * (a / 4) ** (2 * j) * (a / 2).cosh() / RBF(factorial(2 * j))

    def qbound(j):
        return 2 * a * (a * T / 2) ** (2 * j) / RBF(factorial(2 * j))

    NT = 60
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
    rep.update(dict(tail_Pt2=bs(Pt2), tail_Btt=bs(Btt), coupling_C=bs(C),
                    delta_t=bs(delta_t), schur_lhs=bs(lhs), schur_rhs=bs(rhs),
                    certified=certified, elapsed_s=time.time() - t0))
    rep["status"] = "CERTIFIED" if certified else "NOT certified"
    return rep


if __name__ == "__main__":
    for (num, den, T, J, N) in [(24, 10, 45, 24, 160), (29, 10, 45, 32, 160), (299, 100, 45, 32, 160)]:
        r = certify(num, den, T, J, N=N)
        out["runs"].append(r)
        save()
        print(json.dumps(r, indent=1, default=str))
        sys.stdout.flush()
