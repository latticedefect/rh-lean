"""
284_phi_twist_leeyang_family.sage (2026-09-03) -- the phi-twist family of Ising ferromagnets
built from the Brandt module's prime-indexed couplings, the golden block ker(B2^2+B2-I), and
the Fricke permutation W = hecke_matrix(p,p), scored against what LeeYangBridge.lean:190
(`LeeYangRepresentation`) needs: c_k*isingZ(n_k,J_k,beta_k, e^{i s_k t}) -> Xi(t) = xi(1/2+it)
locally uniformly. isingZ (NSpinFull.lean:87) = Sum_S z^|S| exp(-2*beta*cut_J(S)), cut_J(S) =
Sum_{i in S} Sum_{j not in S} J_ij. Family A..G3 per the 2026-09-03hh registration (proof.md).

Two coefficient pipelines:
  - EXACT (60-digit mpmath): only for member A (J = (B2+B2^T)/6, denominator exactly 6) and
    member E (temperature mixtures of A's own exact coefficients -- a linear combination of
    exact numbers stays exact). Uses the integer histogram method of script 283
    (N[m][k] = #{S : |S|=m, D*cut(S)=k}) generalized from D=6 to any small integer D.
  - FLOAT (float64 cut -> promoted to 30-digit mpmath before polyroots): every other member
    (B, C, C', D, F, G1-G3), because most involve phi, sqrt(q), log(q) and are irrational by
    construction; a few (B w=1, D, C at lambda=1, G1, G2) ARE exactly rational but are still
    routed through the float pipeline for uniformity and time budget -- flagged explicitly in
    the report, per the instrument's "state which" requirement.

Usage: sage -python 284_phi_twist_leeyang_family.sage <stage:1|2|3>
"""
import json, os, sys, time, math
import numpy as np
from mpmath import (mp, mpf, mpc, exp as mexp, log as mlog, sqrt as msqrt,
                     gamma as mgamma, zeta as mzeta, zetazero, polyroots,
                     arg as marg, fabs as mfabs, pi as mpi)
from sage.all import (BrandtModule, matrix, RDF, QQ, ZZ, identity_matrix,
                       lcm as sage_lcm, gcd as sage_gcd)

HERE = os.path.dirname(os.path.abspath(__file__))
OUTDIR = os.path.join(HERE, "_out")
STAGE = int(sys.argv[1]) if len(sys.argv) > 1 else 1
T0 = time.time()
BUDGET_S = 1000.0  # soft per-stage budget (< 20 min); stop cleanly, flush what's done

PHI = (1.0 + 5.0 ** 0.5) / 2.0
BETAS12 = [0.05, 0.1, 0.2, 0.3, 0.5, 0.7, 1.0, 1.3, 1.7, 2.2, 3.0, 4.0]  # 283's grid
PRIMES13 = [2, 3, 5, 7, 11, 13]
PI_INDEX = {2: 1, 3: 2, 5: 3, 7: 4, 11: 5, 13: 6}
R_TARGETS = [1.7267, 0.7369, 2.156, 0.5398, 1.396]

GOLDEN_PRIMES_S2 = [23, 67, 107, 191, 199, 251]
CONTROL_PRIMES_S3 = [173, 179, 181]

STDOUT_LOG = []


def log(msg):
    print(msg, flush=True)
    STDOUT_LOG.append(msg)


def elapsed():
    return time.time() - T0


def budget_left():
    return BUDGET_S - elapsed()


JSONL_PATH = os.path.join(OUTDIR, "284_phi_twist_leeyang_family.stage%d.jsonl" % STAGE)
open(JSONL_PATH, "w").close()


def emit(row):
    with open(JSONL_PATH, "a") as fh:
        fh.write(json.dumps(row) + "\n")


# ============================================================
# Part 0: zeta zeros, Xi(t) grid (stage-independent, computed once)
# ============================================================
mp.dps = 20
GAMMA8 = [float(zetazero(k).imag) for k in range(1, 9)]
GAMMA3 = GAMMA8[2]
T_GRID = np.linspace(0.0, 2.0 * GAMMA3, 200)


def Xi_complex(t, dps=30):
    with mp.workdps(dps):
        s = mpc(mpf('0.5'), mpf(float(t)))
        val = mpf('0.5') * s * (s - 1) * mpi ** (-s / 2) * mgamma(s / 2) * mzeta(s)
        return complex(val)


log("computing Xi(t) grid (200 pts, mpmath 30 digits, t in [0, %.4f]) ..." % (2.0 * GAMMA3))
XI_GRID = np.array([Xi_complex(t) for t in T_GRID])
XI_RE = XI_GRID.real
XI_IM_MAX = float(np.max(np.abs(XI_GRID.imag)))
XI_AT_0 = Xi_complex(0.0)
XI_AT_G1 = Xi_complex(GAMMA8[0])
log("Xi(0) = %s (target 0.497120778...)" % XI_AT_0)
log("Xi(gamma1) = %s (target ~0)" % XI_AT_G1)
log("max |Im Xi(t)| on grid = %.3e (should be 0 -- Xi is real on the critical line)" % XI_IM_MAX)


# ============================================================
# Part 1: Brandt / golden block / Fricke helpers
# ============================================================
_hecke_cache = {}


def hecke_QQ(p, q):
    key = (p, q)
    if key not in _hecke_cache:
        _hecke_cache[key] = BrandtModule(p).hecke_matrix(q).change_ring(QQ)
    return _hecke_cache[key]


def to_float(Mqq):
    n = Mqq.nrows()
    return np.array(matrix(RDF, Mqq).numpy(), dtype=float)


def control_J_QQ(p):
    B2 = hecke_QQ(p, 2)
    return (B2 + B2.transpose()) / 6


def qq_denom_and_int(Mqq):
    """D = lcm of all entry denominators; returns (D, integer matrix D*M as numpy int64)."""
    n = Mqq.nrows()
    D = 1
    for i in range(n):
        for j in range(n):
            D = sage_lcm(D, Mqq[i, j].denominator())
    Mint = np.array([[int(Mqq[i, j] * D) for j in range(n)] for i in range(n)], dtype=np.int64)
    return int(D), Mint


def fricke_W(p):
    """Fricke involution at level p: Wz = hecke_matrix(p,p) (integer permutation matrix)."""
    Wqq = hecke_QQ(p, p)
    n = Wqq.nrows()
    Wz = np.array([[int(Wqq[i, j]) for j in range(n)] for i in range(n)], dtype=np.int64)
    return Wz, Wqq


def golden_block(p):
    """Exact integer basis of ker(B2^2+B2-I) via Sage QQ right_kernel; returns
    (n, dim, list-of-int-lists). Verifies (B2^2+B2-I)u = 0 exactly for each basis vector."""
    n = BrandtModule(p).dimension()
    B2 = hecke_QQ(p, 2)
    I = identity_matrix(QQ, n)
    K = (B2 * B2 + B2 - I).right_kernel()
    dim = K.dimension()
    vs = []
    for b in K.basis():
        den = sage_lcm([QQ(x).denominator() for x in b])
        vi = [int(QQ(x) * den) for x in b]
        nz = [x for x in vi if x != 0]
        g = sage_gcd(nz) if nz else 1
        g = int(g) if g != 0 else 1
        vs.append([int(x // g) for x in vi])
    # verify exactly
    ok = True
    M = B2 * B2 + B2 - I
    for v in vs:
        vv = matrix(QQ, n, 1, v)
        r = M * vv
        if any(r[i, 0] != 0 for i in range(n)):
            ok = False
    return n, dim, vs, ok


def fricke_golden_pairs(p, Wz, vs_int, n):
    """Find transpositions (i,j) of the Fricke permutation W such that e_i - e_j lies exactly
    in ker(B2^2+B2-I). This generalizes GoldenCycleWitness's {4,6},{7,8} pairing at 167 to any
    golden prime, and gives the C' bond set directly."""
    # extract permutation sigma from the 0/1 permutation matrix Wz: sigma[i] = j s.t. Wz[i,j]=1
    sigma = [int(np.argmax(Wz[i])) for i in range(n)]
    pairs = []
    seen = set()
    for i in range(n):
        j = sigma[i]
        if j != i and sigma[j] == i and i not in seen and j not in seen:
            seen.add(i); seen.add(j)
            pairs.append((min(i, j), max(i, j)))
    B2 = hecke_QQ(p, 2)
    I = identity_matrix(QQ, n)
    M = B2 * B2 + B2 - I
    golden_pairs = []
    for (i, j) in pairs:
        vlist = [QQ(0)] * n
        vlist[i] = QQ(1); vlist[j] = QQ(-1)
        v = matrix(QQ, n, 1, vlist)
        r = M * v
        if all(r[k, 0] == 0 for k in range(n)):
            golden_pairs.append((i, j))
    return golden_pairs, pairs


def orth_projector(u_list_float, n):
    """Orthogonal projector onto span(u_list) via Gram-Schmidt (float). Reduces exactly to
    (u1 u1^T + u2 u2^T)/2 at p=167 since u1=e4-e6, u2=e7-e8 are already orthogonal with
    ||u_i||^2 = 2."""
    Q = []
    for u in u_list_float:
        w = np.array(u, dtype=float).copy()
        for q in Q:
            w = w - np.dot(w, q) * q
        nrm = np.linalg.norm(w)
        if nrm > 1e-9:
            Q.append(w / nrm)
    P = np.zeros((n, n))
    for q in Q:
        P += np.outer(q, q)
    return P


# ============================================================
# Part 2: cut computation (exact-rational and float pipelines)
# ============================================================
def cut_hist_exact(Jint, D):
    """Jint = D*J (integer numpy n x n). Returns hist[m,k] = #{S: |S|=m, D*cut(S)=k}, K=max k."""
    n = Jint.shape[0]
    N = 1 << n
    idx = np.arange(N, dtype=np.int64)
    d = Jint.sum(axis=1)
    cut = np.zeros(N, dtype=np.int64)
    size = np.zeros(N, dtype=np.int32)
    bits_cache = np.empty((n, N), dtype=np.uint8)
    for i in range(n):
        bi = ((idx >> i) & 1).astype(np.uint8)
        bits_cache[i] = bi
        cut += bi.astype(np.int64) * int(d[i])
        size += bi
    for i in range(n):
        bi = bits_cache[i].astype(np.int64)
        for j in range(n):
            v = int(Jint[i, j])
            if v != 0:
                cut -= bi * bits_cache[j].astype(np.int64) * v
    K = int(cut.max())
    Kmin = int(cut.min())
    assert Kmin >= 0, "cut should be nonneg for nonneg J; got min=%d" % Kmin
    hist = np.bincount(size.astype(np.int64) * (K + 1) + cut, minlength=(n + 1) * (K + 1)).reshape(n + 1, K + 1)
    return hist, K


def coefs_exact_from_hist(hist, K, n, beta, D, dps=60):
    with mp.workdps(dps):
        q = mexp(mpf(-2) * mpf(beta) / mpf(D))
        qpow = [q ** k for k in range(K + 1)]
        coef = [sum(mpf(int(hist[m, k])) * qpow[k] for k in range(K + 1) if hist[m, k]) for m in range(n + 1)]
    return coef


def cut_and_size_float(J):
    """J: numpy float64 n x n (may have negative entries). Returns (cut[N] float64, size[N] int32)."""
    n = J.shape[0]
    N = 1 << n
    idx = np.arange(N, dtype=np.int64)
    d = J.sum(axis=1)
    cut = np.zeros(N, dtype=np.float64)
    size = np.zeros(N, dtype=np.int32)
    bits_cache = np.empty((n, N), dtype=np.uint8)
    for i in range(n):
        bi = ((idx >> i) & 1).astype(np.uint8)
        bits_cache[i] = bi
        cut += bi.astype(np.float64) * float(d[i])
        size += bi
    for i in range(n):
        bi = bits_cache[i].astype(np.float64)
        for j in range(n):
            v = float(J[i, j])
            if v != 0.0:
                cut -= bi * bits_cache[j].astype(np.float64) * v
    return cut, size


def coefs_float(cut, size, n, beta, dps=30):
    w = np.exp(-2.0 * beta * cut)
    c64 = np.bincount(size.astype(np.int64), weights=w, minlength=n + 1)
    with mp.workdps(dps):
        coef = [mpf(float(c64[m])) for m in range(n + 1)]
    return coef, c64


def zeros_on_circle(coef, dps, extraprec):
    with mp.workdps(dps):
        rts = polyroots(list(reversed(coef)), maxsteps=500, extraprec=extraprec)
        r = np.array([complex(x) for x in rts])
        ang = np.sort(np.array([float(mfabs(marg(x))) for x in rts]))
    return r, ang


# ============================================================
# Part 3: scoring
# ============================================================
def open_angles(ang):
    pos = [float(a) for a in ang if 1e-9 < a < np.pi - 1e-9]
    return sorted(set(np.round(pos, 10)))


def s3_fit(pos):
    k = min(len(pos), 5)
    if k < 1:
        return None, []
    th = np.array(pos[:k]); g = np.array(GAMMA8[:k])
    s = float((th @ g) / (g @ g))
    rel = [float(abs(th[m] / s - g[m]) / g[m]) for m in range(k)]
    return s, rel


def gap_ratios(pos, want=5):
    rs = []
    for i in range(want):
        if len(pos) >= i + 3 and (pos[i + 2] - pos[i + 1]) > 0:
            rs.append(float((pos[i + 1] - pos[i]) / (pos[i + 2] - pos[i + 1])))
        else:
            rs.append(None)
    return rs


def poly_eval_horner(coef, z):
    """coef ascending (c0..cn); z complex numpy array."""
    val = np.zeros_like(z, dtype=complex)
    for c in reversed(coef):
        val = val * z + c
    return val


def s4_score(coef_float, n, s3):
    """coef_float: real numpy array length n+1, c_m = c_{n-m}. Returns dict with S4 at s3 and
    best-s (41-pt scan of [0.5 s3, 2 s3]), both Linf and L2, plus max|Im R(t)|."""
    if s3 is None or s3 <= 0:
        return dict(s4_linf_at_s3=None, s4_l2_at_s3=None, best_s=None,
                    s4_linf_best=None, s4_l2_best=None, im_R_max=None)

    def R_and_fit(s):
        z = np.exp(1j * s * T_GRID)
        val = poly_eval_horner(list(coef_float), z)
        val = val * np.exp(-1j * n * s * T_GRID / 2.0)
        Rre = val.real
        im_max = float(np.max(np.abs(val.imag)))
        denom = float(np.dot(Rre, Rre))
        if denom <= 0:
            return None, None, None, im_max
        c = float(np.dot(Rre, XI_RE) / denom)
        resid = c * Rre - XI_RE
        maxXi = float(np.max(np.abs(XI_RE))) or 1.0
        linf = float(np.max(np.abs(resid)) / maxXi)
        l2 = float(np.sqrt(np.mean(resid ** 2)) / maxXi)
        return linf, l2, c, im_max

    linf3, l23, c3, im3 = R_and_fit(s3)
    s_scan = np.linspace(0.5 * s3, 2.0 * s3, 41)
    best = (None, None, None)
    im_max_all = im3 if im3 is not None else 0.0
    for s in s_scan:
        linf, l2, c, im_max = R_and_fit(float(s))
        if im_max is not None:
            im_max_all = max(im_max_all, im_max)
        if l2 is not None and (best[1] is None or l2 < best[1]):
            best = (float(s), l2, linf)
    return dict(s4_linf_at_s3=linf3, s4_l2_at_s3=l23,
                best_s=best[0], s4_linf_best=best[2], s4_l2_best=best[1],
                im_R_max=im_max_all)


def analyze_cell(member, level_p, n, params, beta, coef, dps, extraprec, coef_float_for_s4):
    r, ang = zeros_on_circle(coef, dps, extraprec)
    S1 = float(np.max(np.abs(np.abs(r) - 1.0)))
    pos = open_angles(ang)
    s3, rel = s3_fit(pos)
    maxrel3 = max(rel[:3]) if len(rel) >= 3 else None
    r15 = gap_ratios(pos, 5)
    s5 = None
    if s3 is not None and s3 > 0:
        s5 = int(sum(1 for a in pos if a / s3 <= 2.0 * GAMMA3))
    s4 = s4_score(coef_float_for_s4, n, s3)
    row = dict(
        member=member, p=int(level_p), n=int(n), params=params, beta=float(beta),
        n_roots=int(len(r)), S1=S1, n_angles_open=int(len(pos)),
        angles=[float(a) for a in pos[:8]],
        S2_r1=r15[0], S2_r2=r15[1], S2_r3=r15[2], S2_r4=r15[3], S2_r5=r15[4],
        S3_s=s3, S3_max_rel_err_first3=maxrel3, S3_rel_err_first=rel,
        S4_linf_at_s3=s4['s4_linf_at_s3'], S4_l2_at_s3=s4['s4_l2_at_s3'],
        S4_best_s=s4['best_s'], S4_linf_best=s4['s4_linf_best'], S4_l2_best=s4['s4_l2_best'],
        S4_im_R_max=s4['im_R_max'],
        S5_count=s5, S5_target=3,
        dps=int(dps), elapsed_s=float(elapsed()))
    return row


def bond_stats(J):
    n = J.shape[0]
    neg = int(np.sum(J < -1e-12))
    return dict(n_negative_bonds=neg, min_J=float(np.min(J)), max_J=float(np.max(J)),
                sum_abs_J=float(np.sum(np.abs(J))))


# ============================================================
# Part 4: member cell runners
# ============================================================
def run_exact_member(member, p, n, Jqq, betas, extra_params_fn):
    D, Jint = qq_denom_and_int(Jqq)
    hist, K = cut_hist_exact(Jint, D)
    Jfloat = np.array(Jint, dtype=float) / float(D)
    stats = bond_stats(Jfloat)
    rows = []
    for beta in betas:
        coef = coefs_exact_from_hist(hist, K, n, beta, D, dps=60)
        coef_f = [float(c) for c in coef]
        row = analyze_cell(member, p, n, extra_params_fn(beta), beta, coef, 60, 300, coef_f)
        row.update(stats)
        rows.append(row)
        emit(row)
    return rows, hist, K, D, Jfloat


def run_float_member(member, p, n, Jfloat, betas, extra_params_fn):
    cut, size = cut_and_size_float(Jfloat)
    stats = bond_stats(Jfloat)
    rows = []
    for beta in betas:
        coef, c64 = coefs_float(cut, size, n, beta, dps=30)
        row = analyze_cell(member, p, n, extra_params_fn(beta), beta, coef, 30, 150, c64)
        row.update(stats)
        rows.append(row)
        emit(row)
    return rows


# ============================================================
# Part 5: family builders
# ============================================================
def prep_level(p):
    """All shared structure for level p: n, control J (exact+float), Fricke W, golden block."""
    n = BrandtModule(p).dimension()
    Jqq = control_J_QQ(p)
    Jf = to_float(Jqq)
    Wz, Wqq = fricke_W(p)
    n2, dim, vs, ok = golden_block(p)
    assert n2 == n
    return dict(p=p, n=n, Jqq=Jqq, Jf=Jf, Wz=Wz, golden_dim=dim, golden_vs=vs, golden_ok=ok)


def member_A(lvl, betas):
    log("  [A] control at p=%d (exact, D=6, 60-digit)" % lvl['p'])
    rows, hist, K, D, Jf = run_exact_member('A', lvl['p'], lvl['n'], lvl['Jqq'], betas,
                                             lambda b: {})
    return rows, dict(hist=hist, K=K, D=D, Jf=Jf)


def member_B(lvl, betas_B):
    log("  [B] prime tower at p=%d" % lvl['p'])
    p = lvl['p']; n = lvl['n']
    Qs = [2, 3, 5, 7, 11, 13]
    weight_fns = {
        'w1': lambda q: 1.0,
        'w2_qhalf': lambda q: q ** -0.5,
        'w3_logq': lambda q: math.log(q) / math.sqrt(q),
        'w4_phi': lambda q: PHI ** (-PI_INDEX[q]),
    }
    out = []
    for Q in Qs:
        qs = [q for q in PRIMES13 if q <= Q and q != p]
        if not qs:
            continue
        base_terms = {}
        for q in qs:
            Bq = to_float(hecke_QQ(p, q))
            base_terms[q] = (Bq + Bq.T) / (2.0 * (q + 1.0))
        for wname, wfn in weight_fns.items():
            if budget_left() < 30:
                log("    budget: stopping member B at Q=%d %s" % (Q, wname)); return out
            Jw = np.zeros((n, n))
            for q in qs:
                Jw += wfn(q) * base_terms[q]
            rows = run_float_member('B', p, n, Jw, betas_B,
                                     lambda b, Q=Q, wname=wname, qs=qs: dict(Q=Q, weight=wname, qs=qs))
            out += rows
    return out


def member_C(lvl, betas_C, lam_set=None):
    log("  [C] golden twist at p=%d (dim=%d)" % (lvl['p'], lvl['golden_dim']))
    p = lvl['p']; n = lvl['n']; Jf = lvl['Jf']
    vs = lvl['golden_vs']
    if lvl['golden_dim'] == 0 or not vs:
        log("    no golden block at p=%d -- skipping C" % p)
        return []
    P = orth_projector(vs, n)
    maxJ = float(np.max(np.abs(Jf)))
    if lam_set is None:
        lam_set = [-PHI, -1.0 / PHI, -1.0 / PHI ** 2, 1.0 / PHI ** 2, 1.0 / PHI, 1.0, PHI]
    out = []
    for lam in lam_set:
        if budget_left() < 30:
            log("    budget: stopping member C at lam=%.4f" % lam); return out
        lam_eff = lam * maxJ
        J_lam = Jf + lam_eff * P
        rows = run_float_member('C', p, n, J_lam, betas_C,
                                 lambda b, lam=lam: dict(lam_raw=lam, lam_eff=float(lam * maxJ), maxJ=float(maxJ)))
        out += rows
    return out


def member_Cprime(lvl, betas_Cp, f_set=None):
    log("  [C'] Fricke-pair rescale at p=%d" % lvl['p'])
    p = lvl['p']; n = lvl['n']; Jf = lvl['Jf']
    golden_pairs, all_pairs = fricke_golden_pairs(p, lvl['Wz'], lvl['golden_vs'], n)
    if not golden_pairs:
        log("    no Fricke-golden pairs found at p=%d -- skipping C'" % p)
        return [], golden_pairs
    if f_set is None:
        f_set = [PHI, 1.0 / PHI, PHI ** 2, 1.0 / PHI ** 2]
    out = []
    for f in f_set:
        if budget_left() < 30:
            log("    budget: stopping member C' at f=%.4f" % f); return out, golden_pairs
        Jc = Jf.copy()
        for (i, j) in golden_pairs:
            Jc[i, j] *= f; Jc[j, i] *= f
        rows = run_float_member("C'", p, n, Jc, betas_Cp,
                                 lambda b, f=f: dict(f=float(f), pairs=golden_pairs))
        out += rows
    return out, golden_pairs


def member_D(lvl, betas_D):
    log("  [D] Fricke twist at p=%d" % lvl['p'])
    p = lvl['p']; n = lvl['n']; Jf = lvl['Jf']; W = lvl['Wz'].astype(float)
    # verify W^2 = I
    W2ok = bool(np.allclose(W @ W, np.eye(n)))
    Wsymok = bool(np.allclose(W, W.T))
    J_D1 = (Jf + W @ Jf @ W.T) / 2.0
    J_D2 = (Jf @ W + W.T @ Jf) / 2.0
    out = []
    for name, Jd in [('D1_WJW', J_D1), ('D2_JWWJ', J_D2)]:
        if budget_left() < 30:
            log("    budget: stopping member D at %s" % name); break
        rows = run_float_member('D', p, n, Jd, betas_D, lambda b, name=name: dict(variant=name))
        out += rows
    return out, W2ok, Wsymok


def member_E(lvl, a_set=None, mu_set=None, beta2_set=None):
    log("  [E] temperature mixtures at p=%d (built from A's exact coefficients)" % lvl['p'])
    p = lvl['p']; n = lvl['n']; Jqq = lvl['Jqq']
    D, Jint = qq_denom_and_int(Jqq)
    hist, K = cut_hist_exact(Jint, D)
    Jf = np.array(Jint, dtype=float) / float(D)
    stats = bond_stats(Jf)
    out = []
    if a_set is None:
        a_set = [0.25, 0.5, 1.0, 2.0]
    if mu_set is None:
        mu_set = [1.0 / PHI, 1.0, PHI]
    if beta2_set is None:
        beta2_set = [0.3, 1.0]

    coefs_grid = {b: coefs_exact_from_hist(hist, K, n, b, D, dps=60) for b in BETAS12}

    # Mellin mixture over the 12-beta grid
    for a in a_set:
        if budget_left() < 30:
            log("    budget: stopping E (Mellin) at a=%.3f" % a); break
        with mp.workdps(60):
            wraw = [mpf(b) ** (a - 1) * mexp(-mpf(b)) for b in BETAS12]
            wsum = sum(wraw)
            w = [x / wsum for x in wraw]
            coef_mix = [sum(w[k] * coefs_grid[BETAS12[k]][m] for k in range(len(BETAS12))) for m in range(n + 1)]
        coef_f = [float(c) for c in coef_mix]
        row = analyze_cell('E_mellin', p, n, dict(a=a, kind='mellin_mixture'), float('nan'), coef_mix, 60, 300, coef_f)
        row.update(stats)
        row['beta'] = None
        out.append(row); emit(row)

    # two-temperature mixture Z(z;beta) + mu*Z(z;phi*beta)
    for beta in beta2_set:
        beta2 = PHI * beta
        coef_b1 = coefs_grid.get(beta) or coefs_exact_from_hist(hist, K, n, beta, D, dps=60)
        coef_b2 = coefs_exact_from_hist(hist, K, n, beta2, D, dps=60)
        for mu in mu_set:
            if budget_left() < 30:
                log("    budget: stopping E (two-temp) at beta=%.2f mu=%.4f" % (beta, mu)); return out
            with mp.workdps(60):
                coef_mix = [coef_b1[m] + mpf(mu) * coef_b2[m] for m in range(n + 1)]
            coef_f = [float(c) for c in coef_mix]
            row = analyze_cell('E_twotemp', p, n, dict(beta1=beta, beta2=float(beta2), mu=mu),
                                beta, coef_mix, 60, 300, coef_f)
            row.update(stats)
            out.append(row); emit(row)
    return out


def member_F(lvl, betas_F, golden_pairs):
    log("  [F] golden Wick on temperature at p=%d" % lvl['p'])
    p = lvl['p']; n = lvl['n']; Jf = lvl['Jf']
    if not golden_pairs:
        log("    no Fricke-golden pairs at p=%d -- skipping F" % p)
        return []
    Jw = Jf.copy()
    for (i, j) in golden_pairs:
        Jw[i, j] /= PHI ** 2; Jw[j, i] /= PHI ** 2
    rows = run_float_member('F', p, n, Jw, betas_F, lambda b: dict(pairs=golden_pairs, rescale='1/phi^2'))
    return rows


def member_G(lvl, betas_G, golden_pairs):
    log("  [G1-G3] own-design members at p=%d" % lvl['p'])
    p = lvl['p']; n = lvl['n']; Jf = lvl['Jf']
    out = []
    if not golden_pairs:
        log("    no Fricke-golden pairs at p=%d -- skipping G1-G3" % p)
        return out
    # G1: golden-sign-flip (negate the two Fricke bonds)
    J_g1 = Jf.copy()
    for (i, j) in golden_pairs:
        J_g1[i, j] *= -1.0; J_g1[j, i] *= -1.0
    out += run_float_member('G1_signflip', p, n, J_g1, betas_G, lambda b: dict(pairs=golden_pairs))
    # G2: golden-bond deletion
    if budget_left() > 30:
        J_g2 = Jf.copy()
        for (i, j) in golden_pairs:
            J_g2[i, j] = 0.0; J_g2[j, i] = 0.0
        out += run_float_member('G2_delete', p, n, J_g2, betas_G, lambda b: dict(pairs=golden_pairs))
    # G3: golden-bond cold rescale (opposite of F: J *= phi^2 instead of /phi^2)
    if budget_left() > 30:
        J_g3 = Jf.copy()
        for (i, j) in golden_pairs:
            J_g3[i, j] *= PHI ** 2; J_g3[j, i] *= PHI ** 2
        out += run_float_member('G3_coldrescale', p, n, J_g3, betas_G, lambda b: dict(pairs=golden_pairs))
    return out


# ============================================================
# Part 6: stage runners
# ============================================================
def stage1():
    log("=" * 70)
    log("STAGE 1: p=167, all members A,B,C,C',D,E,F,G1-G3")
    log("PREDICTIONS registered BEFORE running (from 2026-09-03hh + this dispatch's G1-G3):")
    log("  P-284a: A at 167 reproduces 283's row (S1<1e-12, r1 in [0.55,1.13]).")
    log("  P-284b: some member of C/C'/F moves r1 outside [0.55,1.13] toward 1.73 with S1<1e-9.")
    log("  P-284c: E's mixtures put zeros OFF the circle for generic weights.")
    log("  P-284d: S4 for the best member is >= 0.1 at n=15.")
    log("  G1 (golden-sign-flip): negate J_46,J_64,J_78,J_87. PREDICT: Lee-Yang breaks (S1 grows,")
    log("      possibly >1e-3) because Ruelle/Asano's ferromagnetic (J>=0) hypothesis is violated")
    log("      on 2 of 105 edges, even though isingZ_diag_self_inversive only needs symmetry.")
    log("  G2 (golden-bond deletion): zero J_46,J_64,J_78,J_87. PREDICT: J stays nonneg, S1 stays")
    log("      ~0 (Lee-Yang survives), and r1 stays close to member A's own r1 (small perturbation,")
    log("      2 of 105 edges removed, connectivity elsewhere intact).")
    log("  G3 (golden-bond cold rescale, opposite of F): J_46,J_64,J_78,J_87 *= phi^2 (F used /phi^2).")
    log("      PREDICT: opposite trend from F -- if F moves r1 toward 1.7267, G3 moves it further")
    log("      away (toward 0), and vice versa; a complementary control pair with F.")
    log("=" * 70)
    p = 167
    lvl = prep_level(p)
    log("golden block at 167: dim=%d verified=%s vectors=%s" % (lvl['golden_dim'], lvl['golden_ok'], lvl['golden_vs']))
    golden_pairs, all_pairs = fricke_golden_pairs(p, lvl['Wz'], lvl['golden_vs'], lvl['n'])
    log("Fricke transpositions found: %s ; golden-cycle pairs (in ker): %s" % (all_pairs, golden_pairs))
    W2ok = bool(np.allclose((lvl['Wz'].astype(float)) @ (lvl['Wz'].astype(float)), np.eye(lvl['n'])))
    log("Fricke W^2 = I: %s" % W2ok)

    all_rows = []
    rowsA, Adata = member_A(lvl, BETAS12); all_rows += rowsA
    log("  A done (%d cells, %.1fs)" % (len(rowsA), elapsed()))

    if budget_left() > 60:
        rowsB = member_B(lvl, [0.3, 1.0, 3.0]); all_rows += rowsB
        log("  B done (%d cells, %.1fs)" % (len(rowsB), elapsed()))
    else:
        log("  B skipped (budget)")

    if budget_left() > 60:
        rowsC = member_C(lvl, BETAS12); all_rows += rowsC
        log("  C done (%d cells, %.1fs)" % (len(rowsC), elapsed()))
    else:
        log("  C skipped (budget)")

    if budget_left() > 60:
        rowsCp, golden_pairs2 = member_Cprime(lvl, BETAS12); all_rows += rowsCp
        golden_pairs = golden_pairs2 or golden_pairs
        log("  C' done (%d cells, %.1fs)" % (len(rowsCp), elapsed()))
    else:
        log("  C' skipped (budget)")

    if budget_left() > 60:
        rowsD, W2ok2, Wsymok = member_D(lvl, BETAS12); all_rows += rowsD
        log("  D done (%d cells, %.1fs) W^2=I:%s W symm:%s" % (len(rowsD), elapsed(), W2ok2, Wsymok))
    else:
        log("  D skipped (budget)")

    if budget_left() > 60:
        rowsE = member_E(lvl); all_rows += rowsE
        log("  E done (%d cells, %.1fs)" % (len(rowsE), elapsed()))
    else:
        log("  E skipped (budget)")

    if budget_left() > 30:
        rowsF = member_F(lvl, BETAS12, golden_pairs); all_rows += rowsF
        log("  F done (%d cells, %.1fs)" % (len(rowsF), elapsed()))
    else:
        log("  F skipped (budget)")

    if budget_left() > 30:
        rowsG = member_G(lvl, BETAS12, golden_pairs); all_rows += rowsG
        log("  G1-G3 done (%d cells, %.1fs)" % (len(rowsG), elapsed()))
    else:
        log("  G1-G3 skipped (budget)")

    return all_rows


def stage2():
    log("=" * 70)
    log("STAGE 2: golden primes %s, members A, C, C', F" % GOLDEN_PRIMES_S2)
    log("=" * 70)
    all_rows = []
    for p in GOLDEN_PRIMES_S2:
        if budget_left() < 60:
            log("budget: stopping stage2 before p=%d" % p); break
        log("--- p=%d ---" % p)
        lvl = prep_level(p)
        log("  n=%d golden dim=%d verified=%s" % (lvl['n'], lvl['golden_dim'], lvl['golden_ok']))
        golden_pairs, all_pairs = fricke_golden_pairs(p, lvl['Wz'], lvl['golden_vs'], lvl['n'])
        log("  Fricke transpositions: %s ; golden-cycle pairs: %s" % (all_pairs, golden_pairs))
        rowsA, _ = member_A(lvl, BETAS12); all_rows += rowsA
        rowsC = member_C(lvl, BETAS12); all_rows += rowsC
        rowsCp, gp2 = member_Cprime(lvl, BETAS12); all_rows += rowsCp
        rowsF = member_F(lvl, BETAS12, gp2 or golden_pairs); all_rows += rowsF
        log("  p=%d done: A=%d C=%d C'=%d F=%d (%.1fs)" % (p, len(rowsA), len(rowsC), len(rowsCp), len(rowsF), elapsed()))
    return all_rows


def stage3():
    log("=" * 70)
    log("STAGE 3: controls %s, members A, B, D, E" % CONTROL_PRIMES_S3)
    log("=" * 70)
    all_rows = []
    for p in CONTROL_PRIMES_S3:
        if budget_left() < 60:
            log("budget: stopping stage3 before p=%d" % p); break
        log("--- p=%d ---" % p)
        lvl = prep_level(p)
        log("  n=%d golden dim=%d (expect 0, no golden block for a control)" % (lvl['n'], lvl['golden_dim']))
        rowsA, _ = member_A(lvl, BETAS12); all_rows += rowsA
        rowsB = member_B(lvl, [0.3, 1.0, 3.0]); all_rows += rowsB
        rowsD, W2ok, Wsymok = member_D(lvl, BETAS12); all_rows += rowsD
        rowsE = member_E(lvl); all_rows += rowsE
        log("  p=%d done: A=%d B=%d D=%d E=%d W^2=I:%s (%.1fs)" %
            (p, len(rowsA), len(rowsB), len(rowsD), len(rowsE), W2ok, elapsed()))
    return all_rows


# ============================================================
# Main
# ============================================================
if __name__ == "__main__":
    if STAGE == 1:
        rows = stage1()
    elif STAGE == 2:
        rows = stage2()
    elif STAGE == 3:
        rows = stage3()
    else:
        raise ValueError("stage must be 1, 2, or 3")

    summary = dict(
        stage=STAGE, n_cells=len(rows), elapsed_s=float(elapsed()),
        gamma8=GAMMA8, r_targets=R_TARGETS,
        xi_at_0=[float(XI_AT_0.real), float(XI_AT_0.imag)],
        xi_at_gamma1=[float(XI_AT_G1.real), float(XI_AT_G1.imag)],
        xi_im_max_on_grid=XI_IM_MAX,
    )
    json.dump(dict(meta=summary, rows=rows), open(JSONL_PATH.replace('.jsonl', '.json'), 'w'), indent=1)
    log("saved %s (%d rows, %.1fs)" % (JSONL_PATH, len(rows), elapsed()))
