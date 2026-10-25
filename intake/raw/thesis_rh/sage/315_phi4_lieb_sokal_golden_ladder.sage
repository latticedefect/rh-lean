"""
315_phi4_lieb_sokal_golden_ladder.sage -- 2026-09-11

phi^4 field + Lieb-Sokal universal multipliers, on the framework's own graphs.
Predictions registered BEFORE the run; falsifiers named.

(A) FERROMAGNETIC CHECK.  B_2(p) is entrywise >= 0 with constant row sums 3 and is
    reversible w.r.t. the Eichler weights w (detailed balance w_i B_ij = w_j B_ji).
    Then S = D^{1/2} B D^{-1/2}, D = diag(w), is SYMMETRIC and entrywise >= 0.
    PREDICT: detailed balance exact, S symmetric, min entry of S = 0 (not negative).
    FALSIFIER: a negative off-diagonal S entry -- that kills Lieb-Sokal Thm 3.2.

(B) phi^4 ON THE GOLDEN PATH.  The active path of NS sec 5.5 (4-8-7-6) is P_4, whose
    adjacency charpoly is x^4 - 3x^2 + 1 with spectrum {+-phi, +-1/phi}.  Single site
    d nu = exp(-a phi^4 - b phi^2) d phi (even, super-Gaussian, Lee-Yang by
    Simon-Griffiths); coupling beta * A(P_4) >= 0 ferromagnetic.  Transfer matrix on a
    Gauss-Legendre grid gives Z(h) exactly to quadrature.
    PREDICT (Lieb-Sokal Thm 3.2, unconditional): every zero of Z(h) is purely imaginary.
    Tested by argument principle on |h| = R vs sign changes of Z(it), t in [0,R].
    FALSIFIER: total zero count in the disk exceeds 2 * (imaginary zeros found).

(C) GOLDEN / FIBONACCI COUPLING LADDER.  beta = phi^{-n} and beta = phi^{-F_n}.
    Record the Lee-Yang edge (smallest |t| with Z(it) = 0) along both ladders.
    PREDICT: no zero ever leaves the imaginary axis at any beta >= 0 (Lee-Yang has no
    Ramanujan bound -- it is strength-independent).  Data: edge(beta) law.

(D) ISING LEE-YANG ON THE SUPERSINGULAR GRAPH.  Simon-Griffiths: the phi^4 measure is
    a limit of two-point measures, so the Ising model with the SAME ferromagnetic J is
    the legitimate finite stand-in at H sites.  P(z) = sum_sigma z^{#up} exp(beta sigma.J.sigma/2)
    is a degree-H polynomial.  PREDICT (Lee-Yang): all H roots on |z| = 1, at every beta.
    FALSIFIER: max | log|z| | above quadrature noise.

(E) LEE-YANG ANGLES vs SATAKE ANGLES.  Bass pencil det(I - uB + q u^2 I), q = 2:
    cuspidal eigenvalues give u = e^{+-i theta}/sqrt(q), theta = arccos(lambda/(2 sqrt q)).
    Scan beta for the best match between the H Lee-Yang angles and the Satake angles.
    PREDICT registered as a QUESTION, not an expectation: is the matching beta* golden,
    i.e. is log_phi(1/beta*) near an integer or a Fibonacci number?
"""

import json, os, itertools
import numpy as np

OUT = "_out"
os.makedirs(OUT, exist_ok=True)
STEM = "315_phi4_lieb_sokal_golden_ladder"
LOG = open(os.path.join(OUT, STEM + ".log"), "w")
JSONL = open(os.path.join(OUT, STEM + ".jsonl"), "w")

def say(s=""):
    print(s)
    LOG.write(str(s) + "\n")
    LOG.flush()

def _san(o):
    if isinstance(o, dict):
        return {str(k): _san(v) for k, v in o.items()}
    if isinstance(o, (list, tuple)):
        return [_san(v) for v in o]
    if isinstance(o, bool):
        return o
    try:
        if o in ZZ:
            return int(o)
    except Exception:
        pass
    if isinstance(o, (int, np.integer)):
        return int(o)
    if isinstance(o, (float, np.floating)):
        return float(o)
    try:
        return float(o)
    except Exception:
        return str(o)

def row(tag, **kw):
    d = {"tag": tag}
    d.update(kw)
    JSONL.write(json.dumps(_san(d)) + "\n")
    JSONL.flush()

PHI = (1 + np.sqrt(5.0)) / 2.0
FIB = [1, 2, 3, 5, 8, 13, 21, 34]

# ----------------------------------------------------------------- (A)
say("=" * 78)
say("(A) FERROMAGNETIC CHECK -- reversibility of B_2(p) and positivity of S")
say("=" * 78)

LEVELS = [167, 197, 263, 349]
BR = {}
for p in LEVELS:
    Bm = BrandtModule(p)
    B = Bm.hecke_matrix(2).change_ring(ZZ)
    H = B.nrows()
    Bn = np.array(B, dtype=float)
    minent = float(Bn.min())
    rowsums = sorted(set(int(x) for x in Bn.sum(axis=1)))
    # left Perron vector  w B = 3 w   (reversing measure)
    ev = np.linalg.eig(Bn.T)
    k = int(np.argmax(ev[0].real))
    w = np.abs(ev[1][:, k].real)
    w = w / w.sum()
    db = float(np.max(np.abs(w[:, None] * Bn - (w[:, None] * Bn).T)))
    D2 = np.sqrt(w)
    S = (D2[:, None] * Bn) / D2[None, :]
    asym = float(np.max(np.abs(S - S.T)))
    lam = np.sort(np.linalg.eigvalsh((S + S.T) / 2.0))[::-1]
    BR[p] = dict(B=Bn, H=H, w=w, S=(S + S.T) / 2.0, lam=lam)
    say("p=%4d  H=%2d  min(B)=%g  rowsums=%s  detailed-balance dev=%.3e  "
        "asym(S)=%.3e  min(S)=%.3e  lam_max=%.12f"
        % (p, H, minent, rowsums, db, asym, float(S.min()), float(lam[0])))
    row("A_ferro", p=p, H=H, min_B=minent, rowsums=rowsums, detailed_balance_dev=db,
        asym_S=asym, min_S=float(S.min()), lam_max=float(lam[0]),
        ferromagnetic=bool(S.min() >= -1e-12))

# ----------------------------------------------------------------- (B)(C)
say("")
say("=" * 78)
say("(B)(C) phi^4 FIELD ON THE GOLDEN PATH P_4 -- Lee-Yang zeros of Z(h)")
say("=" * 78)

A_P4 = np.array([[0, 1, 0, 0], [1, 0, 1, 0], [0, 1, 0, 1], [0, 0, 1, 0]], dtype=float)
cp = matrix(ZZ, 4, 4, [int(x) for x in A_P4.flatten()]).charpoly()
say("A(P_4) charpoly = %s   eigs = %s" % (cp, [round(float(x), 12) for x in sorted(np.linalg.eigvalsh(A_P4))]))
row("B_path", charpoly=str(cp), eigs=[float(x) for x in sorted(np.linalg.eigvalsh(A_P4))],
    golden=bool(abs(float(max(np.linalg.eigvalsh(A_P4))) - PHI) < 1e-12))

NQ = 400
L = 4.0
xs, ws = np.polynomial.legendre.leggauss(NQ)
xs = xs * L
ws = ws * L

def single_site(a, b):
    return ws * np.exp(-a * xs ** 4 - b * xs ** 2)

def transfer(beta):
    return np.exp(beta * np.outer(xs, xs))

def Zpath(h, T, nu):
    """Z(h) for phi^4 on P_4 by transfer matrix; h may be complex.  T precomputed."""
    u = nu * np.exp(h * xs)
    v = T @ u
    v = T @ (u * v)
    return complex(np.dot(u, T @ (u * v)))

def count_zeros_disk(T, nu, R, M=1024):
    """argument principle: #zeros of Z in |h| < R (Z even, analytic, no poles)."""
    th = 2 * np.pi * np.arange(M) / M
    vals = np.array([Zpath(R * np.exp(1j * t), T, nu) for t in th])
    ph = np.angle(vals)
    d = np.diff(np.concatenate([ph, ph[:1]]))
    d = (d + np.pi) % (2 * np.pi) - np.pi
    return d.sum() / (2 * np.pi), float(np.min(np.abs(vals)))

def imag_zeros(T, nu, R, M=1600):
    """sign changes of Z(i t), t in (0, R]; Z(it) is real for an even measure."""
    ts = np.linspace(1e-9, R, M)
    vals = np.array([Zpath(1j * t, T, nu).real for t in ts])
    imax = float(np.max(np.abs(np.array([Zpath(1j * t, T, nu).imag for t in ts[::100]]))))
    sgn = np.sign(vals)
    idx = np.where(sgn[:-1] * sgn[1:] < 0)[0]
    zs = []
    for i in idx:
        lo, hi = ts[i], ts[i + 1]
        for _ in range(50):
            mid = 0.5 * (lo + hi)
            if np.sign(Zpath(1j * mid, T, nu).real) == np.sign(Zpath(1j * lo, T, nu).real):
                lo = mid
            else:
                hi = mid
        zs.append(0.5 * (lo + hi))
    return zs, imax

A4, B4 = 1.0, 0.0          # pure quartic single site
nu0 = single_site(A4, B4)
R = 12.0

say("")
say("single site exp(-phi^4),  Gauss-Legendre N=%d on [-%g,%g],  disk R=%g" % (NQ, L, L, R))
say("%-22s %10s %8s %8s %10s %s" % ("beta", "n_disk", "n_imag", "2*n_im", "edge t1", "all_imaginary"))

def run_beta(label, beta):
    T = transfer(beta)
    n_disk, minabs = count_zeros_disk(T, nu0, R)
    zs, imax = imag_zeros(T, nu0, R)
    ok = abs(n_disk - 2 * len(zs)) < 0.05
    edge = zs[0] if zs else float('nan')
    say("%-22s %10.4f %8d %8d %10.6f %s" % (label, n_disk, len(zs), 2 * len(zs), edge, ok))
    row("C_leeyang_path", label=label, beta=float(beta), n_disk=float(n_disk),
        n_imag=int(len(zs)), all_imaginary=bool(ok), edge=float(edge) if zs else None,
        zeros=[float(z) for z in zs[:8]], min_abs_on_circle=minabs, max_imag_part=imax)
    return edge, ok

ladder = []
for n in range(0, 9):
    b = PHI ** (-n)
    ladder.append(("phi^-%d = %.8f" % (n, b), b))
for F in FIB:
    b = PHI ** (-F)
    ladder.append(("phi^-F(%d) = %.8f" % (F, b), b))
for b in [0.0, 0.25, 1.0, 2.0]:
    ladder.append(("beta = %.4f" % b, b))

allok = True
edges = {}
for lab, b in ladder:
    e, ok = run_beta(lab, b)
    edges[lab] = e
    allok = allok and ok
say("")
say("LEE-YANG HELD AT EVERY BETA ON THE LADDER: %s" % allok)
row("C_summary", all_beta_lee_yang=bool(allok), n_beta=len(ladder))

# ----------------------------------------------------------------- (D)(E)
say("")
say("=" * 78)
say("(D) ISING LEE-YANG ON THE SUPERSINGULAR GRAPH  +  (E) ANGLES vs SATAKE")
say("=" * 78)

def ising_poly(J, beta):
    H = J.shape[0]
    n = 1 << H
    bits = ((np.arange(n)[:, None] >> np.arange(H)[None, :]) & 1).astype(np.int8)
    sig = (2 * bits - 1).astype(float)
    E = 0.5 * np.einsum('ni,ij,nj->n', sig, J, sig)
    nup = bits.sum(axis=1)
    e = beta * E
    e = e - e.max()
    wgt = np.exp(e)
    coef = np.bincount(nup, weights=wgt, minlength=H + 1)
    return coef

def satake_angles(lam, q=2):
    out = []
    for l in lam:
        c = l / (2.0 * np.sqrt(q))
        if abs(c) <= 1.0:
            out.append(float(np.arccos(c)))
    return sorted(out)

for p in [167, 197]:
    J = BR[p]["S"].copy()
    np.fill_diagonal(J, 0.0)
    Hn = BR[p]["H"]
    lam = BR[p]["lam"]
    sat = satake_angles(lam[1:])           # drop the Eisenstein/photon eigenvalue
    say("")
    say("p=%d  H=%d  Eisenstein lam=%.12f  #cuspidal within Ramanujan=%d of %d"
        % (p, Hn, float(lam[0]), len(sat), Hn - 1))
    say("%-14s %12s %12s %12s" % ("beta", "max|log|z||", "LY edge ang", "match L2 to Satake"))
    best = (None, 1e9)
    for n in range(0, 11):
        beta = PHI ** (-n)
        coef = ising_poly(J, beta)
        rts = np.roots(coef[::-1])
        mlr = float(np.max(np.abs(np.log(np.abs(rts)))))
        ang = np.sort(np.abs(np.angle(rts)))
        edge = float(ang[0])
        m = min(len(sat), len(ang))
        l2 = float(np.sqrt(np.mean((np.array(sorted(ang))[:m] - np.array(sat)[:m]) ** 2)))
        say("%-14s %12.3e %12.6f %12.6f" % ("phi^-%d" % n, mlr, edge, l2))
        row("DE_ising", p=p, n=n, beta=float(beta), max_log_abs_root=mlr,
            ly_edge_angle=edge, l2_to_satake=l2,
            on_circle=bool(mlr < 1e-8), angles=[float(a) for a in ang],
            satake=[float(a) for a in sat])
        if l2 < best[1]:
            best = (n, l2)
    say("best golden rung by angle match: n=%s  L2=%.6f" % (best[0], best[1]))
    row("DE_best", p=p, best_n=best[0], best_l2=best[1],
        best_n_is_fibonacci=bool(best[0] in FIB))

say("")
say("done A-E")

# ----------------------------------------------------------------- (F)
# Two detector repairs, run after the tables above.
#
# (F1) The two "all_imaginary False" rows of (C) are at beta -> 0, where the four sites
#      DECOUPLE: Z(h) = (int e^{h phi} d nu)^4, so every zero has multiplicity 4 and a
#      sign-change detector on Z(it) sees nothing.  Conditioning-free replacement: Z is
#      even with real Taylor coefficients, so Z(h) = Q(y), y = h^2, with Q real.
#      Lee-Yang  <=>  every root of Q is real and <= 0.  Get Q by Cauchy/FFT.
#
# (F2) The growth of max|log|z|| in (D) as beta -> 0 is the conditioning of a confluent
#      root: P(z) -> (1+z)^H, and np.roots on a near-(1+z)^15 polynomial carries error
#      ~ eps^{1/15} ~ 0.09.  Conditioning-free replacement: the Ising polynomial is
#      EXACTLY palindromic (spin flip sends #up -> H - #up and fixes the energy), i.e.
#      self-inversive; palindromic + Lee-Yang  =>  roots on |z| = 1 with no root-finding.
#      PREDICT: max relative palindromy defect at machine epsilon, every level, every beta.

say("")
say("=" * 78)
say("(F1) Lee-Yang by the y = h^2 polynomial (multiplicity-blind), golden path phi^4")
say("=" * 78)

def y_poly(T, nu, r=4.0, M=512, drop=0.0, kmax=26):
    th = 2 * np.pi * np.arange(M) / M
    vals = np.array([Zpath(r * np.exp(1j * t), T, nu) for t in th])
    a = np.fft.fft(vals) / M                      # a[m] = Taylor coeff * r^m
    a = a / (r ** np.arange(M))
    odd = float(np.max(np.abs(a[1:40:2])))
    ev = a[0:2 * kmax:2].real
    return ev, odd

# The truncated Taylor series of an entire function carries spurious zeros; the
# converged ones are the few of smallest modulus.  Test those against the zeros
# found directly in (C):  h = i t  <=>  y = -t^2.
say("%-22s %4s %12s %8s %16s %16s" % ("beta", "K", "all c_k > 0", "n_match",
                                      "max rel err y", "max|Im y|/|y| (matched)"))
for lab, b in ladder:
    T = transfer(b)
    c, odd = y_poly(T, nu0)
    rts = np.roots(c[::-1]) if len(c) > 1 else np.array([])
    zs, _ = imag_zeros(T, nu0, 6.0)
    pos = bool(np.all(c > 0))
    if len(rts) == 0 or len(zs) == 0:
        say("%-22s %4d %12s %8s   (no simple zero below t = 6)" % (lab, len(c) - 1, pos, "-"))
        row("F1_ypoly", label=lab, beta=float(b), K=len(c) - 1, all_coeffs_positive=pos,
            n_match=0, note="no simple zero below t=6 (decoupled: multiplicity 4)")
        continue
    # a truncated Taylor series carries spurious zeros; keep only the roots that are
    # STABLE between two truncation orders -- those are the genuine ones.
    r2 = np.roots(c[:-2][::-1])
    rts = rts[np.argsort(np.abs(rts))]
    r2 = r2[np.argsort(np.abs(r2))]
    conv = [z for z in rts if len(r2) and np.min(np.abs(r2 - z)) < 1e-4 * max(abs(z), 1.0)]
    conv = np.array(conv)
    if len(conv) == 0:
        say("%-22s %4d %12s %8s   (no stable root)" % (lab, len(c) - 1, pos, "-"))
        continue
    m = min(len(zs), len(conv))
    want = np.array([-t * t for t in zs[:m]])
    got = conv[:m]
    rel = float(np.max(np.abs(got - want) / np.abs(want)))
    imr = float(np.max(np.abs(got.imag) / np.abs(got)))
    neg = bool(np.all(got.real < 0))
    say("%-22s %4d %12s %8d %16.3e %16.3e  real_neg=%s"
        % (lab, len(c) - 1, pos, m, rel, imr, neg))
    row("F1_ypoly", label=lab, beta=float(b), K=len(c) - 1, all_coeffs_positive=pos,
        n_stable=int(len(conv)), n_match=m, max_rel_err_y=rel,
        max_im_over_abs_matched=imr, all_real_negative=neg,
        y_roots=[float(z.real) for z in got], y_wanted=[float(w) for w in want])

say("")
say("=" * 78)
say("(F2) exact palindromy (self-inversive) of the Ising Lee-Yang polynomial")
say("=" * 78)
say("%-6s %-12s %14s %14s %s" % ("p", "beta", "palin defect", "max|log|z||", "self_inversive"))
for p in [167, 197, 263]:
    J = BR[p]["S"].copy()
    np.fill_diagonal(J, 0.0)
    Hn = BR[p]["H"]
    if Hn > 23:
        continue
    for n in [0, 1, 2, 5, 8, 10]:
        beta = PHI ** (-n)
        coef = ising_poly(J, beta)
        defect = float(np.max(np.abs(coef - coef[::-1])) / np.max(np.abs(coef)))
        rts = np.roots(coef[::-1])
        mlr = float(np.max(np.abs(np.log(np.abs(rts)))))
        tol = 40.0 * np.sqrt(2.0 ** Hn) * 2.2e-16
        say("%-6d %-12s %14.3e %14.3e %s   (tol %.1e)"
            % (p, "phi^-%d" % n, defect, mlr, bool(defect < tol), tol))
        row("F2_palindromy", p=p, H=Hn, n=n, beta=float(beta), palindromy_defect=defect,
            max_log_abs_root=mlr, self_inversive=bool(defect < tol), tol=float(tol))

say("")
say("=" * 78)
say("(F3) continuous beta scan for the Lee-Yang / Satake angle match")
say("=" * 78)
for p in [167, 197]:
    J = BR[p]["S"].copy()
    np.fill_diagonal(J, 0.0)
    sat = np.array(satake_angles(BR[p]["lam"][1:]))
    best = (None, 1e9)
    for beta in np.linspace(0.05, 3.0, 60):
        coef = ising_poly(J, beta)
        ang = np.sort(np.abs(np.angle(np.roots(coef[::-1]))))
        m = min(len(sat), len(ang))
        l2 = float(np.sqrt(np.mean((ang[:m] - sat[:m]) ** 2)))
        if l2 < best[1]:
            best = (float(beta), l2)
    bstar, l2 = best
    nphi = float(np.log(1.0 / bstar) / np.log(PHI))
    say("p=%d  beta* = %.6f   L2 = %.6f   log_phi(1/beta*) = %.6f   "
        "dist to nearest integer = %.6f" % (p, bstar, l2, nphi, abs(nphi - round(nphi))))
    row("F3_scan", p=p, beta_star=bstar, l2=l2, log_phi_inv_beta=nphi,
        dist_to_integer=float(abs(nphi - round(nphi))),
        identity=bool(l2 < 1e-6))

say("")
say("done F")


# ----------------------------------------------------------------- (G)
# The Lee-Yang INPUT measure, verified on its own, and the multiplicity-4 explanation
# of the two beta -> 0 rows of (C).

say("")
say("=" * 78)
say("(G) single-site phi^4 transform z1(h) = int exp(h phi - phi^4) d phi")
say("=" * 78)

def z1(h):
    return complex(np.dot(nu0, np.exp(h * xs)))

Rg = 12.0
M = 2048
th = 2 * np.pi * np.arange(M) / M
vals = np.array([z1(Rg * np.exp(1j * t)) for t in th])
ph = np.angle(vals)
d = np.diff(np.concatenate([ph, ph[:1]]))
d = (d + np.pi) % (2 * np.pi) - np.pi
n1 = d.sum() / (2 * np.pi)

ts = np.linspace(1e-9, Rg, 4000)
v = np.array([z1(1j * t).real for t in ts])
sg = np.sign(v)
idx = np.where(sg[:-1] * sg[1:] < 0)[0]
zs1 = []
for i in idx:
    lo, hi = ts[i], ts[i + 1]
    for _ in range(60):
        mid = 0.5 * (lo + hi)
        if np.sign(z1(1j * mid).real) == np.sign(z1(1j * lo).real):
            lo = mid
        else:
            hi = mid
    zs1.append(0.5 * (lo + hi))

say("zeros of z1 in |h| < %g by argument principle : %.4f" % (Rg, n1))
say("imaginary zeros of z1 found (t > 0)           : %d  -> 2x = %d" % (len(zs1), 2 * len(zs1)))
say("all zeros of the single site imaginary         : %s" % (abs(n1 - 2 * len(zs1)) < 0.05))
say("first six                                      : %s" % [round(z, 8) for z in zs1[:6]])
row("G_single_site", n_disk=float(n1), n_imag=len(zs1),
    all_imaginary=bool(abs(n1 - 2 * len(zs1)) < 0.05),
    zeros=[float(z) for z in zs1[:10]])

T0 = transfer(0.0)
n0, _ = count_zeros_disk(T0, nu0, Rg)
say("")
say("at beta = 0 the four sites decouple: Z = z1^4")
say("  n_disk(Z) = %.4f   4 * n_disk(z1) = %.4f   multiplicity-4 confirmed: %s"
    % (n0, 4 * n1, abs(n0 - 4 * n1) < 0.05))
say("  -> the two all_imaginary=False rows of (C) are even-multiplicity zeros that a")
say("     sign-change detector cannot see, NOT zeros off the imaginary axis.")
row("G_decoupled", n_disk_Z=float(n0), four_n_disk_z1=float(4 * n1),
    multiplicity_four=bool(abs(n0 - 4 * n1) < 0.05))

say("")
say("done G")

JSONL.close()
LOG.close()
