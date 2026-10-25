"""
298_hM_enclosure_feasibility.sage (2026-09-04)

Conditioning of `hM` (BandKernel.stability_band_299) in the MONOMIAL basis that
the Lean statement actually uses, at (x1, T, J) = (299/100, 45, 45),
lam = 2437/10^11.

Lean objects (RiemannHypothesis/MatrixBlock.lean, WindowL2.lean):
  a          = halfWidth(x1) = log(x1)/2                       (transcendental)
  gram_jk    = int_{-a}^{a} w^{2j+2k} dw = 2 a^{2j+2k+1}/(2j+2k+1)
  blockMat   = 2 P_j P_k + mu gram_jk + (1/pi) int_0^T c_j c_k (m_x - mu) dtau
  mu         = farFloor = k(T) - 2 combMass(x1),  k(t) = Re psi(1/4+it/2) - log pi
The same quadratic form in the even-Legendre basis L_i(w) = P_{2i}(w/a) (the
basis 258/259 certify in) has diagonal Gram Ghat_i = 2a/(4i+1); the two bases
span the same space, so
  blockMat - lam*gram = X^T (Rt - lam I) X,   X = Ghat^{1/2} A,
  w^{2j} = sum_i A_ij L_i,   A_ij = a^{2j} (4i+1)/2 * 2^{2i+1} (2j)!(j+i)!
                                    / ((j-i)!(2j+2i+1)!),
  Rt = Ghat^{-1/2}(2 P P^T + B + mu Ghat) Ghat^{-1/2}   (259's certified object).
Rt is rebuilt here independently in float64 (Gauss-Legendre on [0,T]) as a gate
against 259's lam_min_block_float; X and the eigenvalues are then evaluated in
mpmath at high dps.

Reports: lambda_min/lambda_max/cond of gram and of blockMat - lam*gram in the
monomial basis, the entrywise epsilon a Gershgorin perturbation argument would
need (lambda_min/J), the Legendre-basis contrast, and cond of the pure
Hilbert-type matrix 1/(2j+2k+1).
Receipt: _out/298_hM_enclosure_feasibility.json
"""
import json, os, time
from math import factorial
from fractions import Fraction
import numpy as np
import mpmath as mp
from numpy.polynomial.legendre import leggauss
from scipy.special import spherical_jn

HERE = os.path.dirname(os.path.abspath(__file__))
os.makedirs(os.path.join(HERE, "_out"), exist_ok=True)
OUT = os.path.join(HERE, "_out", "298_hM_enclosure_feasibility.json")
out = {}


def save():
    with open(OUT, "w") as f:
        json.dump(out, f, indent=1, default=str)


J = 45
T = 45.0
X1 = Fraction(299, 100)
LAM = Fraction(2437, 10 ** 11)

DPS = 320
mp.mp.dps = DPS

t0 = time.time()

# ---------------------------------------------------------------- constants
a_hp = mp.log(mp.mpf(299) / 100) / 2
a_f = float(a_hp)
S_hp = mp.log(2) / mp.sqrt(2)
k_T_hp = mp.re(mp.digamma(mp.mpf(0.25) + 1j * mp.mpf(T) / 2)) - mp.log(mp.pi)
k_0_hp = mp.digamma(mp.mpf(0.25)) - mp.log(mp.pi)
mu_hp = k_T_hp - 2 * S_hp

out["constants"] = dict(
    x1="299/100", T=int(T), J=int(J), lam=str(LAM), lam_float=float(LAM), dps=int(DPS),
    a=mp.nstr(a_hp, 30), S=mp.nstr(S_hp, 30), k_T=mp.nstr(k_T_hp, 30),
    k_0=mp.nstr(k_0_hp, 30), mu=mp.nstr(mu_hp, 30))
save()

# ------------------------------------------------- gram in the monomial basis
G_mono = mp.matrix(J, J)
for j in range(J):
    for k in range(J):
        G_mono[j, k] = 2 * a_hp ** (2 * j + 2 * k + 1) / (2 * j + 2 * k + 1)

# ------------------------------- change of basis: monomials -> even Legendre
# A[i][j]: coefficient of L_i in w^{2j}
A = mp.matrix(J, J)
for j in range(J):
    aj = a_hp ** (2 * j)
    for i in range(j + 1):
        c = Fraction((4 * i + 1) * 2 ** (2 * i) * factorial(2 * j) * factorial(j + i),
                     factorial(j - i) * factorial(2 * j + 2 * i + 1))
        A[i, j] = aj * (mp.mpf(c.numerator) / mp.mpf(c.denominator))

Ghat = [2 * a_hp / (4 * i + 1) for i in range(J)]
X = mp.matrix(J, J)
for i in range(J):
    s = mp.sqrt(Ghat[i])
    for j in range(J):
        X[i, j] = s * A[i, j]

# gate: X^T X must reproduce the monomial Gram exactly
XtX = X.T * X
gate_rel = 0.0
for j in range(J):
    for k in range(J):
        d = abs(XtX[j, k] - G_mono[j, k])
        den = abs(G_mono[j, k])
        gate_rel = max(gate_rel, float(d / den) if den > 0 else float(d))
out["gate_basis_change_max_rel_dev"] = gate_rel
print("basis-change gate (X^T X vs gram) max rel dev:", gate_rel, flush=True)
save()

# ------------------------------------------- Rt in the Legendre basis (float)
# pole coefficients P_j = a 2^{2j+1} sum_{m>=j} (a/2)^{2m}(m+j)!/((m-j)!(2m+2j+1)!)
mp.mp.dps = 60
a60 = mp.log(mp.mpf(299) / 100) / 2
Pvec = []
for j in range(J):
    tot = mp.mpf(0)
    for m in range(j, j + 80):
        tot += (a60 / 2) ** (2 * m) * mp.mpf(factorial(m + j)) / (
            mp.mpf(factorial(m - j)) * mp.mpf(factorial(2 * m + 2 * j + 1)))
    Pvec.append(float(a60 * mp.mpf(2) ** (2 * j + 1) * tot))
Pvec = np.array(Pvec)
# gate: P_0 = int_{-a}^{a} cosh(w/2) dw = 4 sinh(a/2)
out["gate_P0"] = dict(series=float(Pvec[0]), closed=float(4 * mp.sinh(a60 / 2)),
                      rel=float(abs(Pvec[0] - 4 * mp.sinh(a60 / 2)) / (4 * mp.sinh(a60 / 2))))
print("P0 gate:", out["gate_P0"], flush=True)

mu_f = float(mu_hp)
S_f = float(S_hp)
log2 = float(mp.log(2))


def mtilde(t):
    k = float(mp.re(mp.digamma(mp.mpf(0.25) + 1j * mp.mpf(t) / 2)) - mp.log(mp.pi))
    return k - 2 * S_f * np.cos(t * log2) - mu_f


NPIECE, NGL = 45, 90
xg, wg = leggauss(NGL)
B = np.zeros((J, J))
orders = np.arange(0, 2 * J, 2)
h = T / NPIECE
for p in range(NPIECE):
    lo = h * p
    for q in range(NGL):
        t = lo + h * (xg[q] + 1) / 2
        w = wg[q] * h / 2
        z = a_f * t
        jn = spherical_jn(np.arange(0, 2 * J), z)[orders]
        ph = 2 * a_f * jn * np.array([(-1.0) ** j for j in range(J)])
        B += (w * mtilde(t) / np.pi) * np.outer(ph, ph)
print("B assembled, elapsed %.0fs" % (time.time() - t0), flush=True)

Ghat_f = np.array([2 * a_f / (4 * i + 1) for i in range(J)])
gih = 1.0 / np.sqrt(Ghat_f)
M_leg = 2 * np.outer(Pvec, Pvec) + B + np.diag(mu_f * Ghat_f)
Rt = (gih[:, None] * M_leg) * gih[None, :]
Rt = 0.5 * (Rt + Rt.T)
ev_Rt = np.linalg.eigvalsh(Rt)
out["Rt_legendre"] = dict(
    n_pieces=int(NPIECE), n_gl=int(NGL),
    lam_min=float(ev_Rt[0]), lam_2=float(ev_Rt[1]), lam_max=float(ev_Rt[-1]),
    cond=float(ev_Rt[-1] / ev_Rt[0]),
    receipt_259_lam_min_block_float=2.486862327934836e-08,
    rel_dev_vs_259=float(abs(ev_Rt[0] - 2.486862327934836e-08) / 2.486862327934836e-08),
    Ghat_cond=float(4 * (J - 1) + 1))
print("Rt lam_min =", ev_Rt[0], " (259 receipt 2.4868623279e-08), lam_max =", ev_Rt[-1], flush=True)
save()

# --------------------------------- the monomial-basis matrix blockMat - lam*gram
mp.mp.dps = DPS
lam_hp = mp.mpf(LAM.numerator) / mp.mpf(LAM.denominator)
Rc = mp.matrix(J, J)
for i in range(J):
    for j in range(J):
        Rc[i, j] = mp.mpf(float(Rt[i, j])) - (lam_hp if i == j else 0)
Y = X.T * (Rc * X)
for j in range(J):
    for k in range(j):
        v = (Y[j, k] + Y[k, j]) / 2
        Y[j, k] = v
        Y[k, j] = v
print("Y formed, elapsed %.0fs" % (time.time() - t0), flush=True)

# also blockMat itself (for entry magnitudes)
Rb = mp.matrix(J, J)
for i in range(J):
    for j in range(J):
        Rb[i, j] = mp.mpf(float(Rt[i, j]))
Mblock = X.T * (Rb * X)

out["blockMat_entries"] = dict(
    max_abs=mp.nstr(max(abs(Mblock[j, k]) for j in range(J) for k in range(J)), 12),
    min_abs_diag=mp.nstr(min(abs(Mblock[j, j]) for j in range(J)), 12),
    M_00=mp.nstr(Mblock[0, 0], 12), M_44_44=mp.nstr(Mblock[J - 1, J - 1], 12))
out["gram_entries"] = dict(
    G_00=mp.nstr(G_mono[0, 0], 12), G_44_44=mp.nstr(G_mono[J - 1, J - 1], 12))
save()


def eigs_hp(Mx, label):
    ev = mp.eigsy(mp.matrix(Mx), eigvals_only=True)
    e = sorted([ev[i] for i in range(J)])
    print(label, "lam_min =", mp.nstr(e[0], 8), " lam_max =", mp.nstr(e[-1], 8), flush=True)
    return e


ev_G = eigs_hp(G_mono, "gram(monomial)")
ev_Y = eigs_hp(Y, "blockMat - lam*gram (monomial)")

out["gram_monomial"] = dict(
    lam_min=mp.nstr(ev_G[0], 12), lam_max=mp.nstr(ev_G[-1], 12),
    cond=mp.nstr(ev_G[-1] / ev_G[0], 12),
    log10_lam_min=float(mp.log(ev_G[0], 10)), log10_cond=float(mp.log(ev_G[-1] / ev_G[0], 10)))
out["blockMat_minus_lam_gram_monomial"] = dict(
    lam_min=mp.nstr(ev_Y[0], 12), lam_2=mp.nstr(ev_Y[1], 12), lam_max=mp.nstr(ev_Y[-1], 12),
    log10_lam_min=float(mp.log(abs(ev_Y[0]), 10)), psd=bool(ev_Y[0] > 0),
    cond=mp.nstr(ev_Y[-1] / ev_Y[0], 12))
eps_req = ev_Y[0] / J
out["perturbation_budget"] = dict(
    eps_required_gershgorin=mp.nstr(eps_req, 12),
    log10_eps_required=float(mp.log(abs(eps_req), 10)),
    decimal_digits_needed_on_M00=float(mp.log(abs(Mblock[0, 0] / eps_req), 10)),
    bits_needed_on_M00=float(mp.log(abs(Mblock[0, 0] / eps_req), 2)))
save()

# ------------------------------------------- the Hilbert-type core, for (e)
H = mp.matrix(J, J)
for j in range(J):
    for k in range(J):
        H[j, k] = mp.mpf(1) / (2 * j + 2 * k + 1)
ev_H = eigs_hp(H, "H_jk = 1/(2j+2k+1)")
out["hilbert_type_core"] = dict(
    lam_min=mp.nstr(ev_H[0], 12), lam_max=mp.nstr(ev_H[-1], 12),
    cond=mp.nstr(ev_H[-1] / ev_H[0], 12), log10_cond=float(mp.log(ev_H[-1] / ev_H[0], 10)))
D2min = a_hp ** (4 * (J - 1))
out["scaling_split"] = dict(
    a_pow_4Jm4=mp.nstr(D2min, 12), log10=float(mp.log(D2min, 10)),
    note="gram = 2a * D H D, D = diag(a^{2j}); log10 cond(gram) ~ log10 cond(H) + log10(1/a^{4(J-1)})")

out["elapsed_s"] = time.time() - t0
save()
print(json.dumps({k: v for k, v in out.items() if k != "constants"}, indent=1, default=str))

# ------------------------------------------------------------------ addendum
# (i) exact-arithmetic cost of step 2: LDL pivots and determinant sizes.
# (ii) the same pencil in the even-Legendre basis (diagonal Gram Ghat_i=2a/(4i+1)),
#      where the SAME hM is a statement about a matrix of condition number ~1e8.


def ldl_pivots(Mx, n):
    Aw = mp.matrix(Mx)
    piv = []
    for k in range(n):
        d = Aw[k, k]
        piv.append(d)
        if d == 0:
            break
        for i in range(k + 1, n):
            f = Aw[i, k] / d
            for j in range(k, n):
                Aw[i, j] -= f * Aw[k, j]
    return piv


piv_Y = ldl_pivots(Y, J)
piv_G = ldl_pivots(G_mono, J)
logdetY = sum(mp.log(p, 10) for p in piv_Y)
logdetG = sum(mp.log(p, 10) for p in piv_G)
out["ldl_step2_cost"] = dict(
    pivot_max=mp.nstr(max(piv_Y), 8), pivot_min=mp.nstr(min(piv_Y), 8),
    log10_pivot_min=float(mp.log(min(piv_Y), 10)),
    log10_det_blockMat_minus_lam_gram=float(logdetY),
    log10_det_gram=float(logdetG),
    entry_digits_needed=float(mp.log(abs(Mblock[0, 0] / (ev_Y[0] / J)), 10)),
    est_rational_denominator_digits=float(mp.log(abs(Mblock[0, 0] / (ev_Y[0] / J)), 10)) + 5,
    est_bareiss_numerator_digits=45 * (float(mp.log(abs(Mblock[0, 0] / (ev_Y[0] / J)), 10)) + 5),
    note="Bareiss/LDL over QQ keeps k-th minors = det of a k x k block of the rational data; "
         "with d-digit rational entries the k-th minor numerator has up to k*d digits")

# Legendre-basis contrast: M_L - lam*Ghat = Ghat^{1/2}(Rt - lam I)Ghat^{1/2}
sq = np.sqrt(Ghat_f)
YL = (sq[:, None] * (Rt - float(LAM) * np.eye(J))) * sq[None, :]
evYL = np.linalg.eigvalsh(0.5 * (YL + YL.T))
ML = (sq[:, None] * Rt) * sq[None, :]
out["legendre_basis_contrast"] = dict(
    lam_min=float(evYL[0]), lam_max=float(evYL[-1]),
    cond=float(evYL[-1] / evYL[0]),
    eps_required_gershgorin=float(evYL[0] / J),
    max_abs_entry=float(np.max(np.abs(ML))),
    digits_needed_on_max_entry=float(np.log10(np.max(np.abs(ML)) * J / evYL[0])),
    orders_of_magnitude_easier_than_monomial=float(
        np.log10(evYL[0]) - float(mp.log(ev_Y[0], 10))))

out["structural_identity"] = dict(
    lam_min_Y_over_lam_min_gram=mp.nstr(ev_Y[0] / ev_G[0], 15),
    mu_minus_lam=mp.nstr(mu_hp - lam_hp, 15),
    note="the near-null direction of the monomial Gram lies in the high-degree block "
         "where blockMat reduces to mu*gram, so lam_min(blockMat-lam*gram) = "
         "(mu-lam)*lam_min(gram) to full displayed precision")

out["elapsed_s"] = time.time() - t0
save()
print(json.dumps({k: out[k] for k in ("ldl_step2_cost", "legendre_basis_contrast",
                                      "structural_identity")}, indent=1, default=str))

# ------------------------------------------------ independent lam_min gate
# Sylvester: A - s*I is PD iff every LDL pivot is > 0. Bracket lam_min by
# pivot-sign tests, independent of mp.eigsy.


def is_pd(Mx, s, n):
    Aw = mp.matrix(Mx)
    for i in range(n):
        Aw[i, i] -= s
    for k in range(n):
        d = Aw[k, k]
        if d <= 0:
            return False
        for i in range(k + 1, n):
            f = Aw[i, k] / d
            for j in range(k, n):
                Aw[i, j] -= f * Aw[k, j]
    return True


def bracket_lam_min(Mx, guess, n, label):
    lo, hi = guess * mp.mpf('0.9'), guess * mp.mpf('1.1')
    ok_lo, ok_hi = is_pd(Mx, lo, n), is_pd(Mx, hi, n)
    for _ in range(40):
        mid = (lo + hi) / 2
        if is_pd(Mx, mid, n):
            lo = mid
        else:
            hi = mid
    print(label, "sylvester bracket:", mp.nstr(lo, 12), mp.nstr(hi, 12), flush=True)
    return dict(pd_at_0p9_guess=bool(ok_lo), pd_at_1p1_guess=bool(ok_hi),
                lo=mp.nstr(lo, 12), hi=mp.nstr(hi, 12))


out["sylvester_gate"] = dict(
    gram=bracket_lam_min(G_mono, ev_G[0], J, "gram(monomial)"),
    blockMat_minus_lam_gram=bracket_lam_min(Y, ev_Y[0], J, "blockMat - lam*gram"))
out["elapsed_s"] = time.time() - t0
save()
print(json.dumps(out["sylvester_gate"], indent=1, default=str))
