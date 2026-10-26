# compute/sage/shell_lattice.sage -- driver for the shell-lattice experiment (run 2026-10-26; LIVE_PROOF section 0.4 item 9 / hints register H80, Tom's "they are different or the same thing seen different?").
# Usage (from the repository root, Sage on PATH):   sage compute/sage/shell_lattice.sage p [JM]        (p prime, p = 2 mod 3; JM = largest j, m kept in the coefficient table, default 40)
#     the packaged run reproduced at packaging:   sage compute/sage/shell_lattice.sage 167 150      and      sage compute/sage/shell_lattice.sage 1013 100
#     the agent's runs (run_levels.sh in compute/sage/shell_lattice/): sage sl_build.sage 167 150, 1013 100, 5003 60, 10007 50, 20021 40, 50021 40, 100019 40, 29033 40, 29123 40, 29147 40, 29201 40, 29231 40, 29303 40
# This file is the EXACT PART of the experiment and nothing else: the agent's sl_build.sage (the body below) with the CM(-108) cells of the Brandt level p, the 9 Hom lattices L_ab = I_a conj(I_b)
# between them, the split of each L_ab into the CM plane (sigma = +1; Lambda_ab, a primitive disc -108 form) and the J plane (sigma = -1), the checks that the split reproduces Sage's theta series
# of all 9 lattices and that the CM-plane part is 6 theta_eta, the integrality of j = 108 n(beta)/p, the exact coefficients c_jm of the Poisson-summed edge
#     g(u) = theta_S(u) - 6 theta_eta(u) = u^-1 sum c_jm e^{-X (j u + m/u)},   X = 2 pi sqrt(p)/108,   c_jm = sqrt(p/108) sum_ab zeta_3^(b-a) sum_beta sum_xi e(xi . c_ab(beta)),
# as elements of Q(zeta_54) (stored divided by sqrt(p/108)), and a rule for the exact identities (never set by hand). Everything else (the comparison of the lattice series with the measured edge g
# from the cached rows, the mpmath check of g and E at 5003, the survey of 503 primes, the Galois covariance, the bound on a (1,3) term, the W-fixed-cell check, the tables) is the agent's scripts in
# compute/sage/shell_lattice/ (README.md there: run order, inputs), packaged as listed in the receipt's RUN.md.
#   edits to sl_build.sage (the body below is the agent's file with these and no other): (1) its first lines (the two comment lines, `import sys, json, time, math`, `sys.stdout.reconfigure`, the argv
#       line) are replaced by the preamble here; (2) every output goes to the output folder OUT = compute/receipts/<today>_shell_lattice, or the folder in the environment variable SL_OUT, instead of the
#       working directory, and the script REFUSES to overwrite an sl_<p>.json already there (a rerun is a new dated folder); (3) stdout is also written to OUT/sl_build_<p>.log (the agent redirected stdout
#       to that file); (4) the json is opened with os.path.join(OUT, ...); (5) the last block (the rule for THIS part only) is new, and writes OUT/sl_rule_<p>.json.
# sha256 of the agent's sl_build.sage: 6f0dbd008b265d2ef8be081e5959c8bd3c8e0a0a8bc91fa7114041603f2bed2b   (the file as last written, 12:47:25, i.e. with the enumerator fix: `disc = max(disc, 0.0)` and the
#       ph0 - floor(ph0) fractional part; see RUN.md "The two bugs")
# STATUS: the experiment was run by an agent in a scratch folder, script by script (2026-10-26, scratch files 12:19 to 13:04 EDT, about 25 CPU-minutes on at most 2 workers at load 5 to 36). This driver was
# assembled when it was PACKAGED, and was then RE-EXECUTED at packaging at p = 167 and 1013 (see the receipt's RUN.md for what it reproduced). The receipt's RUN.md and RESULTS.md are written by hand from
# the agent's report and are NOT touched by this file; the receipt's VERDICT (negative) is for the REGISTERED hypothesis (H80: the two shells are one conjugation, the Galois map of Q(sqrt5) seen at the
# real place) and is not decided by this file: this file's rule is for the lattice identities only. Sage may write shell_lattice.sage.py beside this file: delete it.
#
# ---- PROPOSAL (written before any run, 2026-10-26: proposal.md last written 12:19:48; the first computation, sl_167.json, was created 12:22:14; the full text is receipts/2026-10-26_shell_lattice/proposal.md) ----
QUESTION   = ("LIVE_PROOF 0.4 item 9 / H80 (Tom, 2026-10-26: 'they are different or the same thing seen different?', then 'or the pencil but write the above down in the logs and lets chase/test it'): the front-law run "
              "measured the edge g(u) = theta_S(u) - 6 theta_eta(u) = u^-1 sum_{j,m} c_jm e^{-X(ju + m/u)}, X = 2 pi sqrt(p)/108. Is there a lattice reason for that form, and what are j and m? Is the swap "
              "(j,m) <-> (m,j) (u -> 1/u) the swap of the two null coordinates of a split rank-2 (signature (1,1)) object built from the quaternion order over the three CM(-108) points, and is that the same "
              "thing as the thesis's Galois swap sqrt5 -> -sqrt5 of the Elser-Sloane shells? Derive the edge at 167, 1013, 5003 from the Hom lattices L_ab (script 70's method); exhibit the split rank-2 sublattice "
              "whose norm form is jm, or show there is none; read c_11, c_14 - c_41 and the sign of C from it and compare with the measured values; decide whether a (1,3) shell exists for a lattice reason; "
              "and whether kappa(p mod 27) is the cubic residue symbol of p.")
HYPOTHESIS = ("Register (H80, UNTESTED): the two shells are one conjugation; at the real place the run's null-coordinate swap and the thesis's sqrt5 -> -sqrt5 are the same involution (Q(sqrt5) x R = R + R); over Q "
              "one is split and one is not. If the coefficients come out of the split sublattice the two pictures are one object; if not they share only the real-place shadow. The agent's derivation before the run "
              "(proposal.md, M1): with B = K + KJ, K = Q(mu), mu^2 = -27, every x in L_ab splits as alpha + beta (alpha in K, beta in KJ), n(x) = n(alpha) + n(beta); partial Poisson summation on Lambda_ab = L_ab "
              "cap K only (rank 2, Gram det 27 if primitive of disc -108) gives g = u^-1 sum c_jm e^{-X(ju + m/u)} exactly with j = 108 n(beta)/p and m = Q*(xi), Q* the adjugate (disc -108) form, PROVIDED j is "
              "integral; m ranges over values of disc -108 forms {x^2 + 27 y^2, 4x^2 +- 2xy + 7y^2} = {0, 1, 4, 7, 9, 13, 16, ...}, and 3 is not a value of any primitive form of disc -108 (a form [3, b, c] of "
              "disc -108 is imprimitive), so no (., 3) shell, and if the j side is also a disc -108 lattice, no (3, .) shell.")
REFUTES    = ("Register: H80's 'same object' reading is refuted if the shells do not come from a split rank-2 structure in the order (no integral j, or c_jm not reproduced), or if the identification of the swap requires "
              "the Galois map of Q(sqrt5) rather than a lattice swap. Agent (proposal.md): P1 (decomposition exact): sum_ab eta-bar eta theta(Lambda_ab) = 6 theta_eta coefficient-wise to NMAX, and the shell sum reproduces "
              "g(u) on [1/3, 3] to 1e-10 relative at 5003 / exactly at 167; any mismatch beyond rounding refutes. P2 (split sublattice): the nonzero c_jm sit on (j, m) with j, m values of disc -108 forms and the swap is "
              "realised by a lattice map exchanging the J plane and the dual CM plane; refuted by non-integral j or no such isometry. P3 (coefficients): |c_11|/sqrt(p/108) equals the measured kappa to 1e-5 at every level, "
              "the sign of c_11 equals the sign of measured C at every level, c_14 - c_41 agrees with the measured Delta to 1e-2 where measured cleanly; refuted by any kappa off by > 1e-3 or any sign wrong. P4 "
              "((1,3)): 'no lattice (1,3)' passes if 3 is not represented and the lattice-predicted g at 5003 matches the measured g with nothing fitted (residual < 1e-6 of g on [1/3, 3]). "
              "This driver (exact part): any of the checks of the rule below failing at p.")
NODES      = ["RH_CMStrip_F_sub_L_eq"]   # proposal.md lists none; this is the sealed node whose three-piece form E is compared with the lattice Bessel series (sl_verify_mp.py), not run here
# ---- PARAMETERS AND PRECISION (this part) ----
# exact: Q, Q(zeta_3), Q(zeta_N) with N the lcm of 3 and the coset denominators (54 at the 13 levels); Sage BrandtModule(p), right ideals, left orders, multiply_by_conjugate, theta_series_vector (n <= 60); the
# enumeration of the rank-2 planes uses float64 square roots only to bound the search box (the vectors and their norms are exact rationals; the boundary fix `max(disc, 0.0)` keeps points with value == bound).
# The comparison with the measured edge (float64 rows, mpmath dps 40) is the agent's sl_num2.py / sl_verify_mp.py, not run here. External inputs: none (this part reads nothing outside the repository and nothing from new-physics).
# ---------------------------------------------------------------------------------------------------------------------------------------------------------------
import os, sys, json, time, math, datetime
sys.stdout.reconfigure(line_buffering=True)
p = int(sys.argv[1]); JM = int(sys.argv[2]) if len(sys.argv) > 2 else 40
NAME = "shell_lattice"
DATE = datetime.date.today().isoformat()
OUT = os.path.abspath(os.environ.get("SL_OUT", os.path.join("compute", "receipts", DATE + "_" + NAME)))
os.makedirs(OUT, exist_ok=True)
if os.path.exists(os.path.join(OUT, "sl_%d.json" % p)):
    raise SystemExit("sl_%d.json already exists in %s: a rerun is a new dated folder (set SL_OUT); stop, do not overwrite" % (p, OUT))
class _Tee:
    def __init__(self, *s): self.s = s
    def write(self, x):
        for f in self.s: f.write(x); f.flush()
    def flush(self):
        for f in self.s: f.flush()
_log = open(os.path.join(OUT, "sl_build_%d.log" % p), "w")
sys.stdout = _Tee(sys.__stdout__, _log)
# ---- the agent's sl_build.sage from here (its first lines -- the two comment lines, `import sys, json, time, math`, `sys.stdout.reconfigure`, the argv line -- are above, edited) ----
assert is_prime(p) and p % 3 == 2
t0 = time.time()
def log(*a): print("[p=%d %6.1fs]" % (p, time.time() - t0), *a)
Br = BrandtModule(p); Lid = Br.right_ideals(); H = len(Lid); orders = [I.left_order() for I in Lid]
A = Br.quaternion_algebra()
# --- CM cells exactly as build_level.sage, keeping the element x (trace -6, norm 36, optimal) ---
cells = []; mus = {}
for i in range(H):
    O = orders[i]; b = O.basis()
    Q = QuadraticForm(ZZ, matrix(ZZ, 4, 4, lambda r, s: (b[r] * b[s].conjugate()).reduced_trace()))
    sv = Q.short_vector_list_up_to_length(37)
    xs = []
    for v in sv[36]:
        x = sum(ZZ(v[k]) * b[k] for k in range(4))
        if x.reduced_trace() == -6 and not any((x / d) in O for d in [2, 3]): xs.append(x)
    if xs:
        cells.append(i); mus[i] = xs
log("H = %d, CM cells %s, #x per cell %s" % (H, cells, [len(mus[c]) for c in cells]))
assert len(cells) == 3
mu = {c: mus[c][0] + 3 for c in cells}          # mu^2 = -27
for c in cells: assert mu[c] ** 2 == -27
def coords(x): return vector(QQ, list(x))
K3 = CyclotomicField(3); z3 = K3.gen()
out = {"p": p, "cells": cells, "pairs": []}
NMAXc = 60
# --- per pair ---
pairdata = {}
for ia, a in enumerate(cells):
    for ib, b in enumerate(cells):
        L = Lid[a].multiply_by_conjugate(Lid[b]); bl = L.basis()
        NL = QQ(Lid[a].norm() * Lid[b].norm())
        Mt = matrix(QQ, [coords(x) for x in bl]); Mi = Mt.inverse()
        G = matrix(QQ, 4, 4, lambda k, l: (bl[k] * bl[l].conjugate()).reduced_trace() / 2) / NL
        assert G.denominator() == 1 or all((2 * G)[k, l] in ZZ for k in range(4) for l in range(4))
        mub_inv = mu[b] ** -1
        S = matrix(QQ, [coords(mu[a] * x * mub_inv) * Mi for x in bl])
        assert S * S == 1
        res = {}
        for sgn in (1, -1):
            Ss = sgn * S
            M = (Ss - 1); d = M.denominator(); Mz = (d * M).change_ring(ZZ)
            Kp = Mz.left_kernel().basis_matrix()   # saturated rank-2 sublattice of Z^4 (L-coords)
            Gp = Kp * G * Kp.transpose()
            res[sgn] = (Ss, Kp, Gp)
        # the CM plane is the one whose restricted form has Gram det 27 (disc -108)
        dets = {sg: res[sg][2].det() for sg in (1, -1)}
        sg = [s_ for s_ in (1, -1) if dets[s_] == 27]
        assert len(sg) == 1, dets
        sg = sg[0]; Ss, Kp, Gp = res[sg]
        # adapted unimodular basis
        Dm, U, V = Kp.change_ring(ZZ).smith_form()
        E = V.inverse()
        assert E.det() in (1, -1)
        # first two rows of E span Kp
        assert matrix(ZZ, E[:2]).row_space() == Kp.row_space()
        Pp = (1 + Ss) / 2; Pm = (1 - Ss) / 2
        Ei = E.inverse()
        rr = []
        for k in (2, 3):
            w = (E[k] * Pp) * Ei
            assert w[2] == 0 and w[3] == 0
            rr.append([w[0], w[1]])
        Gplus = matrix(QQ, E[:2]) * G * matrix(QQ, E[:2]).transpose()
        F = matrix(QQ, [E[2] * Pm, E[3] * Pm])
        Gminus = F * G * F.transpose()
        pairdata[(ia, ib)] = dict(Gplus=Gplus, Gminus=Gminus, r=matrix(QQ, rr), sgn=sg, dets=dets)
        out["pairs"].append(dict(a=int(a), b=int(b), ia=ia, ib=ib, sgn=int(sg),
                                 Gplus=[[str(x) for x in row] for row in Gplus],
                                 Gminus=[[str(x) for x in row] for row in Gminus],
                                 r=[[str(x) for x in row] for row in rr],
                                 det_other=str(dets[-sg]), det_minus=str(Gminus.det())))
        log("pair (%d,%d): G+ = %s, (108/p)G- = %s, r = %s, det(other plane) = %s" %
            (ia, ib, list(Gplus), list(Gminus * 108 / p), rr, dets[-sg]))
# --- check 1: theta of each L from the split equals Sage's theta series; window part ---
def enum2(Gm, bound, sh=(0, 0)):
    """integer v in Z^2 with (v+sh) Gm (v+sh)^T <= bound (Gm pos def rational); returns (v0, v1, value)"""
    a_, b_, c_ = Gm[0, 0], Gm[0, 1], Gm[1, 1]
    detg = a_ * c_ - b_ ** 2
    s0, s1 = QQ(sh[0]), QQ(sh[1])
    vmax = int(math.floor(math.sqrt(float(bound * a_ / detg)))) + 2
    outv = []
    for y in range(int(math.floor(-vmax - float(s1))), int(math.ceil(vmax - float(s1))) + 1):
        Y = y + s1
        disc = float(b_ * Y) ** 2 - float(a_) * (float(c_) * Y * Y - float(bound))
        if disc < -1e-9: continue
        disc = max(disc, 0.0)   # boundary points (value == bound) must not be lost to rounding
        x0 = (-float(b_) * Y - math.sqrt(disc)) / float(a_) - float(s0); x1 = (-float(b_) * Y + math.sqrt(disc)) / float(a_) - float(s0)
        for x in range(int(math.floor(x0)) - 1, int(math.ceil(x1)) + 2):
            v = vector(QQ, [x + s0, Y])
            q = v * Gm * v
            if q <= bound: outv.append((x, y, q))
    return outv
ok_theta = True
for (ia, ib), d in pairdata.items():
    a, b = cells[ia], cells[ib]
    th = Lid[a].multiply_by_conjugate(Lid[b]).theta_series_vector(NMAXc + 1)
    cnt = [0] * (NMAXc + 1)
    Bv = enum2(d["Gminus"], NMAXc)
    Av = enum2(d["Gplus"], NMAXc)
    for (x3, x4, qb) in Bv:
        c = vector(QQ, [x3, x4]) * d["r"]
        for (x1, x2, qa) in enum2(d["Gplus"], NMAXc - qb, (c[0], c[1])):
            n = qa + qb
            if n <= NMAXc:
                assert n in ZZ
                cnt[int(n)] += 1
    if [int(x) for x in th[:NMAXc + 1]] != cnt:
        ok_theta = False; log("theta mismatch at pair", ia, ib, [(n_, int(th[n_]), cnt[n_]) for n_ in range(NMAXc + 1) if int(th[n_]) != cnt[n_]][:6], "len th", len(th))
log("check: split decomposition reproduces theta_series_vector of all 9 L_ab to n = %d: %s" % (NMAXc, ok_theta))
# window: sum_ab z^(b-a) theta(Lambda_ab) vs 6 a_eta
zl = NumberField(polygen(QQ) ** 3 - 2, 't').zeta_coefficients(NMAXc)
aeta = [0] * (NMAXc + 1)
for dd in range(1, NMAXc + 1):
    if moebius(dd) == 0: continue
    for m_ in range(1, NMAXc // dd + 1): aeta[dd * m_] += moebius(dd) * zl[m_ - 1]
win = [K3(0)] * (NMAXc + 1)
for (ia, ib), d in pairdata.items():
    for (x1, x2, q) in enum2(d["Gplus"], NMAXc):
        win[int(q)] += z3 ** ((ib - ia) % 3)
ok_win = all(win[n] == 6 * aeta[n] for n in range(1, NMAXc + 1)) and win[0] == 0
log("check: sum_ab zeta^(b-a) theta(L_ab cap K) = 6 theta_eta exactly to n = %d: %s" % (NMAXc, ok_win))
out["checks"] = {"split_reproduces_theta": bool(ok_theta), "Kpart_is_6theta_eta": bool(ok_win)}
# --- j integrality and exact shell coefficients ---
N27 = 1
for d in pairdata.values(): N27 = lcm(N27, d["r"].denominator())
Kc = CyclotomicField(lcm(3, N27)); zc = Kc.gen(); zz3 = zc ** (Kc.zeta_order() // 3)
log("coset denominators lcm = %d; working in Q(zeta_%d)" % (N27, Kc.zeta_order()))
coef = {}   # (j,m) -> element of Kc, coefficient / sqrt(p/108)
jint = True
for (ia, ib), d in pairdata.items():
    pref = sqrt(QQ(27) / d["Gplus"].det()); assert pref == 1
    Gi = d["Gplus"].inverse()
    Bv = enum2(d["Gminus"], QQ(p) / 108 * JM)
    Xi = enum2(27 * Gi, JM)
    for (x3, x4, qb) in Bv:
        if (x3, x4) == (0, 0): continue
        j = qb * 108 / p
        if j not in ZZ: jint = False; continue
        c = vector(QQ, [x3, x4]) * d["r"]
        for (y1, y2, m_) in Xi:
            ph0 = y1 * c[0] + y2 * c[1]; ph = ph0 - floor(ph0)   # NB: Sage QQ % 1 is not the fractional part
            e = ph * Kc.zeta_order()
            assert e in ZZ
            key = (int(j), int(m_))
            coef[key] = coef.get(key, Kc(0)) + zz3 ** ((ib - ia) % 3) * zc ** int(e)
log("j = 108 n(beta)/p integral for all beta with j <= %d: %s" % (JM, jint))
out["checks"]["j_integral"] = bool(jint)
rows = []
for key in sorted(coef):
    v = coef[key]
    if v == 0: continue
    cv = complex(v.complex_embedding())
    rows.append(dict(j=key[0], m=key[1], exact=str(v), re=cv.real, im=cv.imag,
                     minpoly=str(v.minpoly()) if v.is_integral() else "?"))
out["coef_over_sqrt_p108"] = rows
out["zero_mode"] = {str(k): str(v) for k, v in coef.items() if k[1] == 0}
for r_ in rows:
    if r_["j"] <= 9 and r_["m"] <= 9:
        log("c_{%d,%d}/sqrt(p/108) = %.10f %+.2ei   (%s)" % (r_["j"], r_["m"], r_["re"], r_["im"], r_["minpoly"]))
json.dump(out, open(os.path.join(OUT, "sl_%d.json" % p), "w"), indent=1)
log("wrote sl_%d.json" % p)

# ---- rule for THIS part only (the exact identities), evaluated from the data above; never set by hand ----
# Holds iff: (1) the split reproduces Sage's theta series of all 9 L_ab to n = 60; (2) sum_ab zeta_3^(b-a) theta(L_ab cap K) = 6 theta_eta exactly to n = 60; (3) j = 108 n(beta)/p is integral for every beta kept;
# (4) the zero modes c_{j,0} (the xi = 0 terms) all vanish; (5) every (j, m) with c_jm != 0 has j and m values of the three reduced forms of discriminant -108 {x^2 + 27y^2, 4x^2 +- 2xy + 7y^2}, so 3 is
# never a value and no (1,3) or (3,1) entry exists; (6) 5 divides j*m to an even power at every nonzero entry (so the plane of a term is never over Q(sqrt5)); (7) the closed forms, exactly in Q(zeta_54):
# c_11 = 4 cos(pi b/27) = 2 (z^b + z^-b), c_14 = 8 cos(2 pi b/27) = 4 (z^2b + z^-2b), c_41 = -c_14/2 (units sqrt(p/108)), b^2 = -p (mod 27), b = (p-1)/2 (mod 2) (needs JM >= 4).
# Items (5) and (6) are checked on the table kept (j, m <= JM); (6) is new at packaging (the agent checked it on the values < 200 of the forms, sl_aggregate.sage).
Kc_ = Kc
Kbig = CyclotomicField(lcm(Kc_.zeta_order(), 54)); zb = Kbig.gen(); z54 = zb ** (Kbig.zeta_order() // 54)
# values of the three forms up to JM (brute force over a box)
Rbox = int(math.isqrt(JM)) + 2
vals = set([0])
for x_ in range(-Rbox, Rbox + 1):
    for y_ in range(-Rbox, Rbox + 1):
        for (a_, b_, c_) in [(1, 0, 27), (4, 2, 7), (4, -2, 7)]:
            q_ = a_ * x_ * x_ + b_ * x_ * y_ + c_ * y_ * y_
            if q_ <= JM: vals.add(q_)
nz = {k_: v_ for k_, v_ in coef.items() if v_ != 0}
bsol = [b_ for b_ in range(54) if (b_ * b_ + p) % 27 == 0 and b_ % 2 == ((p - 1) // 2) % 2]
okr = {}
okr["(1) the split reproduces theta_series_vector of all 9 L_ab, n <= 60"] = bool(out["checks"]["split_reproduces_theta"])
okr["(2) sum zeta_3^(b-a) theta(L_ab cap K) = 6 theta_eta exactly, n <= 60"] = bool(out["checks"]["Kpart_is_6theta_eta"])
okr["(3) j = 108 n(beta)/p integral for all beta kept"] = bool(out["checks"]["j_integral"])
okr["(4) zero modes c_{j,0} all vanish (%d of them)" % sum(1 for k_ in coef if k_[1] == 0)] = bool(all(v_ == 0 for k_, v_ in coef.items() if k_[1] == 0))
okr["(5) every nonzero (j, m) has j, m values of the disc -108 forms; 3 not a value; no (1,3) or (3,1)"] = bool(all(j_ in vals and m_ in vals for (j_, m_) in nz) and 3 not in vals and (1, 3) not in nz and (3, 1) not in nz)
okr["(6) 5 divides j*m to an even power at every nonzero entry"] = bool(all(valuation(j_ * m_, 5) % 2 == 0 for (j_, m_) in nz if j_ > 0 and m_ > 0))
if JM >= 4 and len(bsol) > 0:
    b0 = bsol[0]
    c11_, c14_, c41_ = Kbig(coef.get((1, 1), 0)), Kbig(coef.get((1, 4), 0)), Kbig(coef.get((4, 1), 0))
    f11 = 2 * (z54 ** b0 + z54 ** (-b0)); f14 = 4 * (z54 ** (2 * b0) + z54 ** (-2 * b0))
    okr["(7) c_11 = 4cos(pi b/27), c_14 = 8cos(2 pi b/27), c_41 = -c_14/2 exactly in Q(zeta_54), b = %d" % b0] = bool(c11_ == f11 and c14_ == f14 and c41_ == -f14 / 2)
    c11_num = float(4 * math.cos(math.pi * b0 / 27)); c14_num = float(8 * math.cos(2 * math.pi * b0 / 27))
else:
    okr["(7) closed forms (needs JM >= 4 and a solution b)"] = False
    c11_num = c14_num = None
for k_, v_ in okr.items(): log("RULE", k_, ":", v_)
ident = all(okr.values())
json.dump(dict(p=int(p), JM=int(JM), b=[int(b_) for b_ in bsol], rule=okr, identities_hold=bool(ident), c11_over_sqrt=c11_num, c14_over_sqrt=c14_num, p_mod_27=int(p % 27), p_mod_4=int(p % 4), p_mod_108=int(p % 108), seconds=time.time() - t0),
          open(os.path.join(OUT, "sl_rule_%d.json" % p), "w"), indent=1)
print("IDENTITIES (exact part) at p = %d, JM = %d: %s ; b = %s, c11/sqrt(p/108) = %s (4cos(pi b/27)), c14/sqrt(p/108) = %s ; registered H80 (same object as the Galois map of Q(sqrt5)): not decided here" % (
    p, JM, "hold" if ident else "FAIL: " + "; ".join(k_ for k_, v_ in okr.items() if not v_), bsol, c11_num, c14_num))
