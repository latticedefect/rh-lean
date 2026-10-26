# compute/sage/diagonal_shells.sage -- driver for the diagonal-shells experiment (run 2026-10-26; Tom: "is 5 at where they swap?", then "run it"; LIVE_PROOF section 0.4 items 8, 9 / hints register H79, H80, H81, new H83).
# Usage (from the repository root, Sage on PATH):   [DS_OUT=<folder>] sage compute/sage/diagonal_shells.sage p [JM]        (p prime, p = 2 mod 3; JM = largest j, m kept in the coefficient table, default 100)
#     the packaged run reproduced at packaging:   sage compute/sage/diagonal_shells.sage 167 100      and     1013 100      and     5003 100
#     the agent's runs (run_levels.sh in compute/sage/diagonal_shells/): sage sl_build.sage p 100 for p = 167, 1013, 5003, 20021, 1019, 1049, 1061, 1091, 1097, 1103, 1109, 1151, 1163, 1181, 1187, 1193, 1283, 1361, 1889
# This file is the EXACT PART of the experiment and nothing else: the sl_build.sage of the shell_lattice experiment (byte-identical to the agent's copy, sha256 6f0dbd008b265d2ef8be081e5959c8bd3c8e0a0a8bc91fa7114041603f2bed2b; the body below is
# the body of compute/sage/shell_lattice.sage, which has the same five marked edits) run at JM = 100: the CM(-108) cells of the Brandt level p, the 9 Hom lattices L_ab = I_a conj(I_b) between them, the split of each into the CM plane and the J plane,
# the exact coefficients c_jm (divided by sqrt(p/108)) of the Poisson-summed edge g(u) = theta_S(u) - 6 theta_eta(u) = u^-1 sum c_jm e^{-X (j u + m/u)}, X = 2 pi sqrt(p)/108, as elements of Q(zeta_54); and, after the table, a rule (never set by hand) for what
# the experiment found in that table: the DIAGONAL c_jj (the pre-registered conjecture c_jj = 0 for every j > 1 fails; c_jj = lambda(j) sigma_j(c_11), lambda multiplicative), the ZERO RULE frozen after 167, 1013, 5003 on the 27 x 27 square of values <= 100
# of the disc -108 forms, the SWAP IDENTITIES for 5 (S: c_{25j,m} = c_{j,25m}; G: c_{25j,25m} = sigma_25(c_jm)) with 5 never a shell index, and the SWAP RATIO c_{m,1}/c_{1,m} (rational, level-independent, -2 or +1 by the cubic character of 2). Everything else
# (the pair-sum identity Q_1 = Q_2, the column law beyond 100, the reading of c_17 and c_71 against the measured edge, the tables) is the agent's scripts in compute/sage/diagonal_shells/ (README.md there: run order, inputs), packaged as listed in the receipt's RUN.md.
#   edits to sl_build.sage (the body below; the same as shell_lattice.sage's, and no other): (1) its first lines (the two comment lines, `import sys, json, time, math`, `sys.stdout.reconfigure`, the argv line) are replaced by the preamble here, with JM defaulting
#       to 100; (2) every output goes to the output folder OUT = compute/receipts/<today>_diagonal_shells, or the folder in the environment variable DS_OUT, instead of the working directory, and the script REFUSES to overwrite an sl_<p>.json already there
#       (a rerun is a new dated folder); (3) stdout is also written to OUT/sl_build_<p>.log (the agent redirected stdout to that file); (4) the json is opened with os.path.join(OUT, ...); (5) the last block (the rule for THIS part only) is new, and writes OUT/ds_rule_<p>.json.
# STATUS: the experiment was run by an agent in a scratch folder, script by script (2026-10-26, scratch files 13:24 to 13:37 EDT, about 2 CPU-minutes on at most 2 workers at load 6.5 to 7). This driver was assembled when it was PACKAGED, and was then RE-EXECUTED at packaging
# at p = 167, 1013 and 5003 at JM = 100 (see the receipt's RUN.md for what it reproduced). The receipt's RUN.md and RESULTS.md are written by hand from the agent's report and are NOT touched by this file; the receipt's VERDICT (negative) is for the PRE-REGISTERED
# conjecture (c_jj = 0 for every j > 1: the iota-fixed part of the edge is the single leading shell) and is not decided by this file: this file's rule is for the exact identities only (item (5) records that the conjecture fails at this level). Sage may write
# diagonal_shells.sage.py beside this file: delete it.
#
# ---- PROPOSAL (written before any run, 2026-10-26: proposal.md written 13:24; the first computation, sl_167.json, was created 13:25; the full text is receipts/2026-10-26_diagonal_shells/proposal.md) ----
QUESTION   = ("Tom, 2026-10-26: 'is 5 at where they swap?', then 'run it'. The edge g = theta_S - 6 theta_eta = u^-1 sum_{j,m} c_jm e^{-X(ju + m/u)} is swapped by iota: u -> 1/u, (j,m) <-> (m,j); the iota-fixed shells are the diagonal j = m. "
              "Is the diagonal empty beyond (1,1) (shell_lattice found c_44 = c_99 = 0 and did not explain them)? Which c_jm vanish exactly and why; where does 5 sit (never a shell index; 25 only in (1,25)/(25,1); is c_{1,25} nonzero); the pattern of exact zeros for jm <= 100.")
HYPOTHESIS = ("Orchestrator, 2026-10-26, before the run (conversation, copied into proposal.md): c_jj = 0 for every j > 1, so the iota-fixed part of the edge is the single leading shell (1,1) and everything else is swapped pairs. "
              "Agent's priors (proposal.md): the conjecture is expected to FAIL (shell_lattice's T4 at 5003 lists c_77, c_13,13, c_19,19, c_25,25 nonzero); derived before the run (M1): (S) c_{l^2 j, m} = c_{j, l^2 m} and (G) c_{l^2 j, l^2 m} = sigma_{l^2}(c_jm) for a prime l inert in Q(omega), l not dividing 108p, "
              "so c_25,25 = sigma_25(c_11) = 4 sqrt(p/108) cos(25 pi b/27) is never 0 and c_{1,25} = c_{25,1} = sigma_5(c_11) != 0; candidate zero rule read off T4 at 5003 only, to be fixed on 167, 1013, 5003 and frozen before the other levels are read.")
REFUTES    = ("Agent (proposal.md): P1 c_jj exact for every diagonal value j <= 100 of a primitive disc -108 form at all levels (PASS if c_jj = 0 for all j > 1 at every level; FAIL if any c_jj != 0, with a closed form where one is found). P2 a derivation of the vanishing from the formula: which factor kills the zeros, "
              "stated as an identity and checked exactly (PASS if checked at all levels; otherwise open). P3 the full table of exact zeros, jm <= 100 and the j, m <= 100 square, a rule conjectured from 167, 1013, 5003 and tested on the other levels (PASS if the frozen rule predicts the zero set exactly at every other level). "
              "P4 5 is never a shell index; (1,25)/(25,1) present or absent; identities S and G exact at every level. P5 one nonzero c_jm beyond (1,1), (1,4), (4,1), namely c_17 and c_71, against a fit-free reading of the measured edge at the shell's own saddle (PASS if the reading equals the lattice reading to the float floor). "
              "This driver (exact part): any item of the rule below failing at p.")
NODES      = ["RH_CMStrip_F_sub_L_eq", "RH_Mellin_inv_eq"]   # proposal.md lists none; the first is the sealed node whose three-piece form of E is the Mellin transform of the edge g that P5 reads, the second the Gate-A statement of iota: g(u) -> u^-2 g(1/u) that defines the swap; no Lean written or run
# ---- PARAMETERS AND PRECISION (this part) ----
# exact: Q, Q(zeta_3), Q(zeta_N) with N the lcm of 3 and the coset denominators (54 at the 19 levels); Sage BrandtModule(p), right ideals, left orders, multiply_by_conjugate, theta_series_vector (n <= 60); the enumeration of the rank-2 planes uses float64 square roots
# only to bound the search box (the vectors and their norms are exact rationals; the boundary fix `max(disc, 0.0)` keeps points with value == bound). The rule block is exact arithmetic in Q(zeta_54) (and Q for the ratios); the cubic character of 2 is tested by brute force.
# The comparison with the measured edge (float64 rows, mpmath) is the agent's ds_p5.py, not run here. External inputs of this part: none (it reads nothing outside the repository and nothing from new-physics).
# ---------------------------------------------------------------------------------------------------------------------------------------------------------------
import os, sys, json, time, math, datetime
sys.stdout.reconfigure(line_buffering=True)
p = int(sys.argv[1]); JM = int(sys.argv[2]) if len(sys.argv) > 2 else 100
NAME = "diagonal_shells"
DATE = datetime.date.today().isoformat()
OUT = os.path.abspath(os.environ.get("DS_OUT", os.path.join("compute", "receipts", DATE + "_" + NAME)))
os.makedirs(OUT, exist_ok=True)
if os.path.exists(os.path.join(OUT, "sl_%d.json" % p)):
    raise SystemExit("sl_%d.json already exists in %s: a rerun is a new dated folder (set DS_OUT); stop, do not overwrite" % (p, OUT))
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

# ---- rule for THIS part only (the exact identities found by the experiment), evaluated from the data above; never set by hand ----
# V = the values <= JM of the three reduced forms of discriminant -108 {x^2 + 27y^2, 4x^2 +- 2xy + 7y^2} (27 values at JM = 100); c(j, m) = the table entry (0 if absent); sigma_a: zeta_54 -> zeta_54^a. Holds iff:
# (1) the split reproduces Sage's theta series of all 9 L_ab to n = 60; (2) sum_ab zeta_3^(b-a) theta(L_ab cap K) = 6 theta_eta exactly to n = 60; (3) j = 108 n(beta)/p is integral for every beta kept;
# (4) c_11 = 4 cos(pi b/27) = 2 (z^b + z^-b) exactly in Q(zeta_54), b^2 = -p (mod 27), b = (p-1)/2 (mod 2) [shell_lattice];
# (5) THE DIAGONAL (P1): c_jj != 0 exactly for j in D = {1, 7, 13, 19, 25, 31, 37, 43, 61, 67, 73, 79, 91, 97} (j <= JM), and c_jj = 0 for the other values of V (4, 9, 16, 27, 28, 36, 49, 52, 63, 64, 76, 81, 100): the pre-registered
#     conjecture "c_jj = 0 for every j > 1" is REFUTED at this level iff some c_jj != 0 with j > 1 (recorded, not a failure of the rule); (6) c_jj = lambda(j) sigma_j(c_11) for j in D with lambda(j) the rational in LAMBDA below
#     (fitted to the 19 levels after the run, not derived), lambda(ab) = lambda(a) lambda(b) on the products in D (91 = 7 * 13), and lambda(l) = 2 a_eta(l) = -2 at the primes l = 1 mod 3 where 2 is not a cube, +4 where it is (31, 43);
# (7) THE ZERO RULE (P3), frozen 2026-10-26 13:30:06 after reading only 167, 1013, 5003: for j, m in V, c_jm = 0 <=> (2|j and 2|m) or (9|j and 9|m) or j = 27 or m in {16, 49, 64, 81}, on every cell of the V x V square;
# (8) 5 IS NEVER A SHELL INDEX (P4): 5 is not in V, and no nonzero c_jm has j or m divisible by 5 without 25 (only multiples of 25 occur);
# (9) THE SWAP IDENTITY (S): c_{25j,m} = c_{j,25m} for all j, m in V with 25j, 25m <= JM (j, m in {1, 4} at JM = 100; derived before the run); (10) THE GALOIS IDENTITY (G): c_{25j,25m} = sigma_25(c_jm) on the same range;
# (11) c_{1,25} = c_{25,1} = sigma_5(c_11) = 4 cos(5 pi b/27) != 0 and c_{25,25} = sigma_25(c_11) = 4 cos(25 pi b/27) != 0 (needs JM >= 25);
# (12) THE SWAP RATIO (post-hoc, T6): for m in {4, 7, 13, 19, 25, 28, 31, 37, 43, 52, 61, 67, 73, 76, 79, 91, 97, 100} (m <= JM) c_{1,m} != 0 and rho(1, m) = c_{m,1}/c_{1,m} is the rational of RHO below (the same at 19 levels), which equals the product of local factors:
#     -1/2 for the factor 4, 1 for the factor 25, and, for each prime l = 1 mod 3 dividing m once, -2 if 2 is not a cube mod l and +1 if it is.
# Items (5) to (12) are checked on the table kept (j, m <= JM, JM >= 100 for the full square). Item (5)'s fitted constants LAMBDA and (12)'s RHO are the values found at the 19 levels; this part reproduces them at one p.
Kbig = CyclotomicField(lcm(Kc.zeta_order(), 54)); zb = Kbig.gen(); N_ = Kbig.zeta_order(); z54 = zb ** (N_ // 54)
def sig(a_):
    a_ = int(a_) % 54
    while gcd(a_, N_) != 1: a_ += 54
    return Kbig.hom([zb ** a_])      # sigma_a on Q(zeta_54) inside Q(zeta_N): zeta_54 -> zeta_54^a
Rbox = int(math.isqrt(JM)) + 2
vals = set([])
for x_ in range(-Rbox, Rbox + 1):
    for y_ in range(-Rbox, Rbox + 1):
        for (a_, b_, c_) in [(1, 0, 27), (4, 2, 7), (4, -2, 7)]:
            q_ = a_ * x_ * x_ + b_ * x_ * y_ + c_ * y_ * y_
            if 0 < q_ <= JM: vals.add(q_)
V = sorted(vals)
cc = lambda j_, m_: Kbig(coef.get((j_, m_), 0))
bsol = [b_ for b_ in range(54) if (b_ * b_ + p) % 27 == 0 and b_ % 2 == ((p - 1) // 2) % 2]
b0 = bsol[0]
c11f = 2 * (z54 ** b0 + z54 ** (-b0))
Dset = [1, 7, 13, 19, 25, 31, 37, 43, 61, 67, 73, 79, 91, 97]
LAMBDA = {1: 1, 7: -2, 13: -2, 19: -2, 25: 1, 31: 4, 37: -2, 43: 4, 61: -2, 67: -2, 73: -2, 79: -2, 91: 4, 97: -2}
RHO = {4: QQ(-1) / 2, 7: QQ(-2), 13: QQ(-2), 19: QQ(-2), 25: QQ(1), 28: QQ(1), 31: QQ(1), 37: QQ(-2), 43: QQ(1), 52: QQ(1), 61: QQ(-2), 67: QQ(-2), 73: QQ(-2), 76: QQ(1), 79: QQ(-2), 91: QQ(4), 97: QQ(-2), 100: QQ(-1) / 2}
def two_is_cube(l_): return any(pow(x_, 3, l_) == 2 % l_ for x_ in range(l_))
def rho_local(m_):
    r_ = QQ(1)
    for l_, e_ in factor(m_):
        if l_ == 2 and e_ == 2: r_ *= QQ(-1) / 2
        elif l_ == 5 and e_ == 2: r_ *= 1
        elif l_ % 3 == 1 and e_ == 1: r_ *= (1 if two_is_cube(l_) else -2)
        else: return None
    return r_
def rule_zero(j_, m_): return (j_ % 2 == 0 and m_ % 2 == 0) or (j_ % 9 == 0 and m_ % 9 == 0) or j_ == 27 or m_ in (16, 49, 64, 81)
okr = {}
okr["(1) the split reproduces theta_series_vector of all 9 L_ab, n <= 60"] = bool(out["checks"]["split_reproduces_theta"])
okr["(2) sum zeta_3^(b-a) theta(L_ab cap K) = 6 theta_eta exactly, n <= 60"] = bool(out["checks"]["Kpart_is_6theta_eta"])
okr["(3) j = 108 n(beta)/p integral for all beta kept"] = bool(out["checks"]["j_integral"])
okr["(4) c_11 = 4cos(pi b/27) exactly in Q(zeta_54), b = %d" % b0] = bool(cc(1, 1) == c11f)
Dj = [j_ for j_ in Dset if j_ <= JM]
diag_nz = [j_ for j_ in V if cc(j_, j_) != 0]
okr["(5) c_jj != 0 exactly for j in D = %s, zero for the other %d values of V" % (Dj, len(V) - len(Dj))] = bool(diag_nz == Dj)
conj_refuted = [j_ for j_ in diag_nz if j_ > 1]
okr["(6) c_jj = lambda(j) sigma_j(c_11) on D (lambda in LAMBDA, multiplicative on 91 = 7 * 13, = 2 a_eta(l) at the primes)"] = bool(
    all(cc(j_, j_) == LAMBDA[j_] * sig(j_)(c11f) for j_ in Dj) and (91 > JM or LAMBDA[91] == LAMBDA[7] * LAMBDA[13])
    and all(LAMBDA[l_] == (-2 if not two_is_cube(l_) else 4) for l_ in Dj if is_prime(l_) and l_ % 3 == 1))
nzero = sum(1 for j_ in V for m_ in V if cc(j_, m_) == 0)
okr["(7) the frozen zero rule on all %d cells of V x V (%d zeros)" % (len(V) ** 2, nzero)] = bool(all((cc(j_, m_) == 0) == rule_zero(j_, m_) for j_ in V for m_ in V))
okr["(8) 5 not in V; no nonzero c_jm with 5 || j or 5 || m"] = bool(5 not in V and all(not ((j_ % 5 == 0 and j_ % 25 != 0) or (m_ % 5 == 0 and m_ % 25 != 0)) for (j_, m_), v_ in coef.items() if v_ != 0))
okS = [(j_, m_) for j_ in V for m_ in V if 25 * j_ <= JM and 25 * m_ <= JM]
okr["(9) S: c_{25j,m} = c_{j,25m} on %s" % okS] = bool(len(okS) > 0 and all(cc(25 * j_, m_) == cc(j_, 25 * m_) for (j_, m_) in okS))
okr["(10) G: c_{25j,25m} = sigma_25(c_jm) on the same cells"] = bool(len(okS) > 0 and all(cc(25 * j_, 25 * m_) == sig(25)(cc(j_, m_)) for (j_, m_) in okS))
if JM >= 25:
    s5 = sig(5)(c11f); s25 = sig(25)(c11f)
    okr["(11) c_{1,25} = c_{25,1} = sigma_5(c_11) != 0 and c_{25,25} = sigma_25(c_11) != 0"] = bool(cc(1, 25) == cc(25, 1) == s5 != 0 and cc(25, 25) == s25 != 0)
else:
    okr["(11) c_{1,25} = c_{25,1} = sigma_5(c_11), c_{25,25} = sigma_25(c_11) (needs JM >= 25)"] = False
Mr = [m_ for m_ in RHO if m_ <= JM]
rr_ = {m_: (cc(m_, 1) / cc(1, m_) if cc(1, m_) != 0 else None) for m_ in Mr}
okr["(12) c_{1,m} != 0 and rho(1,m) = c_{m,1}/c_{1,m} = the rational of RHO = the product of local factors, for the %d values m in RHO with m <= JM" % len(Mr)] = bool(
    len(Mr) > 0 and all(rr_[m_] is not None and rr_[m_] in QQ and QQ(rr_[m_]) == RHO[m_] and rho_local(m_) == RHO[m_] for m_ in Mr))
for k_, v_ in okr.items(): log("RULE", k_, ":", v_)
ident = all(okr.values())
log("pre-registered conjecture 'c_jj = 0 for every j > 1': %s" % ("REFUTED, c_jj != 0 at j = %s" % conj_refuted if conj_refuted else "not refuted at this table (JM too small)"))
log("c_jj/sqrt(p/108) (float) at j in D: %s" % [(j_, float(CC(cc(j_, j_).complex_embedding()).real())) for j_ in Dj])
json.dump(dict(p=int(p), JM=int(JM), b=[int(b_) for b_ in bsol], rule=okr, identities_hold=bool(ident), diag_nonzero=[int(j_) for j_ in diag_nz], conjecture_refuted_at=[int(j_) for j_ in conj_refuted],
               n_V=len(V), n_zeros_square=int(nzero), rho_1m={str(m_): str(rr_[m_]) for m_ in Mr}, p_mod_27=int(p % 27), p_mod_4=int(p % 4), p_mod_108=int(p % 108), seconds=time.time() - t0),
          open(os.path.join(OUT, "ds_rule_%d.json" % p), "w"), indent=1)
print("IDENTITIES (exact part) at p = %d, JM = %d: %s ; b = %s, diagonal nonzero at %s, zeros on the V x V square: %d ; pre-registered c_jj = 0 for j > 1: %s ; the Q_1 = Q_2 pair-sum identity, the column law, P5 and the tables are the agent's scripts, not run here" % (
    p, JM, "hold" if ident else "FAIL: " + "; ".join(k_ for k_, v_ in okr.items() if not v_), b0, diag_nz, nzero, "refuted" if conj_refuted else "not refuted"))
