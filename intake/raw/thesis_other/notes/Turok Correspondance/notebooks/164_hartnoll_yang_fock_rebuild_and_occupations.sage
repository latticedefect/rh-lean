# Turok notebook 164 (2026-09-07) — copy of thesis receipt `experiments/sage/hartnoll_derivation_opus_2_twisted_trace_charged_pairs.sage`; outputs in _out/ under this notebook's name.
r"""
164_hartnoll_yang_fock_rebuild_and_occupations.sage   (2026-09-07)

Hartnoll-Yang (78)-(80) and (99)-(100) built explicitly as traces over Fock spaces, for the
framework's charged pairs at the Hecke place q = 2, and compared with the occupation sum and
the resolvent of the lepton Banach equation.

Blocks.
 (1) The bosonic twisted trace of HY (78): Tr e^{-s H + i theta Q} = sum_{m,n>=0} r^{m+n} e^{i theta (m-n)}
     built by explicit truncated summation, against the closed form (1 - 2 r cos theta + r^2)^{-1},
     for every in-band eigenvalue of B_2(263) and B_2(349) at that level's root.  omega = log 2,
     r = sqrt2 t = 2^{1/2 - s}, so HY's inverse temperature is beta = s - 1/2 (Deligne's half-shift).
 (2) The fermionic twisted trace of HY (99): the four-state Fock space per pair, index
     1 - r e^{i theta} - r e^{-i theta} + r^2, exactly; product over modes = det(I - tB + 2t^2 I).
 (3) The occupations: N_a = r d/dr log L^{(a)} = (2 r cos theta - 2 r^2)/(1 - 2 r cos theta + r^2),
     and the twisted charge <Q_a>; the identity Z_p - H = [sum_a N_a + 4 H t^2/(1+2t^2)]/[(1-2t^2)/(1+2t^2)]
     at both roots (extends 07_mass_spectrum/sage/77).
 (4) The Eisenstein (non-tempered) mode: theta_E = i log sqrt2, its two chemical potentials (log 2, 0),
     its bosonic occupation t/(1-t) + 2t/(1-2t), and the Ward response 3u/(1-3u).
 (5) HY's degeneracy (p-1)/2 at p = 2 against the lepton stiffness c/log phi.

Extends: 07_mass_spectrum/sage/77, experiments/sage/hartnoll_occupation_ricci_test.sage,
11_qm_brandt_arithmetic/sage/137 (1).  Data only.
"""
import json, os

OUT = os.path.join(os.path.dirname(os.path.abspath(__file__)), "_out")
os.makedirs(OUT, exist_ok=True)
LINES = []
def P(s=""):
    print(s, flush=True)
    LINES.append(str(s))

REC = {}
PREC = 260
RF = RealField(PREC)
CF = ComplexField(PREC)
phi = (1 + RF(5).sqrt()) / 2
logphi = log(phi)
log2 = log(RF(2))
rt2 = RF(2).sqrt()

LEVELS = (167, 263, 349)
Bm = {p: matrix(ZZ, BrandtModule(p).hecke_matrix(2)) for p in LEVELS}
CP = {p: Bm[p].charpoly() for p in LEVELS}
H = {p: Bm[p].nrows() for p in LEVELS}

def resolv(x, p):
    Pp = CP[p]; d = Pp.derivative()
    return x * RF(d(x)) / RF(Pp(x)) - H[p]

def s_of_x(x):
    return log((x + (x * x - 8).sqrt()) / 2) / log2

LEP = {
    "muon": dict(p=263, b=QQ(144) / 13, c=QQ(3) / 13, dig=[0, -1, -22, 35, 9, -85, -53, 116]),
    "tau":  dict(p=349, b=QQ(305) / 18, c=QQ(33) / 46, dig=[0, -21, -34, -49, 89, -103, -116, 86]),
}
for nm, d in LEP.items():
    dl = sum(RF(d["dig"][k]) / RF(240) ** (k + 1) for k in range(8))
    b = RF(d["b"]); c = RF(d["c"]); n = b
    for _ in range(250):
        n = b + dl + c * resolv(phi ** n, d["p"])
    d["n"] = n; d["x"] = phi ** n; d["s"] = s_of_x(d["x"])
    d["t"] = RF(2) ** (-d["s"]); d["u"] = 1 / d["x"]; d["r"] = rt2 * d["t"]
    d["delta"] = dl

def roots_of(p):
    out = []
    for f, m in CP[p].factor():
        out += [RF(x) for x in f.roots(RF, multiplicities=False)] * m
    return sorted(out)

# ==================================================================== (1)
P("(1) HY (78): THE BOSONIC TWISTED TRACE Tr e^{-sH + i theta Q} BY EXPLICIT SUMMATION")
P("    single-particle energy omega = log 2 ; r = 2^{1/2 - s} = sqrt2 t ; HY beta = s - 1/2")
rows1 = []
for nm in ("muon", "tau"):
    d = LEP[nm]; p = d["p"]; r = d["r"]; t = d["t"]
    lam = roots_of(p)
    inband = [l for l in lam if abs(l) <= 2 * rt2]
    P("  %-5s p = %3d  s = %.15f  beta_HY = s - 1/2 = %.15f  r = %.18f  r^2 = %.18f"
      % (nm, p, d["s"], d["s"] - RF(1) / 2, r, r * r))
    # genuine double sum over the Fock basis |m,n> at M = 30, then the factorised sums at higher M
    w30 = RF(0)
    for l in inband:
        th = arccos(l / (2 * rt2))
        tot = CF(0)
        for m in range(31):
            for nn in range(31):
                tot += r ** (m + nn) * CF(0, th * (m - nn)).exp()
        closed = 1 / (1 - 2 * r * cos(th) + r * r)
        w30 = max(w30, abs(RF(tot.real()) - closed))
    P("    genuine double sum over |m,n>, m,n <= 30 : max over the %2d in-band modes of |trace - closed form| = %.3e"
      % (len(inband), w30))
    rows1.append(dict(name=nm, p=int(p), M=30, mode="double_sum", max_err=float(w30)))
    for M in (30, 60, 120):
        w = RF(0)
        for l in inband:
            th = arccos(l / (2 * rt2))
            sa = sum((r * CF(0, th).exp()) ** m for m in range(M + 1))
            sb = sum((r * CF(0, -th).exp()) ** m for m in range(M + 1))
            closed = 1 / (1 - 2 * r * cos(th) + r * r)
            w = max(w, abs(RF((sa * sb).real()) - closed))
        P("    factorised truncation M = %3d : max |trace - closed form| = %.3e" % (M, w))
        rows1.append(dict(name=nm, p=int(p), M=int(M), mode="factorised", max_err=float(w)))
    # HY's omega = log p check: the Boltzmann weight of one quantum is e^{-beta omega} = 2^{-(s-1/2)} = r
    P("    e^{-beta_HY * log 2} = %.18f  vs r = %.18f  |diff| = %.3e"
      % (exp(-(d["s"] - RF(1) / 2) * log2), r, abs(exp(-(d["s"] - RF(1) / 2) * log2) - r)))
    rows1.append(dict(name=nm, p=int(p), boltzmann=str(exp(-(d["s"] - RF(1) / 2) * log2)), r=str(r)))
REC["block1"] = rows1

# ==================================================================== (2)
P()
P("(2) HY (99)-(100): THE FERMIONIC (FOUR-STATE) TWISTED TRACE PER CHARGED PAIR")
P("    states |00>, |a>, |b>, |ab> with (-1)^F = +1, -1, -1, +1 : index = 1 - r e^{i th} - r e^{-i th} + r^2")
rows2 = []
for nm in ("muon", "tau"):
    d = LEP[nm]; p = d["p"]; r = d["r"]; t = d["t"]; n = H[p]
    lam = roots_of(p)
    prod_idx = RF(1); worst = RF(0)
    for l in lam:
        if abs(l) <= 2 * rt2:
            th = arccos(l / (2 * rt2))
            idx = 1 - r * cos(th) * 2 + r * r          # 1 - r e^{ith} - r e^{-ith} + r^2
        else:                                          # non-tempered: e^{i th} -> 2^{1/2}, 2^{-1/2}
            a1 = (l + (l * l - 8).sqrt()) / 2; a2 = 2 / a1
            idx = (1 - a1 * t) * (1 - a2 * t)
        prod_idx *= idx
        worst = max(worst, abs(idx - (1 - l * t + 2 * t * t)))
    W = (identity_matrix(RF, n) - t * Bm[p].change_ring(RF) + 2 * t * t * identity_matrix(RF, n)).det()
    P("  %-5s p = %3d  max |per-mode index - (1 - lam t + 2t^2)| = %.3e ; prod over modes = %.20f ; det(I-tB+2t^2I) = %.20f ; |diff| = %.3e"
      % (nm, p, worst, prod_idx, W, abs(prod_idx - W)))
    rows2.append(dict(name=nm, p=int(p), max_mode_err=float(worst), product=str(prod_idx),
                      pencil_det=str(W), diff=float(abs(prod_idx - W))))
REC["block2"] = rows2

# ==================================================================== (3)
P()
P("(3) OCCUPATIONS AND THE RESOLVENT (extends 07/77)")
P("    N_a = (2 r cos th_a - 2 r^2)/(1 - 2 r cos th_a + r^2) = (lam_a t - 4 t^2)/(1 - lam_a t + 2t^2)")
P("    Z_p - H = [sum_a N_a + 4 H t^2/(1+2t^2)] / [(1-2t^2)/(1+2t^2)]")
rows3 = []
for nm in ("muon", "tau"):
    d = LEP[nm]; p = d["p"]; r = d["r"]; t = d["t"]; u = d["u"]; x = d["x"]; n = H[p]
    lam = roots_of(p)
    Ns = []
    for l in lam:
        D = 1 - l * t + 2 * t * t
        Ns.append((l * t - 4 * t * t) / D)
    sN = sum(Ns)
    lhs = resolv(x, p)
    rhs = (sN + 4 * RF(n) * t * t / (1 + 2 * t * t)) / ((1 - 2 * t * t) / (1 + 2 * t * t))
    # per-mode occupation in the linear variable, n_a = u lam_a/(1 - u lam_a)
    na = [u * l / (1 - u * l) for l in lam]
    P("  %-5s p = %3d  sum_a N_a = %.20f  ; Z_p - H = %.20f ; rhs = %.20f ; |diff| = %.3e"
      % (nm, p, sN, lhs, rhs, abs(lhs - rhs)))
    P("        sum_a n_a (linear, = Z_p - H) = %.20f ; |diff to resolvent| = %.3e"
      % (sum(na), abs(sum(na) - lhs)))
    P("        # modes with N_a > 0 : %2d of %2d ; sign(N_a) == sign(lam_a) for all a : %s"
      % (sum(1 for v in Ns if v > 0), n, all((v > 0) == (l > 0) for v, l in zip(Ns, lam))))
    rows3.append(dict(name=nm, p=int(p), sum_N=str(sN), resolvent=str(lhs), rhs=str(rhs),
                      diff=float(abs(lhs - rhs)), sum_n_linear=str(sum(na)),
                      n_pos=int(sum(1 for v in Ns if v > 0)),
                      krein_sign=bool(all((v > 0) == (l > 0) for v, l in zip(Ns, lam))),
                      N=[str(v) for v in Ns], lam=[str(v) for v in lam]))
REC["block3"] = rows3

# ==================================================================== (4)
P()
P("(4) THE EISENSTEIN (NON-TEMPERED) MODE AND THE WARD RESPONSE")
P("    lam = 3 : Satake pair (2, 1), chemical potentials (log 2, 0) ; arccos(3/(2sqrt2)) = i log sqrt2")
rows4 = []
for nm in ("muon", "tau"):
    d = LEP[nm]; p = d["p"]; t = d["t"]; u = d["u"]
    NE = (2 * t) / (1 - 2 * t) + t / (1 - t)
    ward = 3 * u / (1 - 3 * u)
    eis_factor = (1 - t) * (1 - 2 * t)
    P("  %-5s Eisenstein bosonic occupation 2t/(1-2t) + t/(1-t) = %.20f" % (nm, NE))
    P("        Ward response 3u/(1-3u) = 3/(x-3)               = %.20f" % ward)
    P("        (1-t)(1-2t) = %.20f ; 1 - 3u = %.20f ; (1-t)(1-2t)/(1+2t^2) - (1-3u) = %.3e"
      % (eis_factor, 1 - 3 * u, eis_factor / (1 + 2 * t * t) - (1 - 3 * u)))
    P("        arccos(3/(2 sqrt2)) as i log sqrt2 : cosh(log sqrt2) = %.20f  vs 3/(2 sqrt2) = %.20f"
      % (cosh(log(rt2)), 3 / (2 * rt2)))
    rows4.append(dict(name=nm, N_eis=str(NE), ward=str(ward), eis_factor=str(eis_factor),
                      ward_identity_diff=float(eis_factor / (1 + 2 * t * t) - (1 - 3 * u))))
REC["block4"] = rows4

# ==================================================================== (5)
P()
P("(5) HY's OSCILLATOR DEGENERACY (p-1)/2 AT p = 2 AGAINST THE LEPTON STIFFNESS c/log phi")
P("    HY (92)/(105): the p-th fermion appears with degeneracy (p-1)/2 ; at p = 2 this is 1/2,")
P("    which HY flag as needing separate treatment (text below their eq. 105).")
rows5 = []
for nm in ("muon", "tau"):
    d = LEP[nm]; c = RF(d["c"])
    P("  %-5s c = %-8s c/log phi = %.18f ; HY degeneracy (p-1)/2 at p=2 = 0.5 ; ratio = %.15f ; |c/logphi - 1/2| = %.6f"
      % (nm, str(d["c"]), c / logphi, (c / logphi) / RF(0.5), abs(c / logphi - RF(1) / 2)))
    rows5.append(dict(name=nm, c=str(d["c"]), c_over_logphi=str(c / logphi),
                      hy_degeneracy=0.5, ratio=float((c / logphi) / RF(0.5))))
P("  Chapter 10 (vacuum member): c = log phi, c/log phi = 1 exactly (one complex Grassmann multiplet).")
rows5.append(dict(name="alpha", c="log phi", c_over_logphi="1", hy_degeneracy=0.5, ratio=2.0))
REC["block5"] = rows5

with open(os.path.join(OUT, "164_hartnoll_yang_fock_rebuild_and_occupations.txt"), "w") as fh:
    fh.write("\n".join(LINES) + "\n")
with open(os.path.join(OUT, "164_hartnoll_yang_fock_rebuild_and_occupations.json"), "w") as fh:
    json.dump(REC, fh, indent=1, default=str)
P()
P("written: _out/164_hartnoll_yang_fock_rebuild_and_occupations.{txt,json}")
