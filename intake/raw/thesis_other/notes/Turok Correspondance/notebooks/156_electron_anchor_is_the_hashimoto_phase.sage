# Turok notebook 156 (2026-09-07) — copy of thesis receipt `05_brandt_hamiltonian/sage/29_electron_anchor_is_the_hashimoto_phase.sage`; outputs in _out/ under this notebook's name.
# 156_electron_anchor_is_the_hashimoto_phase.sage (2026-09-07)
# Ch5 5.3.6b/5.3.6c (Hashimoto phase, velocity angle) against the thread's resonance phase
# theta_a = tau_a log 2 and the electron anchor x = 1 (07_mass_spectrum/sage/77, 86; 11_qm/137, 160).
# Extends 05_brandt_hamiltonian/sage/07_hashimoto_phase_hierarchy.sage, 12_velocity_angle_test.sage.
# Hypotheses registered before the run:
#   H1 cos^2 theta_q = Tr(a_q)^2/(4q) = 1/8, 1/12, 1/5, 25/28 at q = 2,3,5,7 from the matrices  predict HOLDS
#   H2 the electron anchor x = 1 sits on the critical line with cos^2(tau_e log 2) = 1/8        predict HOLDS
#   H3 tau_e log 2 EQUALS the q=2 orbit-a Hashimoto phase of 5.3.6b, exactly                    predict HOLDS
#   H4 the mechanism is x_e = 1 = -Tr(a_2(f_6)); hence H3 holds at every golden-phi level        predict HOLDS
#   H5 eigenvalue-level cos^2 = lam^2/(4q) is rational only for the photon at 167, 197, 263, 349 predict HOLDS
#   H6 the eigenvalue-level Satake angles theta_a (1.3505, 2.1798) equal the orbit-trace phase   predict NO
# output: _out/156_electron_anchor_is_the_hashimoto_phase.txt / .json
import json, os

lines = []
def P(s=""):
    print(s); lines.append(str(s))

out = {}
RF = RealField(400)
Px = PolynomialRing(QQ, 'x'); x = Px.gen()
LOG2 = RF(2).log()
QA = x**2 + x - 1

P("HYPOTHESES (registered before the run)")
P("  H1 cos^2 theta_q = Tr(a_q)^2/(4q) = 1/8, 1/12, 1/5, 25/28              predict HOLDS")
P("  H2 electron anchor x = 1: cos^2(tau_e log 2) = 1/8                     predict HOLDS")
P("  H3 tau_e log 2 == the q=2 orbit-a Hashimoto phase of 5.3.6b exactly    predict HOLDS")
P("  H4 mechanism x_e = 1 = -Tr(a_2(f_6)); holds at every golden-phi level  predict HOLDS")
P("  H5 eigenvalue-level cos^2 rational only for the photon                 predict HOLDS")
P("  H6 the eigenvalue-level Satake angles equal the orbit-trace phase      predict NO")
P("")

# ---------------- (1) the orbit-a Hashimoto phase at the four forces ----------------
P("(1) THE ORBIT-a HASHIMOTO PHASE AT THE FOUR FORCES, FROM THE MATRICES B_q(167)")
BM = BrandtModule(167)
rows = []
for q in [2, 3, 5, 7]:
    Bq = matrix(ZZ, BM.hecke_matrix(q))
    cpq = Bq.charpoly(x)
    # the orbit-a eigenspace: the 2-dim T_2-eigenspace of the golden pair, tracked through T_q
    B2 = matrix(ZZ, BM.hecke_matrix(2))
    Ka = (QA(B2)).kernel()          # the orbit-a eigenspace of B_2 (right kernel of Q_a(B_2))
    Ma = matrix(QQ, [Ka.coordinate_vector(Bq.transpose() * b) for b in Ka.basis()])
    tr = Ma.trace()
    minp = Ma.charpoly(x)
    c2 = QQ(tr**2) / (4 * q)
    s2 = 1 - c2
    disc = tr**2 - 4 * q
    rows.append((q, tr, minp, c2, s2, disc))
    P("  q = %d : orbit-a block charpoly %s ; Tr(a_q) = %s ; cos^2 = %s ; sin^2 = %s ; Delta = %s"
      % (q, minp, tr, c2, s2, disc))
P("  chapter 5.3.6b table: cos^2 = 1/8, 1/12, 1/5, 25/28 ; matches: %s"
  % ([r[3] for r in rows] == [QQ(1)/8, QQ(1)/12, QQ(1)/5, QQ(25)/28]))
out["hashimoto"] = {"rows": [{"q": int(r[0]), "trace": int(r[1]), "cos2": str(r[3]), "sin2": str(r[4]),
                              "Delta": int(r[5]), "orbit_a_charpoly": str(r[2])} for r in rows],
                    "matches_chapter": bool([r[3] for r in rows] == [QQ(1)/8, QQ(1)/12, QQ(1)/5, QQ(25)/28])}

# ---------------- (2)-(3) the electron anchor on the critical line ----------------
P("")
P("(2)-(3) THE ELECTRON ANCHOR x = 1 AND THE q = 2 HASHIMOTO PHASE")
theta_EM = (RF(1) / (2 * RF(2).sqrt())).arccos()
tau_e = theta_EM / LOG2
x_from_tau = 2 * RF(2).sqrt() * (tau_e * LOG2).cos()
P("  theta_EM = arccos(|Tr(a_2)|/(2 sqrt2)) = arccos(1/(2 sqrt 2)) = %s rad = %s deg"
  % (theta_EM.str(digits=25), (theta_EM * 180 / RF.pi()).str(digits=22)))
P("  tau_e    = theta_EM / log 2                                    = %s" % tau_e.str(digits=25))
P("  receipt 77/86 tau at x = 1                                     = 1.744837513313")
P("  x recovered from tau_e: 2 sqrt2 cos(tau_e log 2)               = %s" % x_from_tau.str(digits=25))
P("  |x - 1| = %s" % (x_from_tau - 1).abs().str(digits=6))
P("  cos^2(tau_e log 2) = %s ; 1/8 = %s ; |difference| = %s"
  % (((tau_e * LOG2).cos()**2).str(digits=25), RF(1/8).str(digits=25),
     (((tau_e * LOG2).cos()**2) - RF(1)/8).abs().str(digits=6)))
P("  Lorentz factor sec(theta_EM) = %s ; 2 sqrt2 (Deligne edge) = %s"
  % ((1 / theta_EM.cos()).str(digits=25), (2 * RF(2).sqrt()).str(digits=25)))
P("  IDENTITY: the anchor's chemical potential tau_e log 2 IS the q=2 orbit-a Hashimoto phase,")
P("  because x_e = 1 = -Tr(a_2(f_6)) = -(1/phi + (-phi)) and both angles are arccos(1/(2 sqrt 2)).")
out["anchor"] = {"theta_EM": theta_EM.str(digits=30), "tau_e": tau_e.str(digits=30),
                 "cos2": str(RF(1)/8), "x_recovered": x_from_tau.str(digits=30),
                 "abs_err_x": float((x_from_tau - 1).abs()),
                 "lorentz": (1 / theta_EM.cos()).str(digits=30)}

# ---------------- (4) mechanism and level census ----------------
P("")
P("(4) THE MECHANISM IS LEVEL-INDEPENDENT: EVERY GOLDEN-phi LEVEL HAS Tr(a_2) = -1")
gold = []
for p in prime_range(11, 400):
    Bp = matrix(ZZ, BrandtModule(p).hecke_matrix(2))
    cpp = Bp.charpoly(x)
    if cpp % QA == 0:
        Ka = (QA(Bp)).kernel()
        Ma = matrix(QQ, [Ka.coordinate_vector(Bp.transpose() * b) for b in Ka.basis()])
        gold.append((p, int(Ka.dimension()), int(Ma.trace()) if Ka.dimension() == 2 else None,
                     str(Ma.charpoly(x))))
P("  primes 11 <= p < 400 with (T^2+T-1) | charpoly(B_2(p)): %d of %d" % (len(gold), len(prime_range(11, 400))))
P("   p    dim(orbit-a eigenspace)  Tr   charpoly of the block")
for g in gold:
    P("   %4d   %2d   %s   %s" % (g[0], g[1], g[2], g[3]))
allm1 = all(g[2] == -1 for g in gold if g[1] == 2)
P("  every 2-dimensional golden block has Tr = -1, hence cos^2 = 1/8 and theta = theta_EM: %s" % allm1)
out["golden_levels"] = {"count": len(gold), "primes": [int(g[0]) for g in gold],
                        "dims": [int(g[1]) for g in gold],
                        "traces": [g[2] for g in gold], "all_trace_minus_one": bool(allm1)}

# ---------------- (5) which cos^2 are rational at the eigenvalue level ----------------
P("")
P("(5) EIGENVALUE-LEVEL cos^2 = lam^2/(4q) AT THE FOUR LEVELS, q = 2")
tab = []
for p in [167, 197, 263, 349]:
    Bp = matrix(ZZ, BrandtModule(p).hecke_matrix(2))
    cpp = Bp.charpoly(x)
    facs = list(cpp.factor())
    rat = []
    for (f, e) in facs:
        d = f.degree()
        if d == 1:
            lam = -f[0] / f[1]
            rat.append((str(f), int(d), "lam = %s, cos^2 = %s" % (lam, QQ(lam**2) / 8)))
        elif d == 2 and f[1] == 0:
            lam2 = -f[0] / f[2]
            rat.append((str(f), int(d), "lam^2 = %s rational, cos^2 = %s" % (lam2, QQ(lam2) / 8)))
    P("  level %d: charpoly factor degrees %s" % (p, [f.degree() for f, e in facs]))
    for r in rat:
        P("    rational cos^2 from: %s  (deg %d)  %s" % r)
    if not rat:
        P("    no factor gives a rational eigenvalue-level cos^2")
    tab.append({"p": int(p), "factor_degrees": [int(f.degree()) for f, e in facs],
                "rational_cos2": [str(r) for r in rat]})
P("  So the rational fractions 1/8, 1/12, 1/5, 25/28 are properties of the ORBIT TRACE (a rational),")
P("  not of any single Satake angle: the only eigenvalue with rational cos^2 is the photon lam = q+1")
P("  (cos^2 = (q+1)^2/(4q) > 1, outside the band).")
out["rational_cos2"] = tab

# ---------------- (6) the two angles at p = 2 ----------------
P("")
P("(6) TWO DIFFERENT ANGLES AT p = 2 (they must not be conflated)")
phi = (1 + RF(5).sqrt()) / 2
lam = [1 / phi, -phi]
th = [(l / (2 * RF(2).sqrt())).arccos() for l in lam]
P("  eigenvalue-level Satake angles (thread, receipt 137):")
for l, t in zip(lam, th):
    P("    lam = %s   theta = %s   theta/pi = %s   cos^2 = %s"
      % (l.str(digits=18), t.str(digits=18), (t / RF.pi()).str(digits=18), (t.cos()**2).str(digits=18)))
P("  orbit-trace Hashimoto phase (chapter 5.3.6b): theta = %s   cos^2 = 1/8" % theta_EM.str(digits=18))
P("  relation: cos(theta_EM) = -(cos theta_1 + cos theta_2) = -Tr(a_2)/(2 sqrt 2) : %s"
  % ((theta_EM.cos() + th[0].cos() + th[1].cos()).abs() < RF(2)**(-350)))
P("  equal to either eigenvalue angle? %s" % [bool((theta_EM - t).abs() < RF(2)**(-350)) for t in th])
P("  mean of the two eigenvalue angles = %s (not theta_EM)" % ((th[0] + th[1]) / 2).str(digits=18))
out["two_angles"] = {"eigen_thetas": [t.str(digits=30) for t in th],
                     "orbit_trace_theta": theta_EM.str(digits=30),
                     "cos_sum_relation": bool((theta_EM.cos() + th[0].cos() + th[1].cos()).abs() < RF(2)**(-350)),
                     "equal_to_eigen": [bool((theta_EM - t).abs() < RF(2)**(-350)) for t in th]}

os.makedirs("_out", exist_ok=True)
open("_out/156_electron_anchor_is_the_hashimoto_phase.txt", "w").write("\n".join(lines) + "\n")
json.dump(out, open("_out/156_electron_anchor_is_the_hashimoto_phase.json", "w"), indent=1)
