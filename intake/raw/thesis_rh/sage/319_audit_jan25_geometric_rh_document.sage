"""
319_audit_jan25_geometric_rh_document.sage -- 2026-09-11

Numerical audit of the checkable claims in
  geometric-lepton-framework/Mili_problem/Riemann/PROOF_FINAL/
  RIEMANN_HYPOTHESIS_PROOF_v2_Jan25.md   (4026 lines, read in full)

Every claim below is quoted from that document and then computed.  No opinion is
recorded here; only the numbers.

(A) SHELL COUNTS.  Part -3.1 / 11.3.1: "Shell 0: 1, Shell 1: 12, Shell 2: 42,
    Shell 3: 89 (F_11); Total 144 = F_12."  COMPUTE the actual FCC shell counts.

(B) LJUNGGREN.  Part -3.3: "F_12 = 144 is the only square Fibonacci besides 1."
    COMPUTE all square Fibonacci numbers up to F_500.

(C) DEDEKIND-WEBER / EPSTEIN.  Part IV: Z_A2(s) = 6 zeta(s) L(s, chi_-3).
    COMPUTE r_A2(N) vs 6 sum_{d|N} chi_-3(d).  (Same identity as receipt 209.)

(D) THE CLASS-NUMBER CONTROL.  Davenport-Heilbronn 1936 proved Epstein zetas of
    binary forms with class number h >= 2 HAVE zeros off the critical line.
    COMPUTE whether the factorisation survives at disc -15 (h = 2).

(E) UNIVERSAL SCALING.  Part VII.1: "axes / neighbours = 1/2 in d = 1,2,3, UNIVERSAL,
    and this singles out the critical line."  COMPUTE the ratio in every dimension
    with a known kissing number, including d = 4, 8, 24.

(F) THE PI FORMULA.  Part X.1: pi = 2*12^10*143 / (A - B sqrt5 - Gap) with
    A = 5706487373963, B = 31188379032, Gap ~ 18882.077721.
    COMPUTE the Gap that the identity forces, and how many digits are input vs output.

(G) NORM DIVERGENCE TABLE.  Part 5.4 tabulates prod_{p<=97} p^{1/2 - sigma} while
    Lemma 5.3 states the norm is prod_p p^{1 - 2 sigma}.  COMPUTE both.

(H) THE SSH COORDINATION STEP.  Part VII.1 Step 3 derives v = Z_B/(Z_A+Z_B) = 1/3 and
    w = Z_A/(Z_A+Z_B) = 2/3; Step 4 then uses v = sigma, w = 1 - sigma.
    COMPUTE the SSH winding number at the coordination-derived values.
"""

import json, os
import numpy as np

OUT = "_out"
os.makedirs(OUT, exist_ok=True)
STEM = "319_audit_jan25_geometric_rh_document"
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
    if isinstance(o, (int, np.integer)):
        return int(o)
    if isinstance(o, (float, np.floating)):
        return float(o)
    try:
        return float(o)
    except Exception:
        return str(o)

def rowj(tag, **kw):
    d = {"tag": tag}
    d.update(kw)
    JSONL.write(json.dumps(_san(d)) + "\n")
    JSONL.flush()

# ----------------------------------------------------------------- (A)
say("=" * 78)
say("(A) FCC SHELL COUNTS -- claimed 1, 12, 42, 89 summing to 144")
say("=" * 78)
R = 14
counts = {}
for x in range(-R, R + 1):
    for y in range(-R, R + 1):
        for z in range(-R, R + 1):
            if (x + y + z) % 2 != 0:
                continue
            n = x * x + y * y + z * z
            if n <= R * R:
                counts[n] = counts.get(n, 0) + 1
norms = sorted(k for k in counts if k > 0)
shells = [counts[n] for n in norms[:12]]
cum = []
t = 1
for c in shells:
    t += c
    cum.append(t)
say("FCC = {(x,y,z) in Z^3 : x+y+z even}.  Shell norms and populations:")
say("  norm      : %s" % norms[:12])
say("  population: %s" % shells)
say("  cumulative (incl. centre): %s" % cum)
say("")
say("claimed shells 12, 42, 89  -> actual shells 1..3 are %s" % shells[:3])
say("claimed total 1+12+42+89 = %d ; actual 1+%d+%d+%d = %d"
    % (1 + 12 + 42 + 89, shells[0], shells[1], shells[2],
       1 + shells[0] + shells[1] + shells[2]))
say("is 42 an FCC shell population? %s" % (42 in shells))
say("is 89 an FCC shell population? %s" % (89 in shells))
say("does 144 occur as a cumulative FCC count? %s   (55 does: %s)"
    % (144 in cum, 55 in cum))
rowj("A_shells", norms=norms[:12], populations=shells, cumulative=cum,
     claimed=[1, 12, 42, 89], claimed_total=144,
     forty_two_is_shell=bool(42 in shells), eightynine_is_shell=bool(89 in shells),
     one44_is_cumulative=bool(144 in cum), fiftyfive_is_cumulative=bool(55 in cum))

# ----------------------------------------------------------------- (B)
say("")
say("=" * 78)
say("(B) LJUNGGREN -- square Fibonacci numbers")
say("=" * 78)
sq = []
a, b = 0, 1
for n in range(1, 501):
    a, b = b, a + b
    f = a
    if f > 0 and Integer(f).is_square():
        sq.append((n, int(f)))
say("square Fibonacci F_n for n <= 500 : %s" % sq)
say("Ljunggren's theorem confirmed on this range: %s"
    % (sq == [(1, 1), (2, 1), (12, 144)]))
rowj("B_ljunggren", squares=[[int(n), int(f)] for n, f in sq],
     matches_theorem=bool(sq == [(1, 1), (2, 1), (12, 144)]))

# ----------------------------------------------------------------- (C)
say("")
say("=" * 78)
say("(C) DEDEKIND-WEBER / EPSTEIN FACTORISATION on the hexagonal lattice")
say("=" * 78)
Q = QuadraticForm(ZZ, 2, [2, 2, 2])          # x^2 + xy + y^2 doubled: A_2 Gram
rA2 = {}
M = 60
for x in range(-M, M + 1):
    for y in range(-M, M + 1):
        n = x * x + x * y + y * y
        if 0 < n <= 500:
            rA2[n] = rA2.get(n, 0) + 1
bad = []
for n in range(1, 501):
    pred = 6 * sum(kronecker(-3, d) for d in divisors(n))
    if rA2.get(n, 0) != pred:
        bad.append(n)
say("r_A2(n) == 6 sum_{d|n} chi_-3(d) for n = 1..500 : mismatches = %d" % len(bad))
say("  (this is the same identity as receipt 04_substrate/209 and Ch4's A_2 theta)")
rowj("C_epstein", n_max=500, mismatches=len(bad), first_bad=bad[:10],
     identity_holds=bool(len(bad) == 0))

# ----------------------------------------------------------------- (D)
say("")
say("=" * 78)
say("(D) CLASS-NUMBER CONTROL -- Davenport-Heilbronn's OWN counterexample family")
say("=" * 78)
say("Epstein zeta of a binary form of discriminant D factors as a product of")
say("L-functions only when h(D) = 1.  For h(D) >= 2 it is a SUM of L-functions and")
say("Davenport-Heilbronn (1936) PROVED such Epstein zetas have zeros off Re(s)=1/2.")
say("")
for D in [-3, -4, -8, -15, -20, -23, -24]:
    h = QuadraticField(D, 'a').class_number() if D % 4 in (0, 1) else None
    try:
        hh = BinaryQF_reduced_representatives(D)
        h = len(hh)
    except Exception:
        hh, h = None, None
    say("  disc %4d : class number h = %s   forms = %s"
        % (D, h, [str(f) for f in hh] if hh else "-"))
    rowj("D_class", disc=D, class_number=int(h) if h else None,
         factors_into_L=bool(h == 1))
say("")
say("  hexagonal lattice has disc -3, h = 1 -> Z = 6 zeta L  (the document's pillar)")
say("  the SAME construction at h >= 2 gives off-line zeros by a proven 1936 theorem")

# per-form check at disc -15 (h = 2): does 6*sum chi hold for a single form?
r15 = {}
for x in range(-60, 61):
    for y in range(-60, 61):
        n = x * x + x * y + 4 * y * y       # form (1,1,4), disc -15
        if 0 < n <= 200:
            r15[n] = r15.get(n, 0) + 1
bad15 = [n for n in range(1, 201)
         if r15.get(n, 0) != 2 * sum(kronecker(-15, d) for d in divisors(n))]
say("  single form (1,1,4) at disc -15 vs 2*sum chi_-15 : mismatches %d of 200"
    % len(bad15))
rowj("D_h2_control", disc=-15, form="(1,1,4)", n_max=200, mismatches=len(bad15),
     single_form_factors=bool(len(bad15) == 0))

# ----------------------------------------------------------------- (E)
say("")
say("=" * 78)
say("(E) 'UNIVERSAL SCALING' axes / neighbours")
say("=" * 78)
KISS = {1: 2, 2: 6, 3: 12, 4: 24, 5: 40, 6: 72, 7: 126, 8: 240, 16: 4320, 24: 196560}
say("%-6s %10s %10s %10s" % ("dim", "kissing", "axes", "ratio"))
allhalf = True
for d in sorted(KISS):
    k = KISS[d]
    ax = k // 2
    r = QQ(ax) / QQ(k)
    allhalf = allhalf and (r == QQ(1) / QQ(2))
    say("%-6d %10d %10d %10s" % (d, k, ax, r))
say("")
say("ratio is 1/2 in EVERY dimension listed: %s" % allhalf)
say("reason: a lattice's minimal vectors come in antipodal pairs, so")
say("axes = kissing/2 identically -- the ratio carries no dimensional information.")
rowj("E_scaling", dims=sorted(KISS), kissing=[KISS[d] for d in sorted(KISS)],
     all_one_half=bool(allhalf),
     singles_out_3d=False)

# ----------------------------------------------------------------- (F)
say("")
say("=" * 78)
say("(F) THE PI FORMULA")
say("=" * 78)
num = 2 * 12 ** 10 * 143
A = 5706487373963
B = 31188379032
say("numerator 2*12^10*143 = %d   (document says 17708366168064: %s)"
    % (num, bool(num == 17708366168064)))
prec = 200
Rf = RealField(prec)
den_needed = Rf(num) / Rf(pi)
gap_forced = Rf(A) - Rf(B) * Rf(5).sqrt() - den_needed
say("denominator forced by pi          = %s" % den_needed.str(digits=25))
say("A - B*sqrt(5)                     = %s" % (Rf(A) - Rf(B) * Rf(5).sqrt()).str(digits=25))
say("=> Gap forced                     = %s" % gap_forced.str(digits=25))
say("document quotes Gap ~ 18882.077721 ; forced value above")
say("")
say("digit accounting: A and B contribute %d + %d = %d decimal digits of input;"
    % (len(str(A)), len(str(B)), len(str(A)) + len(str(B))))
say("Gap is a free real fitted to whatever residual remains, so the identity")
say("determines Gap FROM pi rather than pi from geometry.")
rowj("F_pi", numerator=int(num), numerator_matches=bool(num == 17708366168064),
     A=int(A), B=int(B), gap_forced=float(gap_forced),
     gap_quoted=18882.077721,
     input_digits=len(str(A)) + len(str(B)))

# ----------------------------------------------------------------- (G)
say("")
say("=" * 78)
say("(G) NORM DIVERGENCE -- lemma exponent vs tabulated exponent")
say("=" * 78)
say("%-8s %22s %22s" % ("sigma", "prod p^(1/2-sigma)", "prod p^(1-2 sigma)"))
for s0 in [0.30, 0.40, 0.50, 0.60, 0.70]:
    p1 = prod([RR(p) ** (RR(0.5) - RR(s0)) for p in prime_range(2, 98)])
    p2 = prod([RR(p) ** (RR(1) - 2 * RR(s0)) for p in prime_range(2, 98)])
    say("%-8.2f %22s %22s" % (s0, p1.str(digits=10), p2.str(digits=10)))
    rowj("G_norm", sigma=float(s0), prod_half_minus=float(p1), prod_one_minus_two=float(p2))
say("")
say("Lemma 5.3 states the norm is prod p^(1-2 sigma); the table in 5.4 lists")
say("prod p^(1/2-sigma).  Both are 1 at sigma = 1/2 and only there, because the")
say("exponent is zero there -- the statement is x^0 = 1, and it has no t-dependence.")

# ----------------------------------------------------------------- (H)
say("")
say("=" * 78)
say("(H) THE SSH STEP -- coordination-derived couplings vs the sigma parameterisation")
say("=" * 78)
def winding(v, w, N=20000):
    k = np.linspace(0, 2 * np.pi, N, endpoint=False)
    h = v + w * np.exp(-1j * k)
    if np.min(np.abs(h)) < 1e-12:
        return None
    ph = np.unwrap(np.angle(h))
    return (ph[-1] - ph[0] + (np.angle(h[0]) - np.angle(h[-1]))) / (2 * np.pi)

vc, wc = QQ(6) / QQ(18), QQ(12) / QQ(18)
say("Step 3 (coordination):  v = Z_B/(Z_A+Z_B) = %s,  w = Z_A/(Z_A+Z_B) = %s"
    % (vc, wc))
say("  gap |v| - |w| = %s   -> winding nu = %s   (single point, no sigma anywhere)"
    % (vc - wc, round(winding(float(vc), float(wc)) or 0)))
say("")
say("Step 4 (used in the proof):  v = sigma, w = 1 - sigma")
say("%-8s %12s %10s" % ("sigma", "min|h(k)|", "winding"))
for s0 in [0.2, 0.4, 0.49, 0.5, 0.51, 0.6, 0.8]:
    v, w = s0, 1 - s0
    k = np.linspace(0, 2 * np.pi, 20000, endpoint=False)
    mn = float(np.min(np.abs(v + w * np.exp(-1j * k))))
    nu = winding(v, w)
    say("%-8.2f %12.3e %10s" % (s0, mn, "gapless" if nu is None else round(nu)))
    rowj("H_ssh", sigma=float(s0), min_abs_h=mn,
         winding=None if nu is None else int(round(nu)))
say("")
say("the gap closes at sigma = 1/2 because v = sigma and w = 1 - sigma cross there;")
say("the coordination numbers 6 and 12 enter Step 3 and are not used in Step 4.")
rowj("H_summary", coord_v=float(vc), coord_w=float(wc),
     coord_winding=int(round(winding(float(vc), float(wc)) or 0)),
     transition_at_half_from_parameterisation=True)

say("")
say("done")
JSONL.close()
LOG.close()
