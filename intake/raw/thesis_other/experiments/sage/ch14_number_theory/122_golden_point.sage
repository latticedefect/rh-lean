# -*- coding: utf-8 -*-
"""
122_golden_point.sage -- THE GOLDEN POINT (Claude, 2026-06-13; Tom: "build the
golden point"). The named-next construction from receipt 121 (THE GOLDEN RANK).

CONTEXT (the full ch14 read -- the complementary bindings):
 - 096-099 (Mazur's 83): orbit-b (wild, K12) carries the photon's integral
   Eisenstein congruence mod 83 (the matter sector's mod-83 copy of the photon
   eigensystem); inseparability theorem (099: sigma-localization costs n_p=83
   integrally). The congruence = the integral/torsion binding.
 - 121 (THE GOLDEN RANK): orbit-a (golden, Q(sqrt5), T^2+T-1) carries the
   MORDELL-WEIL RANK: L(f_a,1)=0 exact, L'(f_a,1)=0.8196 != 0, analytic rank
   EXACTLY 1 per embedding. Complementary: congruence in wild, rank in gold.
 - THE GOLDEN POINT = construct the Heegner/Gross-Zagier point realizing that
   rank: a canonical point of infinite order on the golden abelian surface A_a
   (GL2-type, real multiplication by Q(sqrt5)), the matter sector's own variety.

THE CONSTRUCTION (Gross-Zagier + Kolyvagin-Logachev/Zhang for GL2-type):
 pick imaginary quadratic K=Q(sqrt D) with the HEEGNER HYPOTHESIS (every prime
 | N=167 splits in K  <=>  167 split  <=>  kronecker(D,167)=+1). The natural
 quaternionic field Q(sqrt-7) has 167 INERT (disqualified). Then
   L(f_a/K,s) = L(f_a,s) * L(f_a (x) chi_D, s),
 and admissibility forces FE sign of L(f_a/K) = -1 (odd). Since f_a is odd
 (sign -1), the twist L(f_a (x) chi_D) is EVEN (sign +1) => generically !=0.
 Gross-Zagier:  L'(f_a/K,1) = c * hhat(y_K),  c>0, and
   L'(f_a/K,1) = L'(f_a,1) * L(f_a (x) chi_D, 1)
 so L'(f_a,1)!=0 (121) and twist!=0 => hhat(y_K) > 0 => y_K NON-TORSION:
 THE GOLDEN POINT exists, infinite order, per embedding. Kolyvagin-Logachev/
 Zhang: analytic rank 1 + non-torsion Heegner point => Mordell-Weil rank
 EXACTLY 1 per embedding, Sha finite => rank A_a(Q) = 2.

REGISTERED PREDICTIONS (before the run):
 P1 (admissibility, EXACT): kronecker(-7,167) = -1 (Q(sqrt-7) inert,
    disqualified -- the natural quaternionic field can't be the Heegner field);
    kronecker(-20,167)=+1 (Q(sqrt-5), the golden twin, SPLIT, admissible).
 P2 (the sign, EXACT): for every admissible imaginary D, the twist root number
    eps(f_a (x) chi_D) = sign(D)*kronecker(D,167)*eps(f_a) = (-1)(+1)(-1) = +1
    EVEN => central value generically NONZERO. (eps(f_a) = -w_167 = -1.)
 P3 (THE GOLDEN POINT, numeric): for the golden twin K=Q(sqrt-5) (D=-20),
    L(f_a (x) chi_-20, 1) != 0 per embedding => the product
    L'(f_a,1)*L(f_a (x) chi,1) != 0 => hhat(y_K) > 0 => NON-TORSION. Compute
    the same for the h=1 Heegner fields (-43,-67,-163, cleanest construction),
    the congruence prime (-83), let the data name the canonical field
    (registered-question discipline, 075b).
 P4 (rank, theorem-composition): analytic rank 1 per embedding => rank A_a(Q)
    = 2 (Kolyvagin-Logachev/Zhang), Sha finite.
 CONTROL: orbit-b (wild) has L(f_b,1)=0.8826 != 0 (rank 0) => NO Heegner point
    => complements its mod-83 congruence-carrier role (096). No golden split at
    197/263 => the rank construction is 167-golden-specific.
KILLS:
 K1: all admissible twists vanish => no Heegner point reaches A_a (would
     contradict the forced even sign P2).
 K2: L'(f_a,1) computes to 0 => contradicts 121 (rail R1).
RAILS:
 R1: reproduce 121 with an INDEPENDENT pipeline (Dokchitser on f_a):
     L(f_a,1)=0, L'(f_a,1)=0.8196 per embedding.
 R2: Dokchitser FE self-consistency < 1e-6 for every L built (conductor/eps).
TIER: admissibility + sign = exact arithmetic; the twist L-values =
 computation-grade numerics; existence + infinite order + rank = THEOREM-grade
 by Gross-Zagier + Kolyvagin-Logachev/Zhang composition on verified inputs
 (a genuine construction, NOT a 032-standing verified-height consistency claim).
"""
import json

results = {"P": {}, "rails": {}, "admissibility": {}, "twists": {}, "control": {}}

PREC = 13  # digits for Dokchitser (ample for nonvanishing; cuts num_coeffs vs PREC=30)

# ---------- the newforms at 167 ----------
print("="*70)
print("orbit anatomy at level 167")
print("="*70)
nfs = Newforms(167, 2, names='a')
fa = None; fb = None
for f in nfs:
    d = f.hecke_eigenvalue_field().absolute_degree()
    print("  newform: Hecke field degree %d" % d)
    if d == 2:  fa = f
    if d == 12: fb = f
assert fa is not None, "orbit-a (dim 2) not found"
K5 = fa.hecke_eigenvalue_field()
print("  orbit-a Hecke field:", K5.defining_polynomial(), "| disc =", K5.discriminant())
embs = K5.embeddings(RealField(120))
print("  Q(sqrt5) real embeddings:", len(embs))

# ---------- coefficient cache (per embedding, real) ----------
NMAX = 9000   # covers golden twin (-20), h=1 Heegner nums (-43,-67), congruence
              # prime (-83); -163 (degenerate, ~17.3k coeffs) defers to a final run
print("\ncomputing q-expansion of orbit-a to %d terms ..." % NMAX)
qa = fa.q_expansion(NMAX+1)
ca_K = qa.padded_list(NMAX+1)         # [a_0..a_NMAX] in K5, a_0=0, a_1=1
acoeffs = []                          # acoeffs[e][n] = emb_e(a_n) in RR
for e, emb in enumerate(embs):
    acoeffs.append([RealField(120)(emb(c)) for c in ca_K])
print("  done. a_2 per embedding:", [RealField(20)(acoeffs[e][2]) for e in range(len(embs))])

# orbit-b central value (control) -- via the Newform lseries (121's route)
try:
    Lb = fb.lseries(embedding=0)
    vb = Lb(1)
    results["control"]["Lb_1"] = str(vb)
    print("  CONTROL orbit-b L(f_b,1) =", RealField(30)(vb), " (!=0 => rank 0, no Heegner pt)")
except Exception as ex:
    print("  [orbit-b lseries failed: %s]" % ex)

# ---------- Dokchitser builder for L(f_a^emb (x) chi_D, s) ----------
def build_L(e, D):
    """Dokchitser L(f_a^{emb e} (x) chi_D, s); D fundamental disc, gcd(D,167)=1
       (D=1 => untwisted f_a). Returns (L, eps, Mcond, fe_err, n_needed)."""
    M = 167 * (D*D if D != 1 else 1)
    if D == 1:
        eps = Integer(-1)                       # eps(f_a) = -w_167 = -1 (121)
    else:
        eps = Integer(sign(D) * kronecker(D, 167) * (-1))
    L = Dokchitser(conductor=M, gammaV=[0, 1], weight=2, eps=eps, prec=PREC)
    n_needed = L.num_coeffs()
    if n_needed > NMAX:
        return None, eps, M, None, n_needed     # signal: needs deeper q-expansion
    if D == 1:
        coeffs = [acoeffs[e][n] for n in range(1, n_needed+1)]
    else:
        coeffs = [acoeffs[e][n] * kronecker(D, n) for n in range(1, n_needed+1)]
    L.init_coeffs(coeffs)
    fe_err = float(abs(L.check_functional_equation()))
    return L, eps, M, fe_err, n_needed

# ---------- R1: untwisted rail (reproduce 121 independently) ----------
print("\n" + "="*70)
print("R1  untwisted rail (independent Dokchitser pipeline vs receipt 121)")
print("="*70)
for e in range(len(embs)):
    L, eps, M, fe, nn = build_L(e, 1)
    v1 = L(1); d1 = L.derivative(1, 1)
    print("  emb %d: eps=%+d  M=%d  FEerr=%.1e  ncoeff=%d | L(f_a,1)=%s  L'(f_a,1)=%s"
          % (e, eps, M, fe, nn, RealField(25)(v1), RealField(25)(d1)))
    results["rails"]["emb%d_L1" % e] = str(RealField(25)(v1))
    results["rails"]["emb%d_Lp1" % e] = str(RealField(25)(d1))
    results["rails"]["emb%d_FEerr" % e] = fe

# ---------- P1/P2: admissibility + forced even sign (exact arithmetic) ----------
print("\n" + "="*70)
print("P1/P2  Heegner admissibility at 167 + the forced even twist sign")
print("="*70)
# fundamental discriminants: quaternionic field, golden twin, h=1 Heegner nums,
# congruence prime, and a few inert controls
cands = [-3,-4,-7,-8,-11,-20,-43,-67,-83,-163]
notes = {-7:"quaternionic field Q(sqrt-7) [the natural one]",
         -20:"Q(sqrt-5) GOLDEN TWIN",
         -43:"h=1 Heegner number", -67:"h=1 Heegner number",
         -83:"congruence prime (orbit-b mod-83, 096)",
         -163:"largest Heegner number; degenerate prime (why-167-not-163)"}
admissible = []
for D in cands:
    if not Integer(D).is_fundamental_discriminant():
        continue
    k = kronecker(D, 167)
    eps_tw = Integer(sign(D) * k * (-1))    # the forced twist root number
    adm = (k == 1)
    if adm: admissible.append(D)
    results["admissibility"][str(D)] = {"kron": int(k), "eps_twist": int(eps_tw),
                                        "admissible": bool(adm)}
    tag = "SPLIT/admissible " if adm else "INERT/disqualified"
    print("  D=%4d  (D/167)=%+d  %s  eps_twist=%+d %s   %s"
          % (D, k, tag, eps_tw, "EVEN" if eps_tw==1 else "odd ", notes.get(D,"")))
# assertions: the registered exact facts
assert kronecker(-7, 167) == -1, "P1 FAIL: Q(sqrt-7) should be inert"
assert kronecker(-20, 167) == 1, "P1 FAIL: Q(sqrt-5) should be split"
for D in admissible:
    assert Integer(sign(D)*kronecker(D,167)*(-1)) == 1, "P2 FAIL: admissible twist not even"
print("  P1 OK (sqrt-7 inert, sqrt-5 split) ; P2 OK (every admissible twist is EVEN-sign)")
results["P"]["P1"] = True; results["P"]["P2"] = True

# ---------- P3: the twist central values => the golden point ----------
print("\n" + "="*70)
print("P3  L(f_a (x) chi_D, 1) for the admissible framework fields => GZ height")
print("="*70)
Lp1 = {e: float(build_L(e, 1)[0].derivative(1,1)) for e in range(len(embs))}  # L'(f_a,1) per emb
golden_point = False
for D in admissible:
    row = {"twist_L1": {}, "gz_product": {}, "FEerr": {}, "ncoeff": {}, "deferred": False}
    print("  --- D=%d  (%s) ---" % (D, notes.get(D,"")))
    nonzero_all = True
    for e in range(len(embs)):
        L, eps, M, fe, nn = build_L(e, D)
        if L is None:
            print("    emb %d: DEFERRED (needs %d coeffs > NMAX=%d -- follow-up)" % (e, nn, NMAX))
            row["deferred"] = True; nonzero_all = False; continue
        v = float(L(1))
        prod = Lp1[e] * v               # = L'(f_a/K,1)_emb, prop to hhat(y_K)
        row["twist_L1"]["emb%d" % e] = v
        row["gz_product"]["emb%d" % e] = prod
        row["FEerr"]["emb%d" % e] = fe
        row["ncoeff"]["emb%d" % e] = nn
        if abs(v) < 1e-4: nonzero_all = False
        print("    emb %d: eps=%+d FEerr=%.1e ncoeff=%4d | L(f_a(x)chi,1)=%+.6f  GZ-prod L'(f_a,1)*twist=%+.6f"
              % (e, eps, fe, nn, v, prod))
    row["nonvanishing"] = bool(nonzero_all and not row["deferred"])
    if row["nonvanishing"]:
        golden_point = True
        print("    => twist NONZERO both embeddings => hhat(y_K) != 0 => NON-TORSION (golden point on A_a)")
    results["twists"][str(D)] = row

results["P"]["P3_golden_point_exists"] = bool(golden_point)
results["P"]["P4_rank_A_a_Q"] = 2 if golden_point else None

# ---------- verdict ----------
print("\n" + "="*70)
print("VERDICT")
print("="*70)
nz_fields = [D for D in admissible if results["twists"].get(str(D),{}).get("nonvanishing")]
print("  admissible Heegner fields (167 split):", admissible)
print("  fields with NONVANISHING twist (=> golden point realized):", nz_fields)
if golden_point:
    print("  P3 LANDED: the GOLDEN POINT exists -- a non-torsion point of infinite")
    print("    order on the golden abelian surface A_a, per embedding.")
    print("  P4: analytic rank 1 per embedding => rank A_a(Q) = 2 (Kolyvagin-Logachev/")
    print("    Zhang), Sha finite. Matter's trapped state exists as a rational point.")
else:
    print("  K1 fired? no admissible twist nonvanishing in the tested set -- inspect.")

with open('_out/122_golden_point.json', 'w') as fh:
    json.dump(results, fh, indent=1, default=str)
print("\n[JSON -> _out/122_golden_point.json]")
