# Turok notebook 162 (2026-09-07) — copy of thesis receipt `13_engagements_open_conclusions/sage/08_ihara_cycle_statements_audit.sage`; outputs in _out/ under this notebook's name.
#!/usr/bin/env sage
"""
08 — audit of Chapter 13's Ihara-zeta cycle-enumeration statements at 167.
Date: 2026-09-07.

Extends: 10_sm_lagrangian/sage/14_two_nonbacktracking_counts.sage (the two sequences, three
paths each), 11_qm_brandt_arithmetic/sage/163 (the pencil's negative prime count pi_2 = -7 and
the Petersen control), 11_qm_brandt_arithmetic/sage/170 (the directed prime flip-orbit Euler
product for 1/det(I - uB), Bowen-Lanford).

Hypothesis written before the run: (i) N_{B_k} = Tr p_k(B) and the Ihara log-derivative
coefficients agree only at k = 1, so Chapter 13's "log Z_I = sum N_{B_k} u^k / k" is the wrong
pairing; (ii) the Bass prefactor exponent at 167 is (q-1)H/2 = 15/2, not an integer, so
§13.1.34's displayed "zeta^{-1} = det(I - Bu + q u^2 I)" omits a non-integer power of
(1 - u^2); (iii) the LINEAR determinant 1/det(I - uB) IS an Euler product over prime DIRECTED
flip-orbits with nonnegative integer counts.

Computes
(1) the two sequences at 167, two independent paths each.
(2) the prefactor exponent (sum_ij B_ij)/2 - H.
(3) the directed prime-cycle counts pi_d from Moebius inversion, cross-checked against
    (1/d) sum_{e | d} mu(d/e) Tr(B^e), and the Euler product reconstruction.
(4) the pencil's prime counts, with pi_2 = -7.
"""
from sage.all import *
import json, os

OUT = os.path.join(os.path.dirname(os.path.abspath(__file__)), "_out")
os.makedirs(OUT, exist_ok=True)
LINES = []
def P(s=""):
    print(s); LINES.append(str(s))

rec = {}
NMAX = 16
S = PowerSeriesRing(QQ, 't', default_prec=NMAX + 6)
t = S.gen()
Rt = PolynomialRing(QQ, 't'); tt = Rt.gen()

P("=" * 78)
P("08  CHAPTER 13'S IHARA CYCLE STATEMENTS, AUDITED AT 167")
P("=" * 78)

B = BrandtModule(167).hecke_matrix(2)
H = B.nrows()
q = 2
I = identity_matrix(ZZ, H)

# -------------------------------------------------------------------- (1)
# N_{B_k} = Tr p_k(B), p_0 = I, p_1 = B, p_k = B p_{k-1} - q p_{k-2}
pk = [I, B]
for k in range(2, NMAX + 1):
    pk.append(B * pk[k - 1] - q * pk[k - 2])
NB = [ZZ(pk[k].trace()) for k in range(NMAX + 1)]
# second path: [t^k] Tr M(t)^{-1}, M(t) = I - tB + q t^2 I
Mt = (I - tt * B + q * tt**2 * I)
Minv_series = (Mt.change_ring(S)).inverse()
NB2 = [ZZ(Minv_series.trace()[k]) for k in range(NMAX + 1)]

# Ihara count: t d/dt log zeta, zeta^{-1} = (1-t^2)^{r-1} det M(t)
EV = QQ(sum(sum(B[i][j] for j in range(H)) for i in range(H))) / 2 - H     # r - 1
detM = S(Rt(Mt.det()))
logz = -( (EV) * (1 - t**2).log() + detM.log() )
Nk = [None] + [QQ((t * logz.derivative())[k]) for k in range(1, NMAX + 1)]
# second path: Tr T_k(B) + (E-V)(1 + (-1)^k), Chebyshev-T on the MATRIX (exact integers)
Tm = [2 * I, B]
for k in range(2, NMAX + 1):
    Tm.append(B * Tm[k - 1] - q * Tm[k - 2])
Nk2 = [None] + [QQ(Tm[k].trace()) + EV * (1 + (-1)**k) for k in range(1, NMAX + 1)]

P()
P("(1) the two non-backtracking sequences at 167, two independent paths each")
P("      k    N_{B_k}=Tr p_k(B)   [t^k]Tr M(t)^-1   Ihara [t^k] t dlog zeta   Chebyshev-T path")
P("      " + "-" * 88)
same_NB = all(NB[k] == NB2[k] for k in range(NMAX + 1))
same_Nk = all(Nk[k] == Nk2[k] for k in range(1, NMAX + 1))
for k in range(1, 11):
    P("     %3d       %8d          %8d              %10s            %10s"
      % (k, NB[k], NB2[k], Nk[k], Nk2[k]))
P("      paths agree: N_B %s ;  Ihara %s" % (same_NB, same_Nk))
agree_at = [k for k in range(1, NMAX + 1) if QQ(NB[k]) == Nk[k]]
P("      the two SEQUENCES agree only at k = %s" % agree_at)
rec["NB"] = [int(x) for x in NB[:NMAX + 1]]
rec["Nk_ihara"] = [str(Nk[k]) for k in range(1, NMAX + 1)]
rec["paths_agree"] = {"NB": bool(same_NB), "Ihara": bool(same_Nk)}
rec["sequences_agree_at"] = [int(k) for k in agree_at]

# -------------------------------------------------------------------- (2)
P()
P("(2) the Bass prefactor exponent")
P("      sum_ij B_ij = %d ; H = %d ; r - 1 = (sum B)/2 - H = %s   integer: %s"
  % (sum(sum(B[i][j] for j in range(H)) for i in range(H)), H, EV, EV in ZZ))
P("      (q-1)H/2 = %s" % (QQ((q - 1) * H) / 2))
P("      §13.1.34 writes zeta^{-1} = det(I - Bu + q u^2 I) with NO (1-u^2)^{r-1} factor;")
P("      that factor is present and its exponent is not an integer at 167.")
rec["prefactor_exponent"] = str(EV)

# -------------------------------------------------------------------- (3)
P()
P("(3) the LINEAR determinant as an Euler product over prime DIRECTED flip-orbits")
detlin = S(Rt(( I - tt * B).det()))
# Moebius inversion: 1/det(I-uB) = prod_d (1 - u^d)^{-pi_d}
# => -log det = sum_d pi_d * sum_m u^{dm}/m ; coefficient extraction:
# derivation: log(1/det) = sum_{k} Tr(B^k) t^k / k ; and
# sum_d pi_d sum_m t^{dm}/m  => Tr(B^k)/k = sum_{d | k} pi_d * (d/k)  => Tr(B^k) = sum_{d|k} d pi_d
trB = [ZZ((B**k).trace()) for k in range(NMAX + 1)]
pi = [None] * (NMAX + 1)
for d in range(1, NMAX + 1):
    pi[d] = QQ(sum(moebius(d // e) * trB[e] for e in divisors(d))) / d
allint = all(pi[d] in ZZ and pi[d] >= 0 for d in range(1, NMAX + 1))
# reconstruction check
prod = S(1)
for d in range(1, NMAX + 1):
    prod *= (1 - t**d)**(-ZZ(pi[d]))
recon = bool((prod * detlin).truncate(NMAX + 1) == 1)
P("      Tr(B^k), k=1..10 : %s" % [int(trB[k]) for k in range(1, 11)])
P("      pi_d = (1/d) sum_{e|d} mu(d/e) Tr(B^e), d=1..12 : %s"
  % [int(pi[d]) for d in range(1, 13)])
P("      all nonnegative integers: %s ; prod_d (1-t^d)^{-pi_d} = 1/det(I - tB) to O(t^%d): %s"
  % (allint, NMAX + 1, recon))
rec["pi_directed"] = [int(pi[d]) for d in range(1, NMAX + 1)]
rec["pi_directed_nonneg_integers"] = bool(allint)
rec["euler_product_reconstructs"] = bool(recon)

# -------------------------------------------------------------------- (4)
P()
P("(4) the same inversion applied to the PENCIL (the non-backtracking object)")
Nser = [QQ(Nk[k]) for k in range(1, NMAX + 1)]
pip = [None] * (NMAX + 1)
for d in range(1, NMAX + 1):
    pip[d] = QQ(sum(moebius(d // e) * Nser[e - 1] for e in divisors(d))) / d
P("      pi_d for the pencil (prefactor exponent 15/2), d=1..12 : %s"
  % [str(pip[d]) for d in range(1, 13)])
# with the prefactor dropped entirely (Ch13's displayed form)
logz0 = -detM.log()
Nk0 = [QQ((t * logz0.derivative())[k]) for k in range(1, NMAX + 1)]
pip0 = [None] * (NMAX + 1)
for d in range(1, NMAX + 1):
    pip0[d] = QQ(sum(moebius(d // e) * Nk0[e - 1] for e in divisors(d))) / d
P("      pi_d with NO prefactor (the §13.1.34 displayed form), d=1..12 : %s"
  % [str(pip0[d]) for d in range(1, 13)])
P("      negative entries at d = %s" % [d for d in range(1, NMAX + 1) if pip0[d] < 0])
rec["pi_pencil_half"] = [str(pip[d]) for d in range(1, NMAX + 1)]
rec["pi_pencil_noprefactor"] = [str(pip0[d]) for d in range(1, NMAX + 1)]

with open(os.path.join(OUT, "162_ihara_cycle_statements_audit.txt"), "w") as fh:
    fh.write("\n".join(LINES) + "\n")
with open(os.path.join(OUT, "162_ihara_cycle_statements_audit.json"), "w") as fh:
    json.dump(rec, fh, indent=2)
P()
P("written: _out/162_ihara_cycle_statements_audit.{txt,json}")
