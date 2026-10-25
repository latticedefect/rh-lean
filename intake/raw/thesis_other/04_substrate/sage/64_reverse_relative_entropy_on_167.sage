# 64_reverse_relative_entropy_on_167.sage  (2026-09-06)
# The reverse relative entropy of Ch4 section 4.5.2d, evaluated on B_2(167).
#   R(f) = - sum_i pi_i log f_i,  sum_i pi_i f_i = 1,  fdot_j = sum_i P_ji (f_i - f_j),
#   claimed dissipation  dR/dt = -(1/2) sum_ij c_ij (f_i - f_j)^2 / (f_i f_j),  c_ij = pi_i P_ij.
# Blocks:
#  (1) the stationary measure of P = B/3 and reversibility (c_ij = c_ji);
#  (2) the dissipation identity checked exactly at random densities;
#  (3) R(t) along the heat flow, against the Nash entropy N(t), Fisher information I(t) and
#      W(t) = t I(t) + N(t) of receipt experiments/sage/ch04_substrate/236g_munch_W_entropy.sage,
#      in that receipt's own convention (u = column of exp(-tL)) and in the probability convention
#      (p = row of exp(-tL));
#  (4) the exact relation between the Nash entropy and the forward/reverse divergences.
import json, os
from sage.all import *

HERE = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.join(HERE, "_out")
os.makedirs(OUT, exist_ok=True)
R200 = RealField(200)
rec = {}

B = matrix(QQ, BrandtModule(167).hecke_matrix(2))
n = B.nrows()
P = B / 3
ones = vector(QQ, [1] * n)

print("=" * 78)
print("(1) THE STATIONARY MEASURE AND REVERSIBILITY")
print("  row sums of P: %s" % set(P * ones))
print("  column sums of B: %s" % sorted(set(sum(B[i, j] for i in range(n)) for j in range(n))))
K = (P.transpose() - identity_matrix(QQ, n)).right_kernel()
pi = K.basis()[0]
pi = pi / sum(pi)
print("  stationary pi (normalised): %s" % list(pi))
print("  pi P = pi : %s" % (pi * P == pi))
inv = [1 / x for x in pi]
inv = [x / min(inv) for x in inv]
print("  1/pi normalised to its minimum (= the Brandt weights w_i = |Aut|/2): %s" % inv)
c = matrix(QQ, n, n, lambda i, j: pi[i] * P[i, j])
print("  c_ij = pi_i P_ij symmetric (reversibility): %s" % (c == c.transpose()))
rec["pi"] = [str(x) for x in pi]
rec["weights"] = [str(x) for x in inv]
rec["reversible"] = bool(c == c.transpose())

print("=" * 78)
print("(2) THE DISSIPATION IDENTITY, EXACT")
set_random_seed(1)
ok = True
for trial in range(5):
    f = vector(QQ, [QQ(randint(1, 40)) for _ in range(n)])
    f = f / sum(pi[i] * f[i] for i in range(n))
    fdot = vector(QQ, [sum(P[j, i] * (f[i] - f[j]) for i in range(n)) for j in range(n)])
    lhs = -sum(pi[j] * fdot[j] / f[j] for j in range(n))
    rhs = -sum(c[i, j] * (f[i] - f[j]) ** 2 / (f[i] * f[j]) for i in range(n) for j in range(n)) / 2
    print("  trial %d : sum pi f = %s ; dR/dt = %s ; -(1/2) sum c (f_i-f_j)^2/(f_i f_j) = %s ; equal: %s"
          % (trial, sum(pi[i] * f[i] for i in range(n)), lhs, rhs, lhs == rhs))
    ok = ok and (lhs == rhs)
print("  identity exact at all trials: %s" % ok)
rec["dissipation_identity_exact"] = bool(ok)

print("=" * 78)
print("(3) R(t) ALONG THE HEAT FLOW, AGAINST N(t), I(t), W(t)")
Pr = matrix(RDF, P)
L = identity_matrix(RDF, n) - Pr
v0 = 0
piR = vector(RDF, [float(x) for x in pi])
print("  starting vertex %d ; L = I - P ; u_col = exp(-tL)[:,v0] (the 236g convention) ; p_row = exp(-tL)[v0,:]" % v0)
print("   t        sum u_col     N_col=sum u log u   I_col        W_col=tI+N     sum p_row   R(t)=-sum pi log f   D(p||pi)")
rows = []
for t in [0.25, 0.5, 1.0, 2.0, 4.0, 8.0, 16.0, 32.0]:
    Kmat = (-t * L).exp()
    ucol = vector(RDF, [Kmat[v, v0] for v in range(n)])
    prow = vector(RDF, [Kmat[v0, v] for v in range(n)])
    Ncol = sum(ucol[v] * log(RDF(ucol[v])) for v in range(n) if ucol[v] > 1e-30)
    Icol = RDF(0)
    for v in range(n):
        if ucol[v] <= 1e-30:
            continue
        g = RDF(0)
        for w in range(n):
            if Pr[v, w] > 1e-15 and ucol[w] > 1e-30:
                g += Pr[v, w] * (log(RDF(ucol[w])) - log(RDF(ucol[v]))) ** 2
        Icol += ucol[v] * g / 2
    Wcol = t * Icol + Ncol
    f = vector(RDF, [prow[i] / piR[i] for i in range(n)])
    Rt = -sum(piR[i] * log(f[i]) for i in range(n))
    Dfwd = sum(prow[i] * log(prow[i] / piR[i]) for i in range(n))
    print("  %-8s %-13.9f %-19.9f %-12.9f %-14.9f %-11.9f %-20.12f %.12f"
          % (t, sum(ucol), Ncol, Icol, Wcol, sum(prow), Rt, Dfwd))
    rows.append(dict(t=float(t), sum_u_col=float(sum(ucol)), N_col=float(Ncol), I_col=float(Icol),
                     W_col=float(Wcol), sum_p_row=float(sum(prow)), R=float(Rt), D_forward=float(Dfwd)))
rec["flow"] = rows
print("  R(t) non-increasing: %s" % all(rows[k + 1]["R"] <= rows[k]["R"] + 1e-12 for k in range(len(rows) - 1)))
print("  W_col(t) non-increasing: %s" % all(rows[k + 1]["W_col"] <= rows[k]["W_col"] + 1e-12 for k in range(len(rows) - 1)))
print("  D_forward(t) non-increasing: %s" % all(rows[k + 1]["D_forward"] <= rows[k]["D_forward"] + 1e-12 for k in range(len(rows) - 1)))

print("=" * 78)
print("(4) THE NASH ENTROPY IN DIVERGENCE FORM")
print("  for the probability convention p = pi f :  sum_i p_i log p_i = D(p||pi) + sum_i p_i log pi_i")
for r in rows[:4]:
    t = r["t"]
    Kmat = (-t * L).exp()
    prow = vector(RDF, [Kmat[v0, v] for v in range(n)])
    Nrow = sum(prow[i] * log(prow[i]) for i in range(n))
    Dfwd = sum(prow[i] * log(prow[i] / piR[i]) for i in range(n))
    lin = sum(prow[i] * log(piR[i]) for i in range(n))
    print("   t = %-6s  N_row = %-18.12f  D(p||pi) = %-18.12f  <log pi>_p = %-18.12f  sum = %.12f"
          % (t, Nrow, Dfwd, lin, Dfwd + lin))
print("  pi is not uniform on B_2(167) (the two CM cells carry 2/|Aut|), so <log pi>_p moves with t")
json.dump(rec, open(os.path.join(OUT, "64_reverse_relative_entropy_on_167.json"), "w"), indent=1)
print("=" * 78)
print("written: _out/64_reverse_relative_entropy_on_167.json")
