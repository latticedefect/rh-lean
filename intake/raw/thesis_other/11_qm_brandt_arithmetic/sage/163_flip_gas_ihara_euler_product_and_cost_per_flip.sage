# 163_flip_gas_ihara_euler_product_and_cost_per_flip.sage  (2026-09-06)
# Test C(f).  The flip graph's own gas, in flip counts (cost per flip -log u = n log phi), against
# Chapter 11 section 11.5.1 / 11.6.8e (path integral = Ihara zeta, receipt 41) and Ch5 section 5.5.5
# Theorem 1.6.K.  Standing on receipts 41 (det(I - uB + 2u^2 I) and the Ramanujan poles),
# 14_number_theory/rh_proof/scripts/05_ihara_roots.sage (same determinant, no prefactor),
# 77 (the change of variable u = t/(1+2t^2)), 92/103 (odd sector).
#  (i)   the handshake test on the level-167 flip multigraph; N_m by two independent methods
#        (log-derivative of the determinant; the non-backtracking recursion A_m); Moebius inversion
#        to prime-cycle counts pi_m; the Euler product prod (1 - u^m)^{-pi_m} to order 20;
#        the Theorem 1.6.K factorisation (1-u)(1-2u) prod_f (1 - a_f u + 2u^2) as an exact polynomial identity;
#        the (1 - u^2)^{r-1} prefactor of the Bass-Hashimoto formula quoted in Ch5 5.5.5.
#  (ii)  det(I - uB) with u = t/(1+2t^2) against det(I - tB + 2t^2 I)/(1+2t^2)^H at 167, 263, 349, exact in QQ[t].
#  (iii) cost per flip: -log u = n log phi against the Perron entropy log 3, at the muon and tau roots;
#        the golden sector's own term -log(1 + u - u^2).
import json, os
HERE = os.path.dirname(os.path.abspath(__file__)); OUT = os.path.join(HERE, "_out"); os.makedirs(OUT, exist_ok=True)
lines = []
def P(s=""):
    print(s); lines.append(str(s))
R = RealField(220)
rec = {"date": "2026-09-06"}

# =========================== (i)
P("(i) THE FLIP GRAPH'S GAS AT 167")
Bm = BrandtModule(167); B = Bm.hecke_matrix(2); H = B.nrows(); q = 2
wts = list(Bm.monodromy_weights())
A = B*diagonal_matrix(QQ, wts)
P("  B out-degree (row sums) = %s ; B symmetric: %s ; Brandt weights w = %s"
  % (sorted(set(sum(B[i,j] for j in range(H)) for i in range(H))), B == B.transpose(), wts))
P("  A = B diag(w) symmetric: %s ; A diagonal = %s" % (A == A.transpose(), [int(A[i,i]) for i in range(H)]))
P("  A row sums (weighted degrees) = %s" % [int(sum(A[i,j] for j in range(H))) for i in range(H)])
P("  handshake: sum of out-degrees = %d = 3*15 (odd), so no undirected 3-regular multigraph on 15 vertices exists"
  % (3*H))
P("  vertices with weight > 1 (extra automorphisms): %s" % [i for i in range(H) if wts[i] > 1])

# --- the three walk-count conventions and the determinant
prec = 21
Ru.<u> = PowerSeriesRing(QQ, default_prec=prec+1)
up = polygen(QQ, 'up')
Zinv_poly = (identity_matrix(up.parent(), H) - up*B + q*up^2*identity_matrix(up.parent(), H)).det()
Zinv = Ru(Zinv_poly.list()) + O(u^(prec+1))
Dser = (-u*Zinv.derivative()/Zinv).add_bigoh(prec+1)
Dm = [QQ(Dser[m]) for m in range(1, prec)]

def cheb_traces(M, qq, mmax):          # receipt 41 / Ch11 11.6.8e-f: p_0 = I, p_1 = M, p_m = M p_{m-1} - q p_{m-2}
    n = M.nrows(); p0 = identity_matrix(QQ, n); p1 = matrix(QQ, M); out = [p1.trace()]
    for _ in range(2, mmax+1):
        p0, p1 = p1, M*p1 - qq*p0
        out.append(p1.trace())
    return out
def terras_traces(M, qq, mmax):        # tailless convention: A_1 = M, A_2 = M^2 - (q+1)I, A_m = M A_{m-1} - q A_{m-2}
    n = M.nrows(); A1 = matrix(QQ, M); A2 = M*M - (qq+1)*identity_matrix(QQ, n)
    out = [A1.trace(), A2.trace()]; a, b = A1, A2
    for _ in range(3, mmax+1):
        a, b = b, M*b - qq*a
        out.append(b.trace())
    return out

Bm_tr = [ (matrix(QQ,B)^m).trace() for m in range(1, prec) ]
cheb = cheb_traces(B, q, prec-1)
terr = terras_traces(B, q, prec-1)
P("  Tr(B^m)                                   : %s" % [int(x) for x in Bm_tr[:10]])
P("  Tr p_m(B), p_m = B p_{m-1} - q p_{m-2}    : %s   (receipt 41 / Ch11 N_{B_k})" % [int(x) for x in cheb[:10]])
P("  Tr A_m, A_2 = B^2 - (q+1)I (tailless)     : %s" % [int(x) for x in terr[:10]])
P("  -u dlog det(I - uB + 2u^2 I)/du           : %s" % [int(x) for x in Dm[:10]])
P("  Tr p_m(B) - (-u dlog det)                 : %s" % [int(a-b) for a, b in zip(cheb[:10], Dm[:10])])
P("  Tr A_m    - (-u dlog det)                 : %s" % [int(a-b) for a, b in zip(terr[:10], Dm[:10])])
resolv = Ru([QQ((matrix(QQ,B)^0).trace())] + cheb) + O(u^(prec+1))
diff_series = Ru([0] + [QQ(a-b) for a, b in zip(terr, Dm)]) + O(u^prec)
P("  the difference series equals u^2 Tr[(I - uB + 2u^2 I)^{-1}] = u^2 sum_m Tr p_m(B) u^m : %s"
  % bool((u^2*resolv).add_bigoh(prec) == diff_series.add_bigoh(prec)))
P("  so Tr A_m = [-u dlog det]_m + H*[m=2] + Tr p_{m-2}(B) for m >= 3, with Tr p_k(B) = a_k the")
P("  Seeley-DeWitt / walk counts {4, 20, 18, 38, 60, 144} of Ch11 11.6.8e-f")

# --- Petersen control: a genuine 3-regular graph, r - 1 = |E| - |V| = 15 - 10 = 5
P("")
P("  CONTROL: the Petersen graph (3-regular, 10 vertices, 15 edges)")
Gp = graphs.PetersenGraph(); Ap = Gp.adjacency_matrix()
dedges = []
for (a_, b_) in Gp.edges(labels=False):
    dedges.append((a_, b_)); dedges.append((b_, a_))
rev = {k: (dedges.index((e[1], e[0]))) for k, e in enumerate(dedges)}
ne = len(dedges)
Wp = matrix(QQ, ne, ne, 0)
for k, (a_, b_) in enumerate(dedges):
    for l, (c_, d_) in enumerate(dedges):
        if b_ == c_ and l != rev[k]: Wp[k, l] = 1
detW = (identity_matrix(up.parent(), ne) - up*Wp).det()
bass = (1 - up^2)^(Gp.num_edges() - Gp.num_verts())*(identity_matrix(up.parent(), 10) - up*Ap + 2*up^2*identity_matrix(up.parent(), 10)).det()
P("    det(I - uW) == (1-u^2)^{|E|-|V|} det(I - uA + 2u^2 I) : %s" % bool(detW == bass))
Wser = Ru(detW.list()) + O(u^(prec+1))
NmP = [QQ((-u*Wser.derivative()/Wser)[m]) for m in range(1, prec)]
chebP = cheb_traces(Ap, 2, prec-1); terrP = terras_traces(Ap, 2, prec-1)
P("    N_m from det(I - uW)              : %s" % [int(x) for x in NmP[:10]])
P("    Tr A_m (tailless convention)      : %s" % [int(x) for x in terrP[:10]])
P("    Tr p_m(A) (receipt-41 convention) : %s" % [int(x) for x in chebP[:10]])
P("    N_m == Tr A_m : %s ; N_m == Tr p_m(A) : %s" % (NmP == terrP, NmP == chebP))
piP = [sum(moebius(m//d)*NmP[d-1] for d in divisors(m))/m for m in range(1, prec)]
P("    pi_m = %s ; all nonnegative integers: %s"
  % ([str(z) for z in piP[:10]], all(z in ZZ and z >= 0 for z in piP)))
eulerP = Ru(1)
for m in range(1, prec):
    if piP[m-1] != 0: eulerP = eulerP*(1 - u^m)^(-ZZ(piP[m-1]))
P("    Euler product == 1/det(I - uW) to O(u^%d) : %s" % (prec, (eulerP.add_bigoh(prec)) == (1/Wser).add_bigoh(prec)))

# --- 167: the obstructions and the Moebius inversion of the framework's Z_I
P("")
P("  AT 167, THE SAME QUESTIONS")
P("    obstruction 1: sum of out-degrees = 3*15 = 45 is odd (no undirected multigraph)")
P("    obstruction 2: A = B diag(w) has non-constant row sums %s" % sorted(set(int(sum(A[i,j] for j in range(H))) for i in range(H))))
P("    obstruction 3: A has an odd diagonal entry A_[14,14] = %d (half a self-loop)" % int(A[14,14]))
pi = {}
for m in range(1, prec):
    pi[m] = sum(moebius(m//d)*Dm[d-1] for d in divisors(m))/m
P("    pi_m from 1/det(I - uB + 2u^2 I) : %s" % [str(pi[m]) for m in range(1, prec)])
P("    all pi_m nonnegative integers: %s ; pi_2 = %s" % (all(pi[m] in ZZ and pi[m] >= 0 for m in range(1, prec)), pi[2]))
euler = Ru(1)
for m in range(1, prec):
    if pi[m] != 0: euler = euler*(1 - u^m)^(-ZZ(pi[m]))
euler = euler.add_bigoh(prec); Zser = (1/Zinv).add_bigoh(prec)
P("    formal Euler product with these pi_m == 1/det : %s" % bool(euler == Zser))
P("    the regular-graph prefactor exponent r - 1 = (q-1)H/2 = %s (half-integer)" % (QQ(q-1)*H/2))
for rm1 in (QQ(15)/2, QQ(7), QQ(8)):
    Zi2 = (Zinv*(1 - u^2)^rm1).add_bigoh(prec+1) if rm1 in ZZ else None
    if Zi2 is None:
        Ns = [Dm[m-1] + (2*rm1 if m % 2 == 0 else 0) for m in range(1, 9)]
    else:
        Nss = (-u*Zi2.derivative()/Zi2).add_bigoh(prec+1); Ns = [QQ(Nss[m]) for m in range(1, 9)]
    pis = [sum(moebius(m//d)*Ns[d-1] for d in divisors(m))/m for m in range(1, 9)]
    P("    r-1 = %-4s : N_1..N_8 = %-46s pi_1..pi_8 = %s ; nonneg integers: %s"
      % (rm1, [str(z) for z in Ns], [str(z) for z in pis], all(z in ZZ and z >= 0 for z in pis)))

# Theorem 1.6.K factorisation
eis = (1 - up)*(1 - 2*up)
quo, remd = Zinv_poly.quo_rem(eis)
P("")
P("  det(I - uB + 2u^2 I) / [(1-u)(1-2u)] : remainder = %s ; quotient degree = %d" % (remd, quo.degree()))
lams = matrix(RDF, B).eigenvalues()
cusplams = sorted([R(l) for l in lams if abs(R(l) - 3) > 1e-9], reverse=True)
for uv in (QQ(3)/10, QQ(1)/7):
    prod_num = prod((1 - R(l)*R(uv) + 2*R(uv)^2) for l in cusplams)
    P("  u = %-6s quotient = %.18f ; prod_f (1 - a_f u + 2u^2) = %.18f ; |diff| = %.2e"
      % (uv, R(quo(uv)), prod_num, abs(R(quo(uv)) - prod_num)))

rec["i"] = {"Tr_B_m": [int(x) for x in Bm_tr], "Tr_p_m_receipt41": [int(x) for x in cheb],
            "Tr_A_m_tailless": [int(x) for x in terr], "det_logderiv": [int(x) for x in Dm],
            "pi_m_from_det": [str(pi[m]) for m in range(1, prec)],
            "pi_all_nonneg_int": bool(all(pi[m] in ZZ and pi[m] >= 0 for m in range(1, prec))),
            "petersen_bass_holds": bool(detW == bass), "petersen_N_is_tailless": bool(NmP == terrP),
            "petersen_pi_nonneg": bool(all(z in ZZ and z >= 0 for z in piP)),
            "eisenstein_divides": bool(remd == 0), "cuspidal_degree": int(quo.degree()),
            "handshake_sum_degrees": int(3*H), "brandt_weights": [int(x) for x in wts],
            "A_row_sums": [int(sum(A[i,j] for j in range(H))) for i in range(H)],
            "A_diag": [int(A[i,i]) for i in range(H)]}

# =========================== (ii)
P("")
P("(ii) THE LEPTON DETERMINANT THROUGH THE FLIP-GAS DETERMINANT,  u = t/(1 + 2t^2)")
rows_ii = []
for p in (167, 263, 349):
    Bp = BrandtModule(p).hecke_matrix(2); Hp = Bp.nrows()
    Rt.<t> = PolynomialRing(QQ)
    Ft = Rt.fraction_field(); tt = Ft(t)
    uu2 = tt/(1 + 2*tt^2)
    lhs = (identity_matrix(Ft, Hp) - uu2*Bp.change_ring(Ft)).det()
    rhs = (identity_matrix(Rt, Hp) - t*Bp.change_ring(Rt) + 2*t^2*identity_matrix(Rt, Hp)).det()/(1 + 2*t^2)^Hp
    eq = bool(Ft(lhs) == Ft(rhs))
    rows_ii.append({"p": int(p), "H": int(Hp), "identity_holds_in_QQ(t)": eq})
    P("  p = %3d  H = %2d : det(I - uB)|_{u = t/(1+2t^2)} == det(I - tB + 2t^2 I)/(1+2t^2)^H  in QQ(t) : %s"
      % (p, Hp, eq))
rec["ii"] = rows_ii

# =========================== (iii)
P("")
P("(iii) COST PER FLIP")
phi = (1 + R(5).sqrt())/2; log2 = R(2).log(); log3 = R(3).log()
NSTAR = {"muon": (263, R("11.079525650466535666371049665251208843166737521840241308524599727")),
         "tau": (349, R("16.944701601623344511232818051510142509144270060853658600838028616"))}
rows_iii = []
for nm, (p, n_star) in NSTAR.items():
    Bp = BrandtModule(p).hecke_matrix(2); Hp = Bp.nrows()
    x = phi^n_star; u = 1/x
    cost = n_star*phi.log()
    excess = cost - log3
    gold = -(1 + u - u^2).log()
    evs = [R(e) for e in matrix(RDF, Bp).eigenvalues()]
    logdet = sum((1 - u*l).log() for l in evs)
    rows_iii.append({"name": nm, "p": int(p), "n_star": str(n_star),
                     "cost_per_flip_nats": str(cost.n(digits=18)), "cost_per_flip_bits": str((cost/log2).n(digits=18)),
                     "log3_nats": str(log3.n(digits=18)), "excess_nats": str(excess.n(digits=18)),
                     "excess_bits": str((excess/log2).n(digits=18)),
                     "golden_term_minus_log_Pa": str(gold.n(digits=18)),
                     "minus_log_det_I_minus_uB": str((-logdet).n(digits=18))})
    P("  %-5s p = %d  n* = %.15f  -log u = n* log phi = %.15f nats = %.15f bits"
      % (nm, p, n_star, cost, cost/log2))
    P("        log 3 = %.15f nats = %.15f bits ; excess = %.15f nats = %.15f bits"
      % (log3, log3/log2, excess, excess/log2))
    P("        golden term -log(1 + u - u^2) = %.18e ; -log det(I - uB) = %.18e"
      % (gold, -logdet))
P("  photon: -log u = log 3 = %.15f nats = %.15f bits (u = 1/3)" % (log3, log3/log2))
P("  electron anchor: -log u = 0 nats (u = 1) ; golden term -log(1 + 1 - 1) = %.15f" % R(0))
rec["iii"] = rows_iii

open(os.path.join(OUT, "163_flip_gas_ihara_euler_product_and_cost_per_flip.txt"), "w").write("\n".join(lines) + "\n")
json.dump(rec, open(os.path.join(OUT, "163_flip_gas_ihara_euler_product_and_cost_per_flip.json"), "w"), indent=1, default=str)
print("wrote _out/163_*")
