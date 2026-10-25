# 161_trace_form_heights_are_odd_sector_round_trips.sage  (2026-09-06)
# Extends receipt 92 (tr(B^k|odd) vs Lucas) and receipt 103 (d) with the generating function and the
# determinant identities Chapter 11 needs.
#   (a) tr(B_2(167)^k | odd) with the sheet-swap projector P_- = (I - U_167)/2, k = 1..20, exact;
#   (b) sum_n L_{2n} u^{2n} = (2 - 3u^2)/(1 - 3u^2 + u^4), series to O(u^22);
#   (c) 1 - 3u^2 + u^4 = the golden factor of det(I - u^2 B^2)  = P_a(u) P_a(-u), P_a(u) = 1 + u - u^2;
#   (d) the Bass-Hashimoto (Ihara) golden factor prod (1 - lambda u + 2u^2) computed and compared;
#   (e) the odd-sector Ihara determinant det(I - uB + 2u^2 I)|_odd and its log-derivative series;
#   (f) det(I - uB) at u = 1 (the electron anchor) factored by sector, at 167, 197, 263, 349.
import json, os
HERE = os.path.dirname(os.path.abspath(__file__)); OUT = os.path.join(HERE, "_out"); os.makedirs(OUT, exist_ok=True)
lines = []
def P(s=""):
    print(s); lines.append(str(s))

K.<r5> = QuadraticField(5); phi = (1 + r5)/2; sig = K.hom([-r5])
u = polygen(QQ, 'u')
Bm = BrandtModule(167); B = Bm.hecke_matrix(2); U167 = Bm.hecke_matrix(167); H = B.nrows()
Pm = (identity_matrix(QQ, H) - U167)/2
lucas = lambda m: phi^m + sig(phi)^m

# ---------- (a)
P("(a) tr(B^k | odd) AT 167, k = 1..20   (projector P_- = (I - T_167)/2, dim = %s)" % Pm.trace())
rows_a = []
Bk = identity_matrix(QQ, H)
for k in range(1, 21):
    Bk = Bk*B
    t = (Pm*Bk).trace(); L = lucas(k)
    rows_a.append({"k": int(k), "tr_odd": int(t), "L_k": int(L), "equal": bool(t == L), "equal_up_to_sign": bool(abs(t) == L)})
    P("  k = %2d  tr(B^k|odd) = %-8s  L_k = %-8s  equal: %-5s  |tr| = L_k: %s" % (k, t, L, t == L, abs(t) == L))
P("  even k: tr = L_k on all %d ; odd k: tr = -L_k on all %d"
  % (sum(1 for r in rows_a if r["k"] % 2 == 0 and r["equal"]), sum(1 for r in rows_a if r["k"] % 2 == 1 and r["equal_up_to_sign"])))

# ---------- (b)
P("")
P("(b) GENERATING FUNCTION OF THE TRACE-FORM HEIGHTS")
Ru.<v> = PowerSeriesRing(QQ, default_prec=24)
gen = sum(ZZ(lucas(2*n))*v^(2*n) for n in range(0, 12)) + O(v^24)
closed = (2 - 3*v^2)/(1 - 3*v^2 + v^4) + O(v^24)
P("  sum_{n>=0} L_{2n} u^{2n} = %s" % gen)
P("  (2 - 3u^2)/(1 - 3u^2 + u^4) = %s" % closed)
P("  series agree to O(u^24): %s" % bool(gen == closed))

# ---------- (c)
P("")
P("(c) THE DENOMINATOR IS THE GOLDEN FACTOR OF det(I - u^2 B^2)  (the round trip of section 11.2.2)")
Pa = 1 + u - u^2
P("  P_a(u) = %s ; P_a(u) P_a(-u) = %s" % (Pa, (Pa*Pa(-u))))
P("  P_a(u) P_a(-u) == 1 - 3u^2 + u^4 : %s" % bool((Pa*Pa(-u)) == 1 - 3*u^2 + u^4))
gold = [K(1)/phi, -K(phi)]
dsq = prod(1 - u^2*K(lam)^2 for lam in gold)
P("  prod_{lambda in {1/phi, -phi}} (1 - u^2 lambda^2) = %s" % dsq)
P("  == 1 - 3u^2 + u^4 : %s" % bool(dsq == (1 - 3*u^2 + u^4).change_ring(K)))
# the same on the actual matrix: golden block of det(I - u^2 B^2)
Bsq = B*B
cps = Bsq.charpoly()
P("  charpoly(B^2) factors: %s" % cps.factor())
P("  (1 - 3u^2 + u^4) is the reverse of (T^2 - 3T + 1), the minimal polynomial of phi^2: %s"
  % bool((polygen(QQ,'T')^2 - 3*polygen(QQ,'T') + 1)(K(phi)^2) == 0))

# ---------- (d)
P("")
P("(d) THE BASS-HASHIMOTO (IHARA) GOLDEN FACTOR, WITH THE VERSCHIEBUNG 2u^2")
ihara_gold = prod((1 - K(lam)*u + 2*u^2) for lam in gold)
P("  prod (1 - lambda u + 2u^2) = %s" % ihara_gold)
P("  == 1 - 3u^2 + u^4 : %s" % bool(ihara_gold == (1 - 3*u^2 + u^4).change_ring(K)))
P("  == P_a(u) P_a(-u) : %s" % bool(ihara_gold == (Pa*Pa(-u)).change_ring(K)))
P("  the two golden quartics: Ihara %s  vs  round-trip %s" % (ihara_gold, (Pa*Pa(-u))))
P("  difference = %s" % (ihara_gold - (Pa*Pa(-u)).change_ring(K)))

# ---------- (e)
P("")
P("(e) ODD-SECTOR IHARA DETERMINANT AND ITS LOG-DERIVATIVE SERIES")
Iu = ihara_gold.change_ring(QQ) if ihara_gold.change_ring(QQ) else ihara_gold
Rz.<w> = PowerSeriesRing(QQ, default_prec=22)
ih = Rz(ihara_gold.list()) + O(w^22)
ld = (-w*ih.derivative()/ih).add_bigoh(22)
P("  -u d/du log[prod(1 - lambda u + 2u^2)]|_odd = %s" % ld)
rt = Rz((Pa*Pa(-u)).list()) + O(w^22)
ldrt = (-w*rt.derivative()/rt).add_bigoh(22)
P("  -u d/du log[P_a(u)P_a(-u)]                  = %s" % ldrt)
P("  the second is sum_k [tr(B^k|odd) + (-1)^k tr(B^k|odd)] u^k = 2 sum_n L_{2n} u^{2n} for n >= 1: %s"
  % str([ldrt[j] for j in range(0, 12)]))

# ---------- (f)
P("")
P("(f) det(I - uB) AT u = 1 (ELECTRON ANCHOR) BY SECTOR, FOUR LEVELS")
rows_f = []
for p in (167, 197, 263, 349):
    Bp = BrandtModule(p).hecke_matrix(2); Hp = Bp.nrows()
    cp = Bp.charpoly(); T = cp.parent().gen()
    d = (identity_matrix(QQ, Hp) - Bp).det()
    facs = cp.factor()
    gold_fac = [f for f, m in facs if f == T^2 + T - 1]
    eis = cp.quo_rem(T - 3)[1] == 0
    # per-irreducible-factor value of det(I - uB) at u = 1 : u^d f(1/u) at u = 1, i.e. f(1)
    parts = []
    for f, m in facs:
        val = (f(1))^m
        parts.append((str(f), int(f.degree()), int(m), int(val)))
    prod_parts = prod(v for _, _, _, v in parts)
    rows_f.append({"p": int(p), "H": int(Hp), "det_I_minus_B": int(d),
                   "has_golden_factor": bool(len(gold_fac) > 0), "factors": parts,
                   "product_check": bool(prod_parts == d)})
    P("  p = %3d  H = %2d  det(I - B) = %-8s  golden factor present: %-5s  product of per-factor values = %s"
      % (p, Hp, d, len(gold_fac) > 0, prod_parts))
    for f, dg, m, val in parts:
        P("        factor deg %2d mult %d : value at u = 1 = %-8s   %s" % (dg, m, val, f[:60]))
P("  Lucas numbers L_1..L_12 = %s" % [int(lucas(k)) for k in range(1, 13)])

rec = {"date": "2026-09-06", "a_trace_powers": rows_a,
       "b_generating_function_agrees": bool(gen == closed),
       "c_denominator_is_round_trip": bool((Pa*Pa(-u)) == 1 - 3*u^2 + u^4),
       "d_ihara_equals_roundtrip": bool(ihara_gold == (Pa*Pa(-u)).change_ring(K)),
       "f_levels": rows_f}
open(os.path.join(OUT, "161_trace_form_heights_are_odd_sector_round_trips.txt"), "w").write("\n".join(lines) + "\n")
json.dump(rec, open(os.path.join(OUT, "161_trace_form_heights_are_odd_sector_round_trips.json"), "w"), indent=1, default=str)
print("wrote _out/161_*")
