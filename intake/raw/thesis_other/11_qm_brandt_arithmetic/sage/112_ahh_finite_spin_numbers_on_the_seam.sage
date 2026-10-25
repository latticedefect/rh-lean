# 112_ahh_finite_spin_numbers_on_the_seam.sage  (2026-09-05)
# Ch4 s4.1.6: at the cell's finite spin S = n_c = 3 the minimally coupled amplitude's exponentiation base is 2S = Z_B = 6
# and its Gaussian correction scale is 4S = Z_A = 12:  (1 + x/(2S))^{2S} = e^x e^{-x^2/(4S) + ...}.
# On the seam (receipts 86, 98): S = 3 = |rot(rho)| = the Z/3 of the isotropic corner's stabiliser S_3 (colour's Weyl group);
# |Stab_{SL2(Z)}(rho)| = |<ST>| = 6 ; |Stab(i)| = |<S>| = 4 ; centre |<-1>| = 2 ; |SL_2(Z)^ab| = 4*6/2 = 12.
# This receipt records the exact statements: (a) the series coefficient -1/(2n) for n = 2S; (b) the group orders and the
# amalgam count; (c) the AHH two-term form (1+x/6)^6 + (1-x/6)^6 against the trace form Tr(phi^{2n}) = L_{2n}: both
# even, both "growing + decaying" pairs exchanged by a sign/Galois flip -- a structural parallel, recorded as such.
import json, os
OUT = os.path.join(os.path.dirname(os.path.abspath(__file__)), "_out"); os.makedirs(OUT, exist_ok=True)
rec = {}
x = var('x'); S = 3
n = 2*S
ser = taylor(n*log(1 + x/n), x, 0, 4)
print("(a) n log(1 + x/n) at n = 2S = %d :" % n, ser, "   -> Gaussian scale 4S =", -1/ser.coefficient(x, 2))
rec["a"] = {"n": n, "x2_coeff": str(ser.coefficient(x, 2)), "gaussian_scale": int(-1/ser.coefficient(x, 2))}
# (b) group orders (from receipt 98's GAP data: S -> 9, ST -> 10, -1 -> 6 in Z/12)
Sm = matrix(ZZ, [[0,-1],[1,0]]); Tm = matrix(ZZ, [[1,1],[0,1]]); STm = Sm*Tm
ords = {"|<S>| = |Stab(i)|": Sm.multiplicative_order(), "|<ST>| = |Stab(rho)|": STm.multiplicative_order(), "|<(ST)^2>| = rot(rho)": (STm^2).multiplicative_order(), "|<-1>|": (-identity_matrix(2)).multiplicative_order()}
print("(b) orders:", ords, " ; amalgam abelianisation |Z/4 x_{Z/2} Z/6| =", 4*6//2, " ; AHH: 2S =", 2*S, ", 4S =", 4*S)
print("    S = 3 = |rot(rho)|:", S == (STm^2).multiplicative_order(), " ; 2S = |Stab(rho)|:", 2*S == STm.multiplicative_order(), " ; 4S = |SL2(Z)^ab|:", 4*S == 4*6//2)
rec["b"] = {k: int(v) for k, v in ords.items()}; rec["b"]["SL2Z_ab"] = 12; rec["b"]["2S"] = 2*S; rec["b"]["4S"] = 4*S
# (c) two-term structures
K.<r5> = QuadraticField(5); phi = (1+r5)/2; sig = K.hom([-r5])
two = expand((1 + x/n)^n + (1 - x/n)^n)
print("(c) AHH finite-spin two-term sum (1+x/6)^6 + (1-x/6)^6 =", two, "  (even in x)")
print("    trace form Tr(phi^{2k}) = phi^{2k} + phi^{-2k} = L_{2k}:", [int(phi^(2*k) + sig(phi)^(2*k)) for k in range(1, 7)], " (even under phi -> -1/phi)")
print("    parallel recorded: prograde/retrograde <-> matter/antimatter place; helicity flip x -> -x <-> Galois phi -> -1/phi. No equation between them is claimed.")
rec["c"] = {"ahh_two_term_poly": str(two), "lucas": [int(phi^(2*k) + sig(phi)^(2*k)) for k in range(1, 7)]}
with open(os.path.join(OUT, "112_ahh_finite_spin_numbers_on_the_seam.json"), "w") as fh: json.dump(rec, fh, indent=1, default=int)
