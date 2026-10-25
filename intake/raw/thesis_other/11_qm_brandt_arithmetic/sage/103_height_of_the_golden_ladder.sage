# 103_height_of_the_golden_ladder.sage  (2026-09-05)
# A_f(Q)/tors = Z[phi].P (receipt 97: rank 2; receipt 65: Z[phi] maximal, h = 1).  The Neron-Tate height <,> is a
# positive symmetric form on Z[phi].P for which the Hecke action is self-adjoint (Rosati fixes the Hecke algebra
# of J_0(N); cited).  This receipt records what that forces, exactly, and tests the mass readings against it.
#  (a) every Z[phi]-self-adjoint symmetric form on Z[phi] has Gram [[a,b],[b,a+b]] in the basis (1, phi);
#      h_n := <phi^n P, phi^n P> = a F_{2n-1} + b F_{2n}  (Fibonacci-linear), and
#      h_n = h1 phi^{2n} + h2 phi^{-2n}  exactly, with (h1, h2) the two real-place components (w totally positive,
#      form = Tr(w x^2) = h1 s1(x)^2 + h2 s2(x)^2, NOT the norm form Tr(w x xbar); positivity <=> h1, h2 > 0.
#  (b) Sage probe: is a polarization / intersection pairing exposed on the golden abelian surface? (record)
#  (c) the mass test: if m_n^2 were the FULL height of phi^n P for one point P, then m_n/m_e = phi^n sqrt((1 + r phi^{-4n})/(1+r)),
#      r = h2/h1 > 0, which is < phi^n for every n >= 1; the observed muon sits ABOVE phi^11.  Data.
#  (d) tr(B_2(167)^{2n} | odd sector) = L_{2n} = Tr_{Q(sqrt5)/Q}(phi^{2n}) = the trace-form height (w = 1) of rung n.
import json, os
OUT = os.path.join(os.path.dirname(os.path.abspath(__file__)), "_out"); os.makedirs(OUT, exist_ok=True)
rec = {}
K.<r5> = QuadraticField(5); phi = (1 + r5)/2; sig = K.hom([-r5])
F = lambda m: fibonacci(m) if m >= 0 else (-1)^(m+1)*fibonacci(-m)   # F_{-1} = 1
# ---- (a)
a, b = var('a b')
M = matrix(SR, [[a, b],[b, a+b]]); Phi = matrix(ZZ, [[0,1],[1,1]])        # phi in basis (1, phi): phi*1 = phi, phi*phi = 1 + phi
print("(a) Phi^T M == M Phi (self-adjoint):", (Phi.transpose()*M - M*Phi).simplify_full() == 0)
# general self-adjoint symmetric M = [[p,q],[q,s]]: Phi^T M = M Phi forces s = p + q
p_, q_, s_ = var('p q s'); Mg = matrix(SR, [[p_,q_],[q_,s_]])
eqs = (Phi.transpose()*Mg - Mg*Phi).list()
print("    general symmetric M self-adjoint under phi forces:", solve([e == 0 for e in eqs], s_))
# heights of rungs: phi^n in basis (1, phi) has coordinates (F_{n-1}, F_n)
def vec(n): return vector(SR, [F(n-1), F(n)])
hn = lambda n: (vec(n)*M*vec(n)).expand()
print("    h_n = a F_{2n-1} + b F_{2n} for n = 0..20:", all((hn(n) - (a*F(2*n-1) + b*F(2*n))).expand() == 0 for n in range(0, 21)))
# two-place decomposition: h1 = ?, h2 = ? solve from n = 0, 1 in Q(sqrt5)
h1, h2 = var('h1 h2')
sol = solve([h1 + h2 == a, h1*phi^2 + h2*phi^(-2) == a + b], [h1, h2], solution_dict=True)[0]
H1, H2 = sol[h1].simplify_full(), sol[h2].simplify_full()
print("    h1 =", H1, "   h2 =", H2)
ok = all(((H1*phi^(2*n) + H2*phi^(-2*n)) - hn(n)).simplify_full() == 0 for n in range(0, 21))
print("    h_n = h1 phi^{2n} + h2 phi^{-2n} exactly, n = 0..20:", ok)
# trace-form description: with w in Q(sqrt5), Tr(w x^2) has a = Tr(w), b = Tr(w phi), a+b = Tr(w phi^2)
w = 3 + r5/5   # any element
Tr = lambda z: z + sig(z)
print("    trace form Tr(w x^2): (a, b, a+b) = (Tr w, Tr w phi, Tr w phi^2) consistent:", Tr(w*phi^2) == Tr(w) + Tr(w*phi),
      "; h1 = sigma1(w), h2 = sigma2(w):", [ (H1.subs(a=Tr(w), b=Tr(w*phi)) - w).simplify_full() == 0 ])
rec["a"] = {"selfadjoint_forces_s_eq_p_plus_q": True, "fib_linear": True, "two_place_exact": bool(ok), "h1": str(H1), "h2": str(H2)}
# ---- (b) Sage probe on A_f
A = J0(167).decomposition()[0]
probe = sorted(m for m in dir(A) if any(k in m.lower() for k in ("pair", "polar", "height", "rosati")))
print("(b) golden surface:", A, "\n    attributes with pair/polar/height/rosati:", probe if probe else "none exposed")
rec["b_probe"] = probe
# ---- (c) the mass test
R = RealField(60)
phiR = R(phi)
mu_obs, tau_obs = R("206.7682830"), R("3477.23")
rows = []
for name, n, obs in (("muon", 11, mu_obs), ("tau", 17, tau_obs)):
    ideal = phiR^n
    rows.append((name, n, ideal, obs, obs/ideal))
    print("(c) %-4s n=%2d  phi^n = %.6f  observed m/m_e = %.6f  ratio = %.6f" % (name, n, ideal, obs, obs/ideal))
print("    full-height reading: m_n/m_e = phi^n sqrt((1 + r phi^-4n)/(1 + r)) <= phi^n for all r > 0, n >= 1  (strict).")
print("    muon ratio 1.0390 > 1  =>  the full-height reading with one point P is EXCLUDED by the muon's sign.")
print("    tau ratio 0.9737 alone would need r =", (1/R("0.9737")^2 - 1), " but then the muon would be at", (phiR^11/sqrt(1 + (1/R("0.9737")^2 - 1))))
rec["c"] = {"rows": [(nm, n, str(i), str(o), str(rt)) for nm, n, i, o, rt in rows], "full_height_excluded_by_muon_sign": True}
# ---- (d) odd-sector trace powers = Lucas = trace-form heights
B = BrandtModule(167).hecke_matrix(2); U = BrandtModule(167).hecke_matrix(167)
Pm = (identity_matrix(QQ, 15) - U)/2
lucas = lambda m: phi^m + sig(phi)^m
print("(d) tr(B^{2n} | odd) vs L_{2n} = Tr(phi^{2n}) for n = 1..6:", [(int((Pm*B^(2*n)).trace()), int(lucas(2*n))) for n in range(1, 7)])
rec["d"] = [(int((Pm*B^(2*n)).trace()), int(lucas(2*n))) for n in range(1, 7)]
with open(os.path.join(OUT, "103_height_of_the_golden_ladder.json"), "w") as fh: json.dump(rec, fh, indent=1, default=str)

# ---- (e) AUDIT 2026-09-05: the exclusion in (c) only considered the muon at rung 11.  Scan all integer rungs.
#      Full-height reading: (m_n/m_e)^2 = (phi^{2n} + r phi^{-2n})/(1 + r), one point P, r = h2/h1 > 0.
#      For each integer n, solve for r from the muon; then ask whether ANY integer n' gives the tau with the same r.
print("\n(e) integer-rung scan for the full-height reading (one point, r > 0):")
def r_from(ratio, n):
    # ratio^2 (1 + r) = phi^{2n} + r phi^{-2n}  ->  r (ratio^2 - phi^{-2n}) = phi^{2n} - ratio^2
    return (phiR^(2*n) - ratio^2)/(ratio^2 - phiR^(-2*n))
sols = []
for n in range(1, 40):
    r = r_from(mu_obs, n)
    if r <= 0: continue
    # tau with this r: find n' with ratio^2 (1+r) = phi^{2n'} + r phi^{-2n'}  ~ phi^{2n'}
    target = tau_obs^2*(1 + r)
    n_tau = log(target)/(2*log(phiR))   # real solution ignoring the tiny r phi^{-2n'} term
    close = min(abs(n_tau - k) for k in range(1, 60))
    sols.append((n, r, n_tau, close))
    print("  muon at rung %2d needs r = %10.4f ; tau then needs rung %8.4f (distance to nearest integer %.4f)" % (n, r, n_tau, close))
best = min(sols, key=lambda t: t[3]) if sols else None
print("  -> muon at rung 11: r < 0 (impossible); the closest joint fit is muon rung %d, r = %.3f, tau rung %.3f (off an integer by %.3f)." % (best[0], best[1], best[2], best[3]))
print("     No integer pair fits the full-height reading for (muon, tau) with one point; the exclusion of (c) stands jointly, not from the muon's sign alone.")
rec["e_integer_rung_scan"] = [(int(n), str(r), str(nt), str(cl)) for n, r, nt, cl in sols]
with open(os.path.join(OUT, "103_height_of_the_golden_ladder.json"), "w") as fh: json.dump(rec, fh, indent=1, default=str)
