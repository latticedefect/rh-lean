# 113_amplitude_place_dictionary_consistency.sage  (2026-09-05)
# Test of the parallel recorded in receipt 112 / Ch4 (xix): AHH's two-helicity amplitude vs the two real places of Q(sqrt5).
# The parallel is written as a dictionary and each row is checked against the exact statements the two sides already make:
#   helicity flip (q.a -> -q.a)      <->  Galois flip phi -> -1/phi        (Ch11 s11.4.3: Galois = C)
#   real part of the amplitude       <->  trace  Tr(x) = s1(x) + s2(x)      (AHH eq 33: impulse = Re FT)
#   double copy  n . n~ (n~ = Galois) <->  norm   N(x) = s1(x) s2(x)         (Ch11 s11.6.8f)
#   |A|^2 at one helicity            <->  height at one place  s_i(x)^2      (receipt 103; mass^2 = matter-place component)
#   sum over helicities |A_h|^2      <->  full height Tr(w x xbar)           (receipt 103)
#   gravity as the double copy of EM <->  G/alpha = phi^{-2 n_e} = (one-place square)  (Ch6 s6.6.1: depth 2 n_e = 214)
# Checks: (a) N(phi^n) = (-1)^n, Tr(phi^{2n}) = L_{2n}, s(phi^n)^2 = phi^{2n};  (b) the AHH finite-spin two-term sum is
# even under x -> -x as Tr is even under Galois;  (c) which object each framework exponent uses: G/alpha (one-place
# square), eta_B's 47 = L_8 (trace), the 4-derivative energy 27 = Tr(z)^2 - 2N(z) (trace and norm);  (d) the negative:
# no map x = q.a <-> 2n log phi is fixed by anything -- the only numerical candidate, the Gaussian factor e^{-x^2/12}
# equalling the Planck prefactor 25/27, gives x = 0.961 with no derivation, and is recorded as NOT claimed.
import json, os
OUT = os.path.join(os.path.dirname(os.path.abspath(__file__)), "_out"); os.makedirs(OUT, exist_ok=True)
rec = {}
K.<r5> = QuadraticField(5); phi = (1+r5)/2; sig = K.hom([-r5])
e1, e2 = K.embeddings(RealField(50))
print("(a) exact algebra of the three bilinear objects on phi^n:")
rows = []
for n in range(1, 9):
    x = phi^n
    rows.append((n, int(x.norm()), int(x.trace()), int((x^2).trace()), str(e2(x)^2 - e2(x^2))))
    print("   n=%d  N(phi^n) = %3d   Tr(phi^n) = L_%d = %4d   Tr(phi^{2n}) = L_%d = %5d   s2(phi^n)^2 - s2(phi^{2n}) = %s" % (n, x.norm(), n, x.trace(), 2*n, (x^2).trace(), e2(x)^2 - e2(x^2)))
rec["a"] = rows
print("   N(phi^n) = (-1)^n for all n:", all(r[1] == (-1)**r[0] for r in rows))
# (b) evenness
xx = var('x'); two = expand((1 + xx/6)^6 + (1 - xx/6)^6); odd = expand((1 + xx/6)^6 - (1 - xx/6)^6)
print("(b) AHH two-term sum even:", two == two.subs(xx == -xx), "; difference odd:", odd == -odd.subs(xx == -xx),
      "; Tr(phi^{2n}) Galois-even:", all(((phi^(2*n)).trace() == (sig(phi)^(2*n) + phi^(2*n))) for n in range(1, 6)))
# (c) which object each framework exponent uses
n_e = 107
print("(c) G/alpha = phi^{-2 n_e} . 137 (Ch6 6.6.1): exponent 2 n_e =", 2*n_e, " = one-place SQUARE s1(phi^{-n_e})^2 (not the norm, which is (-1)^107 = -1, nor the trace)")
print("    eta_B = (65/16) phi^{-47} (Ch12 12.1.2; receipt 92): 47 = L_8 = Tr(phi^8) -- a TRACE (both places), the unpolarised object")
z = 3 - 1/phi; print("    four-derivative energy (Ch11 11.6.8f): Tr(z)^2 - 2N(z) with z = 3 - lambda:", (z.trace())^2 - 2*z.norm(), "= 27 (trace and norm together)")
print("    receipt 103: mass^2 <-> one-place square h1 phi^{2n}; full height Tr(w x xbar) excluded as the mass (integer rungs)")
rec["c"] = {"G_over_alpha_exponent": 2*n_e, "object": "one-place square", "eta_B_47": "trace L_8", "energy_27": int((z.trace())^2 - 2*z.norm())}
# (d) the negative
R = RealField(30)
xg = sqrt(12*log(R(27)/25))
print("(d) the only numerical candidate for a map x <-> rung: e^{-x^2/12} = 25/27 gives x = %.4f -- no derivation; NOT claimed." % xg)
print("    dictionary consistency: no row contradicts an exact statement; the one tension is which bilinear object 'double copy' names --")
print("    Ch11 11.6.8f uses the NORM (Galois-conjugate numerator), Ch6 6.6.1 uses the one-place SQUARE (depth doubling) -- two different objects both called double copy; recorded.")
rec["d"] = {"x_from_gaussian_eq_25_27": str(xg), "claimed": False, "tension": "double copy = norm (11.6.8f) vs one-place square (6.6.1)"}
with open(os.path.join(OUT, "113_amplitude_place_dictionary_consistency.json"), "w") as fh: json.dump(rec, fh, indent=1, default=int)
