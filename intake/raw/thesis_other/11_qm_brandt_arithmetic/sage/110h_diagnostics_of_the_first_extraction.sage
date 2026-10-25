# 110h_diagnostics_of_the_first_extraction.sage  (2026-09-05)
# The three diagnostics that were first run inline (a rule violation, flag 81) and are receipted here, on the form
# returned by PARI's mfkohneneigenbasis column at level 668 (coefficients in _out/110b_coeffs.txt):
#   (1) the ratios c(|D|)/c(20) at both real places and their norms -- NOT units (the first sign something was wrong);
#   (2) the implied T(p^2) "eigenvalue" (c(p^2 n) + (-n/p) c(n) + p c(n/p^2))/c(n) at small n for p = 3, 5, 7 -- not constant;
#   (3) whether T(p^2) even preserves the span of the column's rational and y parts -- it does not.
# Also recorded: Sage's half_integral_weight_modform_basis needs a character modulus divisible by 16 (level 668 refused),
# which is why the Kohnen form was built in PARI.  The correct eigenform is 110f; the level-44 control is 110e.
import json, os
OUT = os.path.join(os.path.dirname(os.path.abspath(__file__)), "_out"); os.makedirs(OUT, exist_ok=True)
K.<y> = NumberField(x^2 - x - 1)
s = open(os.path.join(OUT, "110b_coeffs.txt")).read().split("COEFFS", 1)[1].strip().strip("[]")
c = [(K(sage_eval(t.strip().replace("^", "**"), locals={"y": y})) if t.strip() != "0" else K(0)) for t in s.split(",")]
rec = {}
print("(1) ratios c(|D|)/c(20) of the mfkohneneigenbasis column at both places, and norms:")
e1, e2 = K.embeddings(RealField(30))
rows = []
for d in (15, 20, 23, 43, 52, 120, 123, 163):
    r = c[d]/c[20]; rows.append((d, float(e1(r)), float(e2(r)), str(r.norm())))
    print("   |D|=%-4d  %10.6f  %10.6f  norm %s" % (d, e1(r), e2(r), r.norm()))
rec["ratios_first_form"] = rows
print("(2) implied eigenvalue at small n (should be a_3 = -y, a_5 = -1, a_7 = y - 3 for all n):")
imp = {}
for p in (3, 5, 7):
    vals = []
    for n in (3, 4, 7, 8, 15, 20):
        if c[n] == 0 or p*p*n >= len(c): continue
        lam = (c[p*p*n] + kronecker(-n, p)*c[n] + (p*c[n // (p*p)] if n % (p*p) == 0 else 0))/c[n]
        vals.append((n, str(lam)))
    imp[p] = vals; print("   p=%d:" % p, vals)
rec["implied_eigenvalues"] = {str(p): v for p, v in imp.items()}
print("(3) does T(p^2) preserve span{A, B} (rational and y parts of the column)?")
A = [x.list()[0] for x in c]; B = [x.list()[1] if len(x.list()) > 1 else 0 for x in c]; N = len(c)
def T(cv, p): return [(cv[p*p*n] + kronecker(-n, p)*cv[n] + (p*cv[n//(p*p)] if n % (p*p) == 0 else 0)) if p*p*n < N else None for n in range(N)]
for p in (3, 5, 7):
    TA = T(A, p); ns = [n for n in range(1, N) if TA[n] is not None and (A[n] != 0 or B[n] != 0)]
    M = matrix(QQ, [[A[n], B[n]] for n in ns]); rhs = vector(QQ, [TA[n] for n in ns])
    try:
        sol = M.solve_right(rhs); ok = True
    except ValueError:
        ok = False
    print("   p=%d: T(A) in span{A,B}: %s" % (p, ok)); rec["span_preserved_p%d" % p] = ok
print("Sage half_integral_weight_modform_basis at level 668: refused (character modulus must be divisible by 16) -- recorded.")
with open(os.path.join(OUT, "110h_diagnostics_of_the_first_extraction.json"), "w") as fh: json.dump(rec, fh, indent=1, default=str)
