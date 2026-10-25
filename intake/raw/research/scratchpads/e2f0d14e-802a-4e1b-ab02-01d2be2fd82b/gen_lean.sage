load("/private/tmp/claude-501/-Users-tomblackburn-Developer-new-physics/e2f0d14e-802a-4e1b-ab02-01d2be2fd82b/scratchpad/golden_cert_core.sage")
def lean_poly(p, var="y"):
    terms = []
    for k, cf in enumerate(p.list()):
        if cf == 0: continue
        c = f"({cf.numerator()}/{cf.denominator()} : ℝ)" if cf.denominator() != 1 else f"({cf} : ℝ)"
        terms.append(c if k == 0 else (f"{c} * {var}" if k == 1 else f"{c} * {var} ^ {k}"))
    return " + ".join(terms)
open("/private/tmp/claude-501/-Users-tomblackburn-Developer-new-physics/e2f0d14e-802a-4e1b-ab02-01d2be2fd82b/scratchpad/lean_ABD.txt", "w").write(
    "A:=" + lean_poly(A) + "\nB:=" + lean_poly(B) + "\nD:=" + lean_poly(Dl) + "\n")
print("A:", lean_poly(A)); print("B:", lean_poly(B)); print("D:", lean_poly(Dl))
