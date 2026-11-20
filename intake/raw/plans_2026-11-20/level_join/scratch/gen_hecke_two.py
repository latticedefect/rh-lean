# generator for the §3 kernel checks of HeckeTwoTrace.lean: reads the certificate names and sizes from the frozen
# definitions file, keeps the prime levels, prints the Lean block (to be pasted between the markers).
import re, sys
src = open(sys.argv[1]).read()
def isprime(n): return n > 1 and all(n % d for d in range(2, int(n ** 0.5) + 1))
levels = []
for m in re.finditer(r"^def c(\d+) : BrandtCert (\d+) :=", src, re.M):
    q, n = int(m.group(1)), int(m.group(2))
    if isprime(q) and (q, n) not in levels: levels.append((q, n))
assert len(levels) == 58, len(levels)
out = []
for q, n in levels:
    out.append(f"theorem traceTwo_{q} : 2 * trB c{q} = traceTwoZ {q} := by decide +kernel")
out.append("")
for q, n in levels:
    out.append(f"theorem traceSq_{q} : 12 * trBSq c{q} = traceSqZ {q} {n} := by decide +kernel")
out.append("")
for q, n in levels:
    out.append(f"theorem pencilTrace_{q} : 12 * pencilZ c{q} = pencilRHSZ {q} := by decide +kernel")
out.append("")
for q, n in levels:
    out.append(f"theorem pencilTrace_nonneg_{q} : 0 ≤ pencilZ c{q} := by decide +kernel")
print("\n".join(out))
