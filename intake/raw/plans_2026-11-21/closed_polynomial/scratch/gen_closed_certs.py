# Generator for the per-level kernel checks of ClosedPolynomial.lean (§6), pattern of level_join/scratch/gen_hecke_two.py:
# reads the certificate names and sizes from the frozen definitions file, keeps the prime levels, and splices the Lean
# block between the markers `-- BEGIN GENERATED LEVELS` / `-- END GENERATED LEVELS` of ClosedCerts.lean.
# Usage (repository root):
#   /usr/bin/python3 intake/raw/plans_2026-11-21/closed_polynomial/scratch/gen_closed_certs.py \
#       Definitions/Def_RH_Tower_FillM8.lean intake/raw/plans_2026-11-21/closed_polynomial/ClosedCerts.lean [q ...]
# Optional trailing levels restrict the block (for timing tests).
import re, sys
src = open(sys.argv[1]).read()
target = sys.argv[2]
only = [int(a) for a in sys.argv[3:]]
def isprime(n): return n > 1 and all(n % d for d in range(2, int(n ** 0.5) + 1))
levels = []
for m in re.finditer(r"^def c(\d+) : BrandtCert (\d+) :=", src, re.M):
    q, n = int(m.group(1)), int(m.group(2))
    if isprime(q) and (q, n) not in levels: levels.append((q, n))
assert len(levels) == 58, len(levels)
if only: levels = [(q, n) for (q, n) in levels if q in only]
out = []
def sec(title): out.append(""); out.append(f"/-! {title} -/"); out.append("")
sec("### Rung 1: the Hasse criteria of `j = 8000` and `j = −3375` at each certified level (kernel)")
for q, n in levels:
    out.append(f"theorem hasse_8000_{q} : hasse {q} (f8000 {q}) = 0 ↔ chi8mZ {q} = -1 := by")
    out.append(f"  rw [f8000_eq, hasse_uv {q} (by norm_num)]; decide +kernel")
for q, n in levels:
    out.append(f"theorem hasse_3375_{q} : hasse {q} (f3375 {q}) = 0 ↔ chi7mZ {q} = -1 := by")
    out.append(f"  rw [f3375_eq, hasse_tri {q} (by norm_num)]; decide +kernel")
sec("### Rung 1: the count of supersingular roots is the coin formula at each certified level")
for q, n in levels:
    out.append(f"theorem ssRootsTwo_{q} : 2 * ssRootsTwo {q} = traceTwoZ {q} :=")
    out.append(f"  ssRootsTwo_of {q} (@hasse_1728 {q} ⟨by norm_num⟩ (by norm_num)) hasse_8000_{q} hasse_3375_{q}")
    out.append(f"    (by decide) (by decide) (by decide)")
sec("### Rung 1: the Brandt trace is the count of supersingular roots at each certified level")
for q, n in levels:
    out.append(f"theorem trace_eq_ssRoots_{q} : trB c{q} = ssRootsTwo {q} := by")
    out.append(f"  have h1 := traceTwo_{q}; have h2 := ssRootsTwo_{q}; omega")
sec("### Rung 2: the coin formula read off `phi4diag` at each certified level")
for q, n in levels:
    out.append(f"theorem traceFour_{q} : 2 * (trBFour c{q} - {n}) = traceFourZ {q} := by")
    out.append(f"  have h1 := traceSq_{q}")
    out.append(f"  have h2 := traceSqZ_ssCount {q} (by norm_num)")
    out.append(f"  rw [show RH.FillM8.ssCount {q} = {n} by decide] at h2")
    out.append(f"  unfold trBFour; omega")
sec("### Rung 3: the coin formula read off `phi8diag` at each certified level (kernel)")
for q, n in levels:
    if q == 11: continue   # traceEight_11 is stated in ClosedPolynomial.lean §4
    out.append(f"theorem traceEight_{q} : trBCube c{q} - 5 * trB c{q} = traceEightZ {q} := by decide +kernel")
sec("### The rational roots of rungs 2 and 3 as coins: Hasse criteria at each certified level (kernel)")
for q, n in levels:
    out.append(f"theorem hasse_287496_{q} : hasse {q} (f287496 {q}) = 0 ↔ chi4Z {q} = -1 := by")
    out.append(f"  rw [f287496_eq, hasse_tri {q} (by norm_num)]; decide +kernel")
for q, n in levels:
    out.append(f"theorem hasse_54000_{q} : hasse {q} (f54000 {q}) = 0 ↔ chi3Z {q} = -1 := by")
    out.append(f"  rw [f54000_eq, hasse_tri {q} (by norm_num)]; decide +kernel")
for q, n in levels:
    out.append(f"theorem hasse_16581375_{q} : hasse {q} (f16581375 {q}) = 0 ↔ chi7mZ {q} = -1 := by")
    out.append(f"  rw [f16581375_eq, hasse_tri {q} (by norm_num)]; decide +kernel")
block = "\n".join(out) + "\n"
text = open(target).read()
a = text.index("-- BEGIN GENERATED LEVELS")
b = text.index("-- END GENERATED LEVELS")
text = text[:a] + "-- BEGIN GENERATED LEVELS (scratch/gen_closed_certs.py)\n" + block + text[b:]
open(target, "w").write(text)
print(f"spliced {len(levels)} levels, {block.count('theorem ')} theorems")
