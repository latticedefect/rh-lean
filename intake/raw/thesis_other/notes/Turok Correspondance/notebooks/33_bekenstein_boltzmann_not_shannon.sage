# 33_bekenstein_boltzmann_not_shannon.sage  (2026-09-04)
# The Bekenstein coefficient as a Boltzmann count of cascade-fold addresses, against the Shannon measures that do
# not give 1/4, and the per-rung coefficient 1/(S+1).  Stands on 04_substrate/sage/36_cascade_shell_count.sage
# (1+2+4+8 = 15; orbit-b top-4/bottom-8 means) and 37_fold_counting_entropy.sage (the entropy-measure table),
# and on notebook 18 for the post-surgery trace split (core trace 1, shed trace 3).  Numbers only.
from sage.all import *
import math
B = BrandtModule(167).hecke_matrix(2); n = B.nrows()
print("=== (a) fold address space ===")
print("folds sigma_1 = tr B =", B.trace(), "; states 2^4 =", 2**4, "; nonzero 2^4 - 1 =", 2**4 - 1, "= dim B_2(167) =", n)
print("1 + 2 + 4 + 8 =", 1+2+4+8, "; charpoly split 1 + 2 + 12 with 12 = 4 + 8")
eigs = sorted([float(e) for e in B.eigenvalues()], reverse=True)
phi = (1+math.sqrt(5))/2
ob = [e for e in eigs if abs(e-3) > 1e-9 and abs(e-(phi-1)) > 1e-6 and abs(e+phi) > 1e-6]
print("orbit-b eigenvalues sorted:", [round(e,4) for e in ob])
print("top-4 mean %.4f (expected +2.13) ; bottom-8 mean %.4f (expected -0.81) ; signs top-4 %s bottom-8 %s" %
      (sum(ob[:4])/4, sum(ob[4:])/8, [int(e>0) for e in ob[:4]], [int(e>0) for e in ob[4:]]))
print()
print("=== (b) entropy measures and their reciprocals ===")
H = lambda ps: -sum(p*math.log2(p) for p in ps if p > 0)
tot = sum(abs(e) for e in eigs); spec = [abs(e)/tot for e in eigs]
rows = [("Boltzmann log2(2^sigma_1)", math.log2(16)), ("per-shell log2(rank E8)", math.log2(8)),
        ("Shannon H(4/7,3/7)", H([4/7,3/7])), ("Shannon H(6/7,1/7)", H([6/7,1/7])), ("Shannon spectral weight", H(spec))]
for name, val in rows: print("%-28s %.6f bits   1/bits = %.6f" % (name, val, 1/val))
print("Bekenstein 1/4 = %.6f ; exact from: Boltzmann only" % 0.25)
print()
print("=== (c) trace split after surgery (core {1..10,13,14}, shed {0,11,12}) ===")
core = [1,2,3,4,5,6,7,8,9,10,13,14]; shed = [0,11,12]
tc = sum(B[i,i] for i in core); tsd = sum(B[i,i] for i in shed)
print("tr core =", tc, "; tr shed =", tsd, "; tr core / tr full =", QQ(tc)/B.trace())
print()
print("=== (d) per-rung coefficient 1/(S+1) and the magic-angle time fraction 1/(q+1) ===")
for d, S, q in [(8,3,3), (16,7,7), (24,11,11)]:
    print("d = %2d : S = %2d : 1/(S+1) = 1/%d ;  q = %2d : cos^2 = 1/(q+1) = 1/%d" % (d, S, S+1, q, q+1))
print("END 33")
