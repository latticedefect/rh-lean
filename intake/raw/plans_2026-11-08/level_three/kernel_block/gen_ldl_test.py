"""Kernel throughput test for the 70x70 block's last step (intake; not a certificate).
Writes a Lean file: random integer L (unit lower), D > 0, A = L D L^T computed here exactly, one
definition per row, and a Lean Bool checker `ldlCheck L D A` (List folds over Int) that the kernel
evaluates by `decide +kernel`.
Usage: python3 gen_ldl_test.py n bits out.lean"""
import random, sys
n, bits, out = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3]
random.seed(20261108)
L = [[(1 if i == j else (random.getrandbits(bits) - (1 << (bits - 1)) if j < i else 0)) for j in range(n)] for i in range(n)]
D = [random.getrandbits(bits) + 1 for _ in range(n)]
A = [[sum(L[i][k] * D[k] * L[j][k] for k in range(n)) for j in range(n)] for i in range(n)]
def row(r): return "[" + ", ".join(str(v) for v in r) + "]"
defs = []
for name, M in (("L", L), ("A", A)):
    for i, r in enumerate(M):
        defs.append(f"def {name}r{i} : List Int := {row(r)}")
    defs.append(f"def {name}0 : List (List Int) := [" + ", ".join(f"{name}r{i}" for i in range(n)) + "]")
with open(out, "w") as f:
    f.write(f"""/-! Kernel throughput test (intake, not a certificate): n = {n}, entries ~2^{bits}. -/
namespace RH.LevelThree.KernelTest

/-- `∑ₖ Lᵢₖ Dₖ Lⱼₖ`. -/
def ldlEntry (Li Lj D : List Int) : Int :=
  ((Li.zip Lj).zip D).foldl (fun s ((x, y), d) => s + x * d * y) 0

/-- every entry of `A` equals `(L D Lᵀ)ᵢⱼ`. -/
def ldlCheck (L : List (List Int)) (D : List Int) (A : List (List Int)) : Bool :=
  (L.zip A).all fun (Li, Ai) => (L.zip Ai).all fun (Lj, aij) => ldlEntry Li Lj D == aij

""" + "\n\n".join(defs) + f"""

def D0 : List Int := {row(D)}

theorem ldl_ok : ldlCheck L0 D0 A0 = true := by decide +kernel

end RH.LevelThree.KernelTest
""")
