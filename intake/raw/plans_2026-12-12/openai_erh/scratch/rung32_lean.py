# Writes ../Rung32.lean: the certified Construction A bases of the two rank-32 codes (Tom: "Rank-32 rung",
# "move and build everything here"). Generators are the codes' formulas:
#   RM(2,5): row r is the monomial rmMono r of degree <= 2 on F_2^5, coordinate x read as its 5 bits;
#   QR(31): row t < 31 is the translate t + ({0} u nonresidues) on F_31, coordinate 31 (infinity) 0; row 31 is all ones.
# For each code: a systematic basis B (pivot rows lifted to 0/1, 2e_j off the pivots), W with red B = W gen,
# G = B B^T / 2, its integral inverse, and U with G = U + U^T.
import itertools, sys
from fractions import Fraction
N = 32
MONOS = [()] + [(i,) for i in range(5)] + list(itertools.combinations(range(5), 2))
def rm_rows():
    return [sum(1 << x for x in range(32) if all((x >> i) & 1 for i in S)) for S in MONOS]
def qr_rows():
    sq = {(y * y) % 31 for y in range(31)}
    rows = []
    for t in range(31):
        rows.append(sum(1 << x for x in range(31) if ((x - t) % 31 == 0 or ((x - t) % 31) not in sq)))
    rows.append((1 << 32) - 1)
    return rows

def basis_data(gens):
    k = len(gens)
    rows = [(g, 1 << i) for i, g in enumerate(gens)]
    piv = []; r = 0
    for col in range(N):
        p = next((i for i in range(r, k) if rows[i][0] >> col & 1), None)
        if p is None: continue
        rows[r], rows[p] = rows[p], rows[r]
        for i in range(k):
            if i != r and rows[i][0] >> col & 1:
                rows[i] = (rows[i][0] ^ rows[r][0], rows[i][1] ^ rows[r][1])
        piv.append(col); r += 1
    assert r == 16, r
    B, W = [], []
    for (w, t) in rows[:16]:
        B.append([(w >> x) & 1 for x in range(N)]); W.append([(t >> j) & 1 for j in range(k)])
    for c in range(N):
        if c not in piv:
            B.append([2 * int(x == c) for x in range(N)]); W.append([0] * k)
    G = [[sum(B[i][x] * B[j][x] for x in range(N)) // 2 for j in range(N)] for i in range(N)]
    n = N; A = [[Fraction(G[i][j]) for j in range(n)] + [Fraction(int(i == j)) for j in range(n)] for i in range(n)]
    for c in range(n):
        p = next(r for r in range(c, n) if A[r][c] != 0); A[c], A[p] = A[p], A[c]
        pv = A[c][c]; A[c] = [v / pv for v in A[c]]
        for r2 in range(n):
            if r2 != c and A[r2][c] != 0:
                f = A[r2][c]; A[r2] = [a - f * b for a, b in zip(A[r2], A[c])]
    Gi = [[A[i][n + j] for j in range(n)] for i in range(n)]
    assert all(v.denominator == 1 for row in Gi for v in row)
    Gi = [[int(v) for v in row] for row in Gi]
    U = [[G[i][j] if i < j else (G[i][i] // 2 if i == j else 0) for j in range(N)] for i in range(N)]
    assert all(G[i][i] % 2 == 0 for i in range(N))
    return B, W, G, Gi, U

def lit(M):
    return "!![" + ";\n    ".join(", ".join(str(v) for v in row) for row in M) + "]"

out = []
w = out.append
w("""import ConstructionA
import DoublingChain
import FrobTorus
import Mathlib.Tactic.NormNum.Prime

-- The matrices below are written by scratch/rung32_lean.py.

/-!
# The rank-32 rung

Rung `D = 32 = 2^5`, `p = 31`. Two codes of length 32 sit on it:
- the doubling side `RM(2, 5)`, whose words are the polynomials of degree at most 2 on `F₂⁵` (`rmGen`, one row per
  monomial);
- the Frobenius side, the extended quadratic-residue code on the 32 points of `P¹(F₃₁)`. Its generators are the 31
  translates of `{0} ∪ nonresidues`, with `0` at infinity, and the all-ones word (`qrGen`).

Each set of generators is pairwise orthogonal. Each code's Construction A has a certified basis of 32 vectors, with Gram
form `G = U + Uᵀ` and an integral inverse. So:
- `rm_lattice`, `qr_lattice`: each Construction A, with half the dot product, is isometric to `ℤ³²` with an even form of
  determinant `±1`. Both are even unimodular lattices of rank 32.
- `rung32_kerr`: the Kerr hole of rung 32 has horizons `½` and `31/2`, the Frobenius pair `{1, 31}`.
- `rung32_frob_torus`: in `PSL(2, F₃₁)` the Frobenius inversion doubles the 16-element torus to exactly 32.
-/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace RH.OpenAIERH.Tensor

open Matrix

/-- The 16 monomials of degree at most 2 in 5 variables. -/
def rmMono : Fin 16 → List ℕ :=
  ![[], [0], [1], [2], [3], [4], [0, 1], [0, 2], [0, 3], [0, 4], [1, 2], [1, 3], [1, 4], [2, 3], [2, 4], [3, 4]]

/-- `RM(2, 5)`: row `r` is the monomial `rmMono r` evaluated at the point `x` of `F₂⁵`, read as its bits. -/
def rmGenF : Matrix (Fin 16) (Fin 32) (ZMod 2) :=
  fun r x => if (rmMono r).all (fun i => x.val / 2 ^ i % 2 == 1) then 1 else 0

/-- `d` is a square mod 31 (including `0`). -/
def isSq31 (d : ℕ) : Bool := (List.range 31).any (fun y => y * y % 31 == d)

/-- The extended quadratic-residue code on `P¹(F₃₁)`: row `t < 31` is the translate `t + ({0} ∪ nonresidues)`, with `0` at
infinity (coordinate 31); row 31 is the all-ones word. -/
def qrGenF : Matrix (Fin 32) (Fin 32) (ZMod 2) :=
  fun t x => if t.val = 31 then 1 else
    if x.val < 31 ∧ ((x.val + 31 - t.val) % 31 = 0 ∨ isSq31 ((x.val + 31 - t.val) % 31) = false) then 1 else 0
""")
for name, rows, k in (("rm", rm_rows(), 16), ("qr", qr_rows(), 32)):
    B, W, G, Gi, U = basis_data(rows)
    genlit = [[(g >> x) & 1 for x in range(N)] for g in rows]
    w(f"""
/-- The generators of the {'doubling-side' if name == 'rm' else 'Frobenius-side'} code, as a literal matrix. -/
def {name}Gen : Matrix (Fin {k}) (Fin 32) (ZMod 2) :=
  {lit(genlit)}

/-- The literal generators are the formula. -/
theorem {name}Gen_eq : {name}Gen = {name}GenF := by
  decide +kernel

/-- A basis of the Construction A lattice, one vector per row. -/
def {name}B : Matrix (Fin 32) (Fin 32) ℤ :=
  {lit(B)}

/-- The reduction of each basis vector as a combination of the generators. -/
def {name}W : Matrix (Fin 32) (Fin {k}) (ZMod 2) :=
  {lit(W)}

/-- The Gram form, half the dot products of the basis. -/
def {name}G : Matrix (Fin 32) (Fin 32) ℤ :=
  {lit(G)}

/-- The inverse of the Gram form, which is integral. -/
def {name}Ginv : Matrix (Fin 32) (Fin 32) ℤ :=
  {lit(Gi)}

/-- The upper half of the Gram form. -/
def {name}U : Matrix (Fin 32) (Fin 32) ℤ :=
  {lit(U)}

theorem {name}_orth : {name}Gen * {name}Genᵀ = 0 := by decide +kernel
theorem {name}_W : {name}B.map (Int.cast : ℤ → ZMod 2) = {name}W * {name}Gen := by decide +kernel
theorem {name}_gram : {name}B * {name}Bᵀ = (2 : ℤ) • {name}G := by decide +kernel
theorem {name}_inv : {name}Ginv * {name}G = 1 := by decide +kernel
theorem {name}_recon : {name}Bᵀ * {name}Ginv * {name}B = (2 : ℤ) • (1 : Matrix (Fin 32) (Fin 32) ℤ) := by decide +kernel
theorem {name}_U : {name}G = {name}U + {name}Uᵀ := by decide +kernel

/-- Construction A of the {'doubling-side code `RM(2, 5)`' if name == 'rm' else 'Frobenius-side quadratic-residue code'},
with half the dot product, is isometric to `ℤ³²` with an even form of determinant `±1`. -/
theorem {name}_lattice :
    (∃ e : (Fin 32 → ℤ) ≃+ constrA {name}GenF,
      ∀ c c', (e c : Fin 32 → ℤ) ⬝ᵥ (e c' : Fin 32 → ℤ) = 2 * (c ⬝ᵥ ({name}G *ᵥ c'))) ∧
    (∀ c : Fin 32 → ℤ, (2 : ℤ) ∣ c ⬝ᵥ ({name}G *ᵥ c)) ∧ IsUnit {name}G.det := by
  rw [← {name}Gen_eq]
  exact ⟨constrA_iso {name}Gen {name}B {name}G {name}Ginv {name}W {name}_orth {name}_W {name}_gram {name}_inv {name}_recon,
    gram_even {name}G {name}U {name}_U, det_isUnit {name}G {name}Ginv {name}_inv⟩
""")
w("""
/-- The Kerr hole of rung 32 has horizons `½` and `31/2`: the Frobenius pair `{1, 31}`. -/
theorem rung32_kerr :
    kerrRm (rungMass (2 ^ 5)) (rungSpin (2 ^ 5)) = 1 / 2 ∧ kerrRp (rungMass (2 ^ 5)) (rungSpin (2 ^ 5)) = 31 / 2 := by
  have h : (2 : ℝ) ≤ 2 ^ 5 := by norm_num
  refine ⟨(rung_horizons h).1, ?_⟩
  rw [(rung_horizons h).2]
  norm_num

/-- `2⁵ − 1 = 31` is prime. -/
instance fact_prime_thirtyone : Fact (2 ^ 5 - 1).Prime := ⟨by norm_num⟩

/-- At `q = 31`, the rank-32 rung: the torus of `PSL(2, F₃₁)` has 16 elements and the Frobenius inversion doubles it to 32. -/
theorem rung32_frob_torus :
    ∃ S : Subgroup (CFSG.BenderSuzuki.MatrixGroups.PSL2MatrixGroup (ZMod (2 ^ 5 - 1))),
      ∃ w : CFSG.BenderSuzuki.MatrixGroups.PSL2MatrixGroup (ZMod (2 ^ 5 - 1)),
      IsCyclic S ∧ Nat.card S = 16 ∧ w ∉ S ∧ w * w = 1 ∧
      (∀ t : CFSG.BenderSuzuki.MatrixGroups.PSL2MatrixGroup (ZMod (2 ^ 5 - 1)), t ∈ S → w * t * w⁻¹ = t⁻¹) ∧
      Nat.card (S ⊔ Subgroup.zpowers w :
        Subgroup (CFSG.BenderSuzuki.MatrixGroups.PSL2MatrixGroup (ZMod (2 ^ 5 - 1)))) = 32 :=
  frob_inversion_doubles (by norm_num)

end RH.OpenAIERH.Tensor
""")
open(sys.argv[1], "w").write("".join(out))
print("written")
