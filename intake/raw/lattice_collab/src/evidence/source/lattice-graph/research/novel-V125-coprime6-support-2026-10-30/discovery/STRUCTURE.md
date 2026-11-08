# V125 structural discovery

Exact external calculations, 2026-10-30. These tests do not supply the open
Lean classification of all actual source paths.

## A formula for every retained pair

Here Re means the **octavian scalar coordinate0** of the ⋆ product, not the
real part at a complex embedding of the commutative field.

Every one of V124's 288 positive survivor paths has a unique negative mate
with the same full transformation under

    (x,z) ↦ (conj(x), z'),
    z' = ((x⋆z)⋆x)/2 = Re(x⋆z)x − conj(z),       N(x)=2.

The trace `2 Re(x⋆z)` across all 576 paths is 0 (360 paths), −2 and +2
(72 each), −4 and +4 (36 each). Thus Re(x⋆z) is integral throughout the
retained set. `structure.py/json` records the unique opposite-sign factor
indices, recomputes both complete matrices for every pair from the original
multiplication table, and asserts equality to each other and to the same
V124 certified matrix class.

The identity is the norm-two case of the prior Moufang/reflection sandwich
algebra (V112 `operators/OPERATORS.md`), not a newly discovered Moufang law.
Its use here replaces an arbitrary matching of 144 matrices with an explicit
factor-preserving rule. Integral Re(x⋆z) gives actual lattice membership of
z' by integer linear closure and conjugation. The rule preserves the scalar
part and is involutive. Its universal intended-object proof is being supplied
separately in `../pairing/`; this finite observation is not that proof.

The remaining sufficient arithmetic target is now:

    matching a coprime6 return profile ⇒ Re(x⋆z) ∈ ℤ.

It must hold for both source orders. The denominator bridge supplies
integrality of nine times the source profile on the entire physical lattice.
Proving that condition forces integral Re(x⋆z) would put every matching path
inside the paired domain. After exact finite-sum reindexing, the signed
profile coefficient would vanish. None of these open links is inferred solely
from the retained list.

## A frame for further classification

The 16 norm-two lifts in the certificate are eight mutually orthogonal
antipodal pairs. Select the representative whose first nonzero coordinate is
positive. If X has their stored scale-12 rows and W=diag(1,2,3,6,1,2,3,6),
the exact identity is X W Xᵀ = 288 I. Frame coordinates c_j=⟨v,x_j⟩ satisfy
v=Σ c_j x_j/2 and N(v)=Σ c_j²/2.

For the original lattice basis B/12, its frame coordinate matrix is
C=X W B/144. Every column belongs to the standard E8 lattice (all coordinates
integral or all half-integral, with even coordinate sum), and det C=1.
Together with the standard E8 covolume1 fact this is an external algebraic
identification; that identification has not been supplied as a Lean theorem.
The exact matrices are in `structure.json`.

Positive survivors are exactly the Cartesian product of these16 norm-two
lifts and18 norm-three lifts **within the retained certificate**. The negative
mates use48 distinct norm-three lifts. This asymmetry is why reversing the
same two factors is not the pairing. The frame suggests a smaller explicit
classification than enumerating arbitrary ordered pairs; it does not itself
prove no other canonical-shell paths pass the tests.

## Two shortcuts rejected

1. Necessary **2-adic basis integrality alone** does not imply even trace.
   The new `trace_screen.cpp` groups every cached source path by trace parity
   and that predicate. It finds114688 odd-trace passing paths. This is a new
   parity question, not a repeat of V124's coprime6 scan. Do not strengthen the
   target to all odd returns from this proposed parity argument.
2. **Integrality at input1 alone** is insufficient. Using the frame, enumerate
   norm-six vectors by k=2c, Σk_j²=48, all k_j of the same parity and Σk_j
   divisible by4. All60480 generated vectors pass original lattice membership
   and norm checks. Of672 with `9Q(w)/6^4` integral,368 have odd trace. The
   explicit vectors and exact values are retained in `structure.json`.
   This rejects the proposed norm-six shortcut; it does not assert every such
   w participates in a matching source profile.

## The user's fusion identity

The exact supplied equations are already `Generations.fusion_real` and
`Generations.fusion` in `Generations/Lock24.lean:103,125`. The component body
matches the saved merged source, with named standard-axiom audits in
`scratch/full_build.log:636,639`; the all-source audit and ascent map already
record them. Reuse them rather than re-prove or announce them as new.

They constrain ordinary field multiplication and the rotation/energy
character relation. The current path reversal uses octavian ⋆ and an integral
real-part condition. No implication from fusion to that missing condition is
established here. In particular, the two multiplication operations must not
be interchanged. The exact energy coupling remains available for a future
argument that explicitly supplies this connection.

## Reproduction

From the repository root, without modifying V124:

```sh
python3 lattice-graph/research/novel-V125-coprime6-support-2026-10-30/discovery/structure.py
clang++ -O3 -std=c++17 -pthread lattice-graph/research/novel-V125-coprime6-support-2026-10-30/discovery/trace_screen.cpp -o /tmp/v125-trace-screen
/tmp/v125-trace-screen lattice-graph/research/novel-V124-sign-memory-2026-10-30/discovery/counts/filter-input.txt lattice-graph/research/novel-V124-sign-memory-2026-10-30/discovery/counts/basis12.txt /tmp/v125-odd-trace-survivors.csv 16
```

The first command requires numpy/sympy and writes only the new discovery
artifacts. Exact integer/rational arithmetic and integer square-root bounds
are used. The second uses16 CPU threads; output order can vary by scheduling.
No floating-point or GPU result supplies a rejection or mathematical proof.
