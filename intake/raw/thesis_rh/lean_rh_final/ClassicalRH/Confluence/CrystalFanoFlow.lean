/-
# CrystalFanoFlow — the block's nowhere-zero flow lands in one quaternion line

Receipt 204 (2026-07-10, `sage/204_block_face_labels_f2cubed.sage` from
feed 202): a deterministic labeling of the nine CDC faces into F₂³ (the
octonion-bit space — 8 = 2³ families, 7 nonzero values = the Fano
points) with the two faces covering each edge labeled distinctly. The
induced edge flow φ(e) = ℓ(f_a) + ℓ(f_b) is NOWHERE-ZERO — and its
values use only {e₁, e₂, e₁e₂} = ONE Fano line = one quaternion
subalgebra line of the octonions. The block of the QUATERNION Brandt
matrix B₂(167) carries a nowhere-zero F₂²-flow (a 4-flow), strictly
stronger than the 8-flow the Cycle Double Cover theorem guarantees:
the third octonion bit is dead (`flow_in_quaternion_line`).

Kernel facts (all by decide on receipt-204 literals):
* `facesV_matches`          — the indexed faces equal `CrystalDoubleCover.faces`
  (weld, no literal drift);
* `flow_nowhere_zero`       — φ(e) ≠ 0 on all 21 block edges;
* `flow_in_quaternion_line` — third coordinate identically 0 (the 4-flow);
* `coord_supports_even`     — each coordinate support is an even subgraph
  (every vertex of even degree): the Jaeger two-even-subgraph form,
  supports of sizes 16 and 11, union = all 21 edges;
* `value_classes_10_5_6`    — the partition of the 21 edges by flow value.

Corpus coordinates (rebuild rule): the coordinate supports are elements
of the block's cycle space, a [21,8]₂ binary code — the corpus's code
language is `SpherePacking/Dim24/Uniqueness/BS81/CodingTheory/
{Defs,LinearCode}.lean` (`Submodule (ZMod 2) (BinWord n)`); the octonion
frame is `SpherePacking/Dim8/E8/Basic.lean` (E₈ = the integral
octonions, rank 8 = 2³). Identification-grade reading (ledger 2026-07-10
"continued 12"): the flow knows its algebra — quaternion crystal,
quaternion line. Background lane: no root-socket claim.
-/
import ClassicalRH.Confluence.CrystalDoubleCover

namespace ClassicalRH.Confluence.CrystalFanoFlow

open CrystalDoubleCover

/-- Face labels in F₂³ (receipt 204: greedy labels [0,1,0,1,1,2,2,3,2],
bit k of label n as coordinate k). -/
def faceLabel : Fin 9 → (ZMod 2) × (ZMod 2) × (ZMod 2) :=
  ![(0, 0, 0), (1, 0, 0), (0, 0, 0), (1, 0, 0), (1, 0, 0),
    (0, 1, 0), (0, 1, 0), (1, 1, 0), (0, 1, 0)]

/-- The nine faces, indexed (receipt-202 literals, as in
`CrystalDoubleCover.faces`). -/
def facesV : Fin 9 → List (Fin 21) :=
  ![[0, 1], [0, 1],
    [2, 3, 4, 5, 7, 9, 14, 16, 18, 19, 20],
    [2, 3, 4, 8, 11, 12, 13, 14, 15, 18],
    [5, 6], [6, 7],
    [8, 9, 10, 12],
    [10, 11, 13, 17, 19, 20],
    [15, 16, 17]]

/-- Weld: the indexed faces are exactly the double cover's face list. -/
theorem facesV_matches : List.ofFn facesV = faces := by decide

/-- The edge flow: sum of the labels of the faces containing the edge. -/
def edgeFlow (e : Fin 21) : (ZMod 2) × (ZMod 2) × (ZMod 2) :=
  ∑ i : Fin 9, if e ∈ facesV i then faceLabel i else 0

/-- **The flow is nowhere zero** — every block edge carries a nonzero
element of F₂³ (a Fano point). -/
theorem flow_nowhere_zero : ∀ e : Fin 21, edgeFlow e ≠ 0 := by decide

/-- **The flow lands in one quaternion line**: the third octonion bit is
identically zero — the block carries a nowhere-zero F₂²-flow (4-flow),
strictly stronger than the CDC-guaranteed 8-flow. -/
theorem flow_in_quaternion_line : ∀ e : Fin 21, (edgeFlow e).2.2 = 0 := by
  decide

/-- Degree of vertex `v` in the support of flow coordinate `k`. -/
def flowDeg (k : Fin 3) (v : ℕ) : ℕ :=
  (((List.finRange 21).filter (fun e =>
      (match k with
       | 0 => (edgeFlow e).1
       | 1 => (edgeFlow e).2.1
       | 2 => (edgeFlow e).2.2) = 1)).map blockEdges).foldl
    (fun acc p => acc + (if p.1 = v then 1 else 0) + (if p.2 = v then 1 else 0)) 0

/-- **Each coordinate support is an even subgraph** — every vertex has
even degree on it (the flow-coordinate cycles of the [21,8]₂ code). -/
theorem coord_supports_even :
    ∀ k : Fin 3, ∀ v ∈ List.range 15, flowDeg k v % 2 = 0 := by decide

/-- The partition of the 21 edges by flow value: 10 carry e₁, 5 carry
e₂, 6 carry e₁e₂ (receipt 204 classes 10/5/6). -/
theorem value_classes_10_5_6 :
    ((List.finRange 21).filter (fun e => edgeFlow e = (1, 0, 0))).length = 10 ∧
    ((List.finRange 21).filter (fun e => edgeFlow e = (0, 1, 0))).length = 5 ∧
    ((List.finRange 21).filter (fun e => edgeFlow e = (1, 1, 0))).length = 6 := by
  decide

end ClassicalRH.Confluence.CrystalFanoFlow
