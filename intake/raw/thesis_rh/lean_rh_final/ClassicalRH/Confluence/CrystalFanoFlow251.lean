/-
# CrystalFanoFlow251 — the block's nowhere-zero flow lands in one quaternion line (251)

Receipt 204 (2026-07-10, `sage/204_block_face_labels_f2cubed.sage` from
feed 202b), level-251 entry: a deterministic labeling of the twelve CDC
faces into F₂³ (the octonion-bit space — 8 = 2³ families, 7 nonzero
values = the Fano points) with the two faces covering each edge labeled
distinctly. The induced edge flow φ(e) = ℓ(f_a) + ℓ(f_b) is NOWHERE-ZERO
— and its values use only {e₁, e₂, e₁e₂} = ONE Fano line = one
quaternion subalgebra line of the octonions. The block of the mult-2
golden prime p = 251 (H = 22, receipt 130's generation ladder) carries a
nowhere-zero F₂²-flow (a 4-flow), strictly stronger than the 8-flow the
Cycle Double Cover theorem guarantees: the third octonion bit is dead
(`flow_in_quaternion_line`).

Kernel facts (all by decide on receipt-204 literals):
* `facesV_matches`          — the indexed faces equal
  `CrystalDoubleCover251.faces` (weld, no literal drift);
* `flow_nowhere_zero`       — φ(e) ≠ 0 on all 32 block edges;
* `flow_in_quaternion_line` — third coordinate identically 0 (the 4-flow);
* `coord_supports_even`     — each coordinate support is an even subgraph
  (every vertex of even degree): the Jaeger two-even-subgraph form;
* `value_classes_13_10_9`   — the partition of the 32 edges by flow value
  (13/10/9, vs the 167 draw's 10/5/6 — the pattern is tower-portable,
  not the numbers).

Note: at this level rank_faces = 10 < 12 = cycle_space_dim (this draw;
`spaces_equal = false` in the receipt) — the twelve labeled faces don't
span the full [32,21]₂ cycle space (E − V + 1 = 32 − 21 + 1 = 12), the
same qualitative picture as the 167 draw (rank 7 < dim 8 there).

Corpus coordinates (rebuild rule): the coordinate supports are elements
of the block's cycle space, a binary code — the corpus's code language
is `SpherePacking/Dim24/Uniqueness/BS81/CodingTheory/{Defs,LinearCode}.lean`
(`Submodule (ZMod 2) (BinWord n)`); the octonion frame is
`SpherePacking/Dim8/E8/Basic.lean` (E₈ = the integral octonions, rank
8 = 2³). Identification-grade reading (ledger 2026-07-10 "continued
12"): the flow knows its algebra — quaternion crystal, quaternion line,
tower-portable to 251. Background lane: no root-socket claim.
-/
import ClassicalRH.Confluence.CrystalDoubleCover251

namespace ClassicalRH.Confluence.CrystalFanoFlow251

open CrystalDoubleCover251

/-- Face labels in F₂³ (receipt 204: greedy labels
[0,1,0,1,2,3,0,1,1,0,1,0], bit k of label n as coordinate k). -/
def faceLabel : Fin 12 → (ZMod 2) × (ZMod 2) × (ZMod 2) :=
  ![(0, 0, 0), (1, 0, 0), (0, 0, 0), (1, 0, 0), (0, 1, 0), (1, 1, 0),
    (0, 0, 0), (1, 0, 0), (1, 0, 0), (0, 0, 0), (1, 0, 0), (0, 0, 0)]

/-- The twelve faces, indexed (receipt-202b literals, as in
`CrystalDoubleCover251.faces`). -/
def facesV : Fin 12 → List (Fin 32) :=
  ![[0, 1], [0, 1],
    [2, 3, 4, 6, 8, 11],
    [2, 3, 5, 10],
    [4, 5, 7, 8, 9, 12, 14, 19, 20, 22, 23, 27, 28, 31],
    [6, 7, 9, 10, 11, 12, 13, 16, 17, 18, 19, 24, 25, 27, 29],
    [13, 14, 15, 17, 20, 21, 31],
    [15, 16, 18, 23, 30],
    [21, 22], [24, 26], [25, 26],
    [28, 29, 30]]

/-- Weld: the indexed faces are exactly the double cover's face list. -/
theorem facesV_matches : List.ofFn facesV = faces := by decide

/-- The edge flow: sum of the labels of the faces containing the edge. -/
def edgeFlow (e : Fin 32) : (ZMod 2) × (ZMod 2) × (ZMod 2) :=
  ∑ i : Fin 12, if e ∈ facesV i then faceLabel i else 0

/-- **The flow is nowhere zero** — every block edge carries a nonzero
element of F₂³ (a Fano point). -/
theorem flow_nowhere_zero : ∀ e : Fin 32, edgeFlow e ≠ 0 := by decide

/-- **The flow lands in one quaternion line**: the third octonion bit is
identically zero — the block carries a nowhere-zero F₂²-flow (4-flow),
strictly stronger than the CDC-guaranteed 8-flow. -/
theorem flow_in_quaternion_line : ∀ e : Fin 32, (edgeFlow e).2.2 = 0 := by
  decide

/-- Degree of vertex `v` in the support of flow coordinate `k`. -/
def flowDeg (k : Fin 3) (v : ℕ) : ℕ :=
  (((List.finRange 32).filter (fun e =>
      (match k with
       | 0 => (edgeFlow e).1
       | 1 => (edgeFlow e).2.1
       | 2 => (edgeFlow e).2.2) = 1)).map blockEdges).foldl
    (fun acc p => acc + (if p.1 = v then 1 else 0) + (if p.2 = v then 1 else 0)) 0

/-- **Each coordinate support is an even subgraph** — every vertex has
even degree on it (the flow-coordinate cycles of the [32,21]₂ code). -/
theorem coord_supports_even :
    ∀ k : Fin 3, ∀ v ∈ List.range 21, flowDeg k v % 2 = 0 := by decide

/-- The partition of the 32 edges by flow value: 13 carry e₁, 10 carry
e₂, 9 carry e₁e₂ (receipt 204 classes 13/10/9). -/
theorem value_classes_13_10_9 :
    ((List.finRange 32).filter (fun e => edgeFlow e = (1, 0, 0))).length = 13 ∧
    ((List.finRange 32).filter (fun e => edgeFlow e = (0, 1, 0))).length = 10 ∧
    ((List.finRange 32).filter (fun e => edgeFlow e = (1, 1, 0))).length = 9 := by
  decide

end ClassicalRH.Confluence.CrystalFanoFlow251
