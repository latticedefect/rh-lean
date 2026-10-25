import RHClose.GoldenGamma2LocalObstruction

/-!
# GoldenGamma2Parallelogram -- the exact mixed two-shell block

This file expands the two ordered mixed terms in the carré-du-champ square
for two commuting translations.  At constant rates the whole mixed block is
one nonnegative mixed-second-difference square.  For the actual ground-state
jump rates, the coefficient of the only term linear in the mixed difference
is a discrete difference of one scalar Pólya profile.  This is algebra only;
no curvature sign or RH claim is assumed.
-/

namespace RHClose.GoldenGamma2Parallelogram

noncomputable section

open RHClose.GoldenEighth
open RHClose.InvolutedBornWave

/-- The sum of the two ordered `(s,t)` and `(t,s)` contributions to local
`Gamma_2`.  Here `rateSAtT` is the `s`-rate after translating by `t`, `ds` and
`dt` are the two first differences, and `mixed` is `Delta_t Delta_s f`. -/
def mixedGamma2Pair
    (rateS rateT rateSAtT rateTAtS ds dt mixed : ℝ) : ℝ :=
  (1 / 4 : ℝ) * rateT *
      (rateSAtT * (ds + mixed) ^ 2 - rateS * ds ^ 2) -
    (1 / 2 : ℝ) * rateT * dt *
      (rateSAtT * (ds + mixed) - rateS * ds) +
    (1 / 4 : ℝ) * rateS *
      (rateTAtS * (dt + mixed) ^ 2 - rateT * dt ^ 2) -
    (1 / 2 : ℝ) * rateS * ds *
      (rateTAtS * (dt + mixed) - rateT * dt)

/-- Exact separation into the positive mixed-difference coefficient, the
rate-transport imbalance, and the remaining variable-rate curvature form. -/
theorem mixedGamma2Pair_expansion
    (rateS rateT rateSAtT rateTAtS ds dt mixed : ℝ) :
    mixedGamma2Pair rateS rateT rateSAtT rateTAtS ds dt mixed =
      (rateT * rateSAtT + rateS * rateTAtS) / 4 * mixed ^ 2 +
      (rateT * rateSAtT - rateS * rateTAtS) / 2 *
        (ds - dt) * mixed +
      rateT * (rateSAtT - rateS) / 4 * ds ^ 2 +
      rateS * (rateTAtS - rateT) / 4 * dt ^ 2 -
      (rateT * (rateSAtT - rateS) +
        rateS * (rateTAtS - rateT)) / 2 * ds * dt := by
  unfold mixedGamma2Pair
  ring

/-- For translation-invariant rates, all curvature corrections cancel and the
mixed pair is exactly one parallelogram square. -/
theorem mixedGamma2Pair_constantRates (rateS rateT ds dt mixed : ℝ) :
    mixedGamma2Pair rateS rateT rateS rateT ds dt mixed =
      rateS * rateT / 2 * mixed ^ 2 := by
  unfold mixedGamma2Pair
  ring

/-- Positive constant rates make the mixed two-shell block nonnegative. -/
theorem mixedGamma2Pair_constantRates_nonneg
    {rateS rateT ds dt mixed : ℝ}
    (hs : 0 ≤ rateS) (ht : 0 ≤ rateT) :
    0 ≤ mixedGamma2Pair rateS rateT rateS rateT ds dt mixed := by
  rw [mixedGamma2Pair_constantRates]
  positivity

/-- For the ground-state rate `c_s * phi(x+s) / denominator(x)`, the
transport imbalance is a common positive prefactor times the difference of
one scalar endpoint profile.  Reflection can therefore act on a scalar
curvature defect rather than on an arbitrary matrix. -/
theorem groundStateRate_transportImbalance
    (phi denominator : ℝ → ℝ) (coefficientS coefficientT x s t : ℝ) :
    (coefficientT * phi (x + t) / denominator x) *
          (coefficientS * phi (x + s + t) / denominator (x + t)) -
        (coefficientS * phi (x + s) / denominator x) *
          (coefficientT * phi (x + s + t) / denominator (x + s)) =
      coefficientS * coefficientT * phi (x + s + t) / denominator x *
        (phi (x + t) / denominator (x + t) -
          phi (x + s) / denominator (x + s)) := by
  ring

/-- The rate-transport imbalance has exactly the same two-weight completion as
the unequal golden-embedding square.  The left side is the mixed `H` block
after adding its canonical `D^2` payment.  The right side is a square plus the
positive harmonic-mean remainder `X*Y*D^2` (after division by `X+Y`). -/
theorem transportImbalance_paidSquare (X Y H D : ℝ) :
    (X + Y) *
        ((X + Y) / 4 * H ^ 2 +
          (X - Y) / 2 * D * H +
          (X + Y) / 4 * D ^ 2) =
      ((X + Y) * H + (X - Y) * D) ^ 2 / 4 +
        X * Y * D ^ 2 := by
  ring

/-- With nonnegative transported weights, the paid imbalance block is
manifestly nonnegative. -/
theorem transportImbalance_paidSquare_nonneg
    {X Y H D : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y) :
    0 ≤ (X + Y) / 4 * H ^ 2 +
      (X - Y) / 2 * D * H +
      (X + Y) / 4 * D ^ 2 := by
  by_cases hsum : X + Y = 0
  · have hx : X = 0 := by linarith
    have hy : Y = 0 := by linarith
    simp [hx, hy]
  · have hsum_pos : 0 < X + Y :=
      lt_of_le_of_ne (add_nonneg hX hY) (Ne.symm hsum)
    have hscaled :
        0 ≤ (X + Y) *
          ((X + Y) / 4 * H ^ 2 +
            (X - Y) / 2 * D * H +
            (X + Y) / 4 * D ^ 2) := by
      rw [transportImbalance_paidSquare]
      positivity
    apply nonneg_of_mul_nonneg_left _ hsum_pos
    simpa [mul_comm] using hscaled

/-! ## The payment is the Born square of the two paths around the plaquette -/

/-- The completed imbalance block is not an artificial diagonal correction.
It is exactly the weighted square of the two path-bending amplitudes `H + D`
and `H - D`.  These are the two embeddings through the opposite intermediate
vertices of the translated parallelogram. -/
theorem transportImbalance_paidBlock_eq_twoPathSquares (X Y H D : ℝ) :
    (X + Y) / 4 * H ^ 2 +
        (X - Y) / 2 * D * H +
        (X + Y) / 4 * D ^ 2 =
      (X * (H + D) ^ 2 + Y * (H - D) ^ 2) / 4 := by
  ring

/-- On an actual plaquette, `H + D` is the bend of the path through the
`t`-vertex. -/
theorem mixed_add_edgeImbalance_eq_pathBendT
    (fBase fAtS fAtT fAtST : ℝ) :
    (fAtST - fAtS - fAtT + fBase) +
        ((fAtS - fBase) - (fAtT - fBase)) =
      fAtST - 2 * fAtT + fBase := by
  ring

/-- On the same plaquette, `H - D` is the bend of the path through the
`s`-vertex. -/
theorem mixed_sub_edgeImbalance_eq_pathBendS
    (fBase fAtS fAtT fAtST : ℝ) :
    (fAtST - fAtS - fAtT + fBase) -
        ((fAtS - fBase) - (fAtT - fBase)) =
      fAtST - 2 * fAtS + fBase := by
  ring

/-- For the actual ground-state rates, multiplication by the invariant
density cancels the base denominator.  The two path weights share the
opposite-endpoint factor and differ only by the scalar profile `phi/denominator`
at the two intermediate vertices. -/
theorem integrated_groundState_pathWeights
    (phiBase phiAtS phiAtT phiAtST denominatorBase denominatorAtS
      denominatorAtT coefficientS coefficientT : ℝ)
    (hBase : denominatorBase ≠ 0) (hS : denominatorAtS ≠ 0)
    (hT : denominatorAtT ≠ 0) :
    denominatorBase * phiBase *
          ((coefficientT * phiAtT / denominatorBase) *
            (coefficientS * phiAtST / denominatorAtT)) =
        coefficientS * coefficientT * phiBase * phiAtST *
          (phiAtT / denominatorAtT) ∧
      denominatorBase * phiBase *
          ((coefficientS * phiAtS / denominatorBase) *
            (coefficientT * phiAtST / denominatorAtS)) =
        coefficientS * coefficientT * phiBase * phiAtST *
          (phiAtS / denominatorAtS) := by
  constructor <;> field_simp [hBase, hS, hT]

/-- The exact connector to the existing golden two-embedding identity.  Once
the orbit-closed generator square supplies the two path bends, their weighted
Born norm splits into a golden-normalized coherent channel and the already
proved nonnegative unequal-embedding remainder.  This theorem does not assert
that the generator supplies this block. -/
theorem twoPathSquares_eq_goldenPhoton_add_remainder
    (X Y H D a b : ℝ) (hsum : X + Y ≠ 0)
    (ha : a ^ 2 + a - 1 = 0) (hb : b ^ 2 + b - 1 = 0)
    (hab : a ≠ b) :
    (X * (H + D) ^ 2 + Y * (H - D) ^ 2) / 4 =
      (X + Y) / 4 *
        (orbitTraceCosSq (a + b) 2 *
            (H + embeddingImbalance X Y * D) ^ 2 +
          goldenEmbeddingRemainder X Y 1 H D) := by
  have hgold :
      (X * (H + D) ^ 2 + Y * (H - D) ^ 2) / (X + Y) =
        orbitTraceCosSq (a + b) 2 *
            (H + embeddingImbalance X Y * D) ^ 2 +
          goldenEmbeddingRemainder X Y 1 H D := by
    simpa using unequalEmbedding_square_eq_goldenPhoton_add_remainder
      X Y 1 H D a b hsum ha hb hab
  rw [← hgold]
  field_simp [hsum]

/-- Positive path weights make the complete two-path Born block
nonnegative. -/
theorem twoPathSquares_nonneg {X Y H D : ℝ}
    (hX : 0 ≤ X) (hY : 0 ≤ Y) :
    0 ≤ (X * (H + D) ^ 2 + Y * (H - D) ^ 2) / 4 := by
  positivity

/-- Exchanging the two intermediate vertices swaps the two embedding weights
and reverses the edge imbalance, leaving the complete path Born square fixed. -/
theorem twoPathSquares_swap_invariant (X Y H D : ℝ) :
    (X * (H + D) ^ 2 + Y * (H - D) ^ 2) / 4 =
      (Y * (H + (-D)) ^ 2 + X * (H - (-D)) ^ 2) / 4 := by
  ring

/-! ## The complete divergence square already contains the path payment -/

/-- A two-edge weighted divergence is exactly its geometric-mean path bend
plus one explicit conductance-transport residual. -/
theorem weightedDivergence_eq_pathBend_add_transport
    (u v left right : ℝ) :
    (u * left - v * right) ^ 2 =
      u * v * (left - right) ^ 2 +
        (u - v) * (u * left ^ 2 - v * right ^ 2) := by
  ring

/-- The same identity after weighting by the inverse vertex measure. -/
theorem weightedDivergence_div_measure_eq_pathBend_add_transport
    (u v left right measure : ℝ) :
    (u * left - v * right) ^ 2 / measure =
      u * v / measure * (left - right) ^ 2 +
        (u - v) / measure * (u * left ^ 2 - v * right ^ 2) := by
  ring

/-- The divergence squares at the two intermediate vertices of a plaquette
contain both path bends `H + (A-B)` and `H - (A-B)` exactly.  What remains is
the displayed pair of conductance-transport terms; no payment has been added
by hand. -/
theorem twoIntermediateDivergences_decomposition
    (edgeBaseS edgeTopS edgeBaseT edgeRightT measureS measureT A B H : ℝ) :
    (edgeBaseT * B - edgeTopS * (A + H)) ^ 2 / measureT +
        (edgeBaseS * A - edgeRightT * (B + H)) ^ 2 / measureS =
      edgeBaseT * edgeTopS / measureT * (H + (A - B)) ^ 2 +
        edgeBaseS * edgeRightT / measureS * (H - (A - B)) ^ 2 +
        (edgeBaseT - edgeTopS) / measureT *
          (edgeBaseT * B ^ 2 - edgeTopS * (A + H) ^ 2) +
        (edgeBaseS - edgeRightT) / measureS *
          (edgeBaseS * A ^ 2 - edgeRightT * (B + H) ^ 2) := by
  ring

/-- The two conductance-transport terms left after extracting both path
bends. -/
def twoPathTransportResidual
    (edgeBaseS edgeTopS edgeBaseT edgeRightT measureS measureT A B H : ℝ) : ℝ :=
  (edgeBaseT - edgeTopS) / measureT *
      (edgeBaseT * B ^ 2 - edgeTopS * (A + H) ^ 2) +
    (edgeBaseS - edgeRightT) / measureS *
      (edgeBaseS * A ^ 2 - edgeRightT * (B + H) ^ 2)

/-- Reversing the plaquette exchanges its two intermediate vertices but
leaves the transport residual fixed.  Endpoint reflection therefore does not
cancel this term by itself. -/
theorem twoPathTransportResidual_endpointReversal
    (edgeBaseS edgeTopS edgeBaseT edgeRightT measureS measureT A B H : ℝ) :
    twoPathTransportResidual edgeBaseS edgeTopS edgeBaseT edgeRightT
        measureS measureT A B H =
      twoPathTransportResidual edgeTopS edgeBaseS edgeRightT edgeBaseT
        measureT measureS (-(A + H)) (-(B + H)) H := by
  unfold twoPathTransportResidual
  ring

/-- The full four-vertex divergence norm for one weighted plaquette. -/
def fourVertexDivergenceSquare
    (edgeBaseS edgeTopS edgeBaseT edgeRightT
      measureBase measureS measureT measureTop A B H : ℝ) : ℝ :=
  (edgeBaseS * A + edgeBaseT * B) ^ 2 / measureBase +
    (edgeBaseS * A - edgeRightT * (B + H)) ^ 2 / measureS +
    (edgeBaseT * B - edgeTopS * (A + H)) ^ 2 / measureT +
    (edgeTopS * (A + H) + edgeRightT * (B + H)) ^ 2 / measureTop

/-- The geometric-mean norm of the two bends through the intermediate
vertices. -/
def twoPathBendSquare
    (edgeBaseS edgeTopS edgeBaseT edgeRightT measureS measureT A B H : ℝ) : ℝ :=
  edgeBaseT * edgeTopS / measureT * (H + (A - B)) ^ 2 +
    edgeBaseS * edgeRightT / measureS * (H - (A - B)) ^ 2

/-- Positive conductances and measures do not make the full four-vertex
divergence square dominate the extracted path norm universally.  This exact
example has divergence norm `26` and path norm `27`. -/
theorem fourVertex_pathDominance_counterexample :
    fourVertexDivergenceSquare 1 1 1 2 1 1 1 1 2 (-1) 0 -
        twoPathBendSquare 1 1 1 2 1 1 2 (-1) 0 = (-1 : ℝ) := by
  norm_num [fourVertexDivergenceSquare, twoPathBendSquare]

#print axioms mixedGamma2Pair_expansion
#print axioms mixedGamma2Pair_constantRates
#print axioms mixedGamma2Pair_constantRates_nonneg
#print axioms groundStateRate_transportImbalance
#print axioms transportImbalance_paidSquare
#print axioms transportImbalance_paidSquare_nonneg
#print axioms transportImbalance_paidBlock_eq_twoPathSquares
#print axioms mixed_add_edgeImbalance_eq_pathBendT
#print axioms mixed_sub_edgeImbalance_eq_pathBendS
#print axioms integrated_groundState_pathWeights
#print axioms twoPathSquares_eq_goldenPhoton_add_remainder
#print axioms twoPathSquares_nonneg
#print axioms twoPathSquares_swap_invariant
#print axioms weightedDivergence_eq_pathBend_add_transport
#print axioms weightedDivergence_div_measure_eq_pathBend_add_transport
#print axioms twoIntermediateDivergences_decomposition
#print axioms twoPathTransportResidual_endpointReversal
#print axioms fourVertex_pathDominance_counterexample

end

end RHClose.GoldenGamma2Parallelogram
