import RHClose.InvolutedBornWave

/-!
# GoldenGamma2LocalObstruction -- why the involution must close translations

A generator square at one basepoint is the square of a weighted divergence.
With two positive outgoing conductances, a nonzero edge vector can lie in the
kernel of that divergence.  Consequently no pointwise one-star factorization
can dominate a positive multiple of the edge energy, in particular the golden
`1/8`.  Any successful complete-square argument must include the translated
basepoints and mixed second differences of the full involution orbit.
-/

namespace RHClose.GoldenGamma2LocalObstruction

/-- The canonical divergence-cancelling edge vector for two conductances. -/
theorem twoEdge_cancelled_divergence (p q : ℝ) :
    p * q + q * (-p) = 0 := by
  ring

/-- On the same vector, `divergence^2 - c * edgeEnergy` is an explicitly
negative product. -/
theorem twoEdge_localGap_exact (p q c : ℝ) :
    (p * q + q * (-p)) ^ 2 - c * (p * q ^ 2 + q * (-p) ^ 2) =
      -c * p * q * (p + q) := by
  ring

/-- Therefore no positive pointwise gap, including `c = 1/8`, can be obtained
from a two-edge star before closing the translated parallelogram. -/
theorem twoEdge_localGap_obstruction {p q c : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hc : 0 < c) :
    (p * q + q * (-p)) ^ 2 - c * (p * q ^ 2 + q * (-p) ^ 2) < 0 := by
  rw [twoEdge_localGap_exact]
  have hprod : 0 < c * p * q * (p + q) := by positivity
  nlinarith

/-- The golden specialization is immediate and still strictly negative. -/
theorem twoEdge_goldenEighth_local_obstruction {p q : ℝ}
    (hp : 0 < p) (hq : 0 < q) :
    (p * q + q * (-p)) ^ 2 - (1 / 8 : ℝ) *
        (p * q ^ 2 + q * (-p) ^ 2) < 0 := by
  exact twoEdge_localGap_obstruction hp hq (by norm_num)

#print axioms twoEdge_cancelled_divergence
#print axioms twoEdge_localGap_exact
#print axioms twoEdge_localGap_obstruction
#print axioms twoEdge_goldenEighth_local_obstruction

end RHClose.GoldenGamma2LocalObstruction
