import RHClose.OctantUniformQuotient

/-!
# OctantMatchingEnergy -- the golden jitterbug matching pays the A2 quotient

The twelve cuboctahedral vertices are the edges of the cube whose eight
vertices label the spherical octants.  At the golden icosahedral endpoint the
jitterbug adjacency adds a six-edge perfect matching.  This module writes the
unsigned cube-incidence lift explicitly and proves that the matching
Dirichlet energy of the selected face wave

`c + a (x-y) + b (y-z)`

is exactly `32` times its transverse `A2` norm.  The photon coordinate cancels.

The geometric adjacency identity producing this matching is certified in
Sage receipt `348_jitterbug_matching_operator.sage`.  The theorem below is the
exact finite algebraic consumer.  It does not select this quotient from Kerr
dynamics or identify the finite energy with the continuum Polya form.
-/

namespace RHClose.OctantMatchingEnergy

open RHClose.OctantUniformQuotient

noncomputable section

/-- The octant incident to a cube edge.  `k` is the zero/varying coordinate;
`a,b` are the two fixed signs and `missing` chooses an endpoint.  The cyclic
ordering matches the labelled Fuller-jitterbug vertices used by receipt 348. -/
def incidentOctant (k : Fin 3) (a b missing : Bool) : Octant :=
  match k.val with
  | 0 => ![missing, a, b]
  | 1 => ![b, missing, a]
  | _ => ![a, b, missing]

/-- Unsigned cube vertex-edge incidence: sum the wave at the two octants
incident to one cuboctahedral vertex/cube edge. -/
def cubeEdgeLift (q : PhotonGoldenCoords) (k : Fin 3) (a b : Bool) : ℝ :=
  selectedFaceWave q (incidentOctant k a b false) +
    selectedFaceWave q (incidentOctant k a b true)

/-- The perfect matching added by the golden jitterbug endpoint flips the
first fixed sign on every cube-edge family.  The factor `1/2` removes the
double count of its six unoriented matching edges. -/
def goldenMatchingEnergy (q : PhotonGoldenCoords) : ℝ :=
  (1 / 2 : ℝ) * ∑ k : Fin 3, ∑ a : Bool, ∑ b : Bool,
    (cubeEdgeLift q k a b - cubeEdgeLift q k (!a) b) ^ 2

/-- The transverse norm in the `A2` Gram matrix already induced by uniform
spherical-octant measure. -/
def transverseA2Norm (q : PhotonGoldenCoords) : ℝ :=
  2 * q.goldenXY ^ 2 - 2 * q.goldenXY * q.goldenYZ +
    2 * q.goldenYZ ^ 2

/-- **Matching/A2 identity.**  The pulled-back golden matching energy is
exactly `32` times the selected transverse `A2` norm; it is independent of the
photon coordinate. -/
theorem goldenMatchingEnergy_eq_thirtyTwo_A2 (q : PhotonGoldenCoords) :
    goldenMatchingEnergy q = 32 * transverseA2Norm q := by
  simp [goldenMatchingEnergy, cubeEdgeLift, incidentOctant,
    selectedFaceWave, faceSign, transverseA2Norm, Fin.sum_univ_succ]
  ring

/-- After its exact combinatorial normalization, the matching energy is the
same `A2` norm transported isometrically to the golden Brandt sector by the
finite metric adapter. -/
theorem normalized_goldenMatchingEnergy_eq_A2 (q : PhotonGoldenCoords) :
    (1 / 32 : ℝ) * goldenMatchingEnergy q = transverseA2Norm q := by
  rw [goldenMatchingEnergy_eq_thirtyTwo_A2]
  ring

/-- The matching correction satisfies the Ward requirement: a pure photon
wave has exactly zero energy. -/
theorem goldenMatchingEnergy_purePhoton (c : ℝ) :
    goldenMatchingEnergy ⟨c, 0, 0⟩ = 0 := by
  rw [goldenMatchingEnergy_eq_thirtyTwo_A2]
  norm_num [transverseA2Norm]

/-- The matching correction is manifestly nonnegative on the selected
quotient. -/
theorem goldenMatchingEnergy_nonneg (q : PhotonGoldenCoords) :
    0 ≤ goldenMatchingEnergy q := by
  rw [goldenMatchingEnergy_eq_thirtyTwo_A2]
  unfold transverseA2Norm
  nlinarith [sq_nonneg q.goldenXY, sq_nonneg q.goldenYZ,
    sq_nonneg (q.goldenXY - q.goldenYZ)]

#print axioms goldenMatchingEnergy_eq_thirtyTwo_A2
#print axioms normalized_goldenMatchingEnergy_eq_A2
#print axioms goldenMatchingEnergy_purePhoton
#print axioms goldenMatchingEnergy_nonneg

end

end RHClose.OctantMatchingEnergy
