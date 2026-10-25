import RHClose.GoldenEighth

/-!
# OctantUniformQuotient -- the uniform face measure on photon plus golden modes

Chapter 4 receipts 187, 188, and 198 select, from the eight face labels
`{+1,-1}^3`, the constant photon and the two transverse odd functions
`x-y` and `y-z`.  This file computes the metric induced on those three
coordinates by the uniform probability measure on the eight spherical
octants.

The answer is the orthogonal sum of the photon line and the `A2` Gram form:

`< (c,a,b), (d,r,s) > = c*d + 2*a*r - a*s - b*r + 2*b*s`.

Thus the geometric quotient is not merely dimensionally `1+2`: it has a
canonical positive metric.  To carry it into Brandt space, the receipt-188
intertwiner must preserve this form in the reciprocal Eichler metric.  The
finite receipts prove equivariance and rank, but do not yet prove that metric
compatibility.  Nothing in this module supplies the analytic comparison with
the Pólya energy or proves RH.
-/

namespace RHClose.OctantUniformQuotient

noncomputable section

/-- The eight face labels of three independent coordinate signs. -/
abbrev Octant := Fin 3 → Bool

/-- The coordinate sign of an octant, encoded as `+1` or `-1`. -/
def faceSign (omega : Octant) (i : Fin 3) : ℝ :=
  if omega i then 1 else -1

/-- Antipodal reversal of all three face signs. -/
def faceAntipode (omega : Octant) : Octant :=
  fun i => !(omega i)

/-- Antipodal reversal negates every coordinate sign. -/
theorem faceSign_antipode (omega : Octant) (i : Fin 3) :
    faceSign (faceAntipode omega) i = -faceSign omega i := by
  cases h : omega i <;> simp [faceAntipode, faceSign, h]

/-- The normalized counting pairing on the eight congruent spherical
octants.  `spherical_octant_fraction_eq_eighth` proves independently that
this counting weight is their Gauss--Bonnet area fraction. -/
def octantPairing (f g : Octant → ℝ) : ℝ :=
  (1 / 8 : ℝ) * ∑ omega, f omega * g omega

/-- Uniform averaging over one binary color/sign coordinate. -/
def halfAverageBool (f : Bool → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ b, f b

/-- Coordinates on the selected quotient: one photon coordinate and two
transverse golden coordinates. -/
structure PhotonGoldenCoords where
  photon : ℝ
  goldenXY : ℝ
  goldenYZ : ℝ

/-- The receipt-188 selected face wave
`c + a(x-y) + b(y-z)`. -/
def selectedFaceWave (q : PhotonGoldenCoords) (omega : Octant) : ℝ :=
  q.photon + q.goldenXY * (faceSign omega 0 - faceSign omega 1) +
    q.goldenYZ * (faceSign omega 1 - faceSign omega 2)

/-- The quotient splits exactly by antipodal parity: the photon coordinate is
fixed and both transverse golden coordinates reverse. -/
theorem selectedFaceWave_antipode (q : PhotonGoldenCoords) (omega : Octant) :
    selectedFaceWave q (faceAntipode omega) =
      2 * q.photon - selectedFaceWave q omega := by
  simp only [selectedFaceWave, faceSign_antipode]
  ring

/-- The photon line orthogonally summed with the `A2` Gram matrix
`[[2,-1],[-1,2]]`. -/
def photonGoldenGram (q r : PhotonGoldenCoords) : ℝ :=
  q.photon * r.photon +
    2 * q.goldenXY * r.goldenXY - q.goldenXY * r.goldenYZ -
    q.goldenYZ * r.goldenXY + 2 * q.goldenYZ * r.goldenYZ

/-- Evaluation on the three coordinates identifies an octant with a Boolean
triple.  This lets the uniform sum be evaluated without an assumed geometric
enumeration. -/
def octantEquivBoolTriple : Octant ≃ Bool × Bool × Bool where
  toFun omega := (omega 0, omega 1, omega 2)
  invFun p := ![p.1, p.2.1, p.2.2]
  left_inv omega := by
    funext i
    fin_cases i <;> rfl
  right_inv p := by
    rcases p with ⟨a, b, c⟩
    rfl

/-- Expand a sum over the eight face labels into its three independent signs. -/
theorem sum_octant_eq_sum_bool_triple (f : Octant → ℝ) :
    (∑ omega, f omega) =
      ∑ a : Bool, ∑ b : Bool, ∑ c : Bool, f ![a, b, c] := by
  calc
    (∑ omega, f omega) =
        ∑ p : Bool × Bool × Bool, f (octantEquivBoolTriple.symm p) :=
      Fintype.sum_equiv octantEquivBoolTriple _ _ (fun omega =>
        congrArg f (octantEquivBoolTriple.symm_apply_apply omega).symm)
    _ = ∑ a : Bool, ∑ b : Bool, ∑ c : Bool, f ![a, b, c] := by
      simp only [Fintype.sum_prod_type]
      rfl

/-- **Three-color factorization of octant measure.**  The uniform pairing on
the eight sign chambers is literally three successive binary half-averages,
one for each color/sign coordinate.  Thus its `1/8` is `(1/2)^3`, with no
spectral or limiting assumption. -/
theorem octantPairing_eq_three_halfAverages (f g : Octant → ℝ) :
    octantPairing f g =
      halfAverageBool (fun a ↦
        halfAverageBool (fun b ↦
          halfAverageBool (fun c ↦ f ![a, b, c] * g ![a, b, c]))) := by
  unfold octantPairing halfAverageBool
  rw [sum_octant_eq_sum_bool_triple]
  simp_rw [Finset.mul_sum]
  ring_nf

/-- **Uniform octant transport theorem.**  The normalized area/counting
pairing induced on the selected photon-plus-golden quotient is exactly the
photon line orthogonally summed with the `A2` metric. -/
theorem octantPairing_selectedFaceWave (q r : PhotonGoldenCoords) :
    octantPairing (selectedFaceWave q) (selectedFaceWave r) =
      photonGoldenGram q r := by
  unfold octantPairing
  rw [sum_octant_eq_sum_bool_triple]
  simp [selectedFaceWave, faceSign, photonGoldenGram]
  ring

/-- The corresponding norm square is manifestly the photon square plus the
positive transverse `A2` square. -/
theorem octantNorm_selectedFaceWave (q : PhotonGoldenCoords) :
    octantPairing (selectedFaceWave q) (selectedFaceWave q) =
      q.photon ^ 2 + q.goldenXY ^ 2 + q.goldenYZ ^ 2 +
        (q.goldenXY - q.goldenYZ) ^ 2 := by
  rw [octantPairing_selectedFaceWave]
  unfold photonGoldenGram
  ring

/-- Positivity of the induced photon-plus-golden metric is a sum-of-squares
consequence, not an additional assumption. -/
theorem octantNorm_selectedFaceWave_nonneg (q : PhotonGoldenCoords) :
    0 ≤ octantPairing (selectedFaceWave q) (selectedFaceWave q) := by
  rw [octantNorm_selectedFaceWave]
  positivity

#print axioms sum_octant_eq_sum_bool_triple
#print axioms octantPairing_eq_three_halfAverages
#print axioms faceSign_antipode
#print axioms selectedFaceWave_antipode
#print axioms octantPairing_selectedFaceWave
#print axioms octantNorm_selectedFaceWave
#print axioms octantNorm_selectedFaceWave_nonneg

end


end RHClose.OctantUniformQuotient
