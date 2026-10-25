import OAI.Bridge.JoinUp

/-!
# Photon half vs principal row: the split does not match term by term (2026-10-20)

`JoinUp.probe_joined`: the low integral of (photon pairing + cusp pairing) equals principal row + free rows.
Question: is there a natural orthonormal photon family `u σ` in `ℓ²(R)` with, separately,
(A) photon half = principal row and (B) cusp half = free rows `u ≠ 1`?

**Answer: no family fixed before the window `W₀`.**

* `photonLow_eq_rows`, `cuspLow_eq_rows` (**proved**): on any support set `R`, the photon half is OpenAI's
  physical row sum `Σ_r w_r · (P B)_r` with the projected rows, and the cusp half is `Σ_r w_r · (B − P B)_r`.
  The Mellin integral disappears.
* `joined_eq_photon_add_cusp`, `photon_add_cusp_eq_split` (**proved**): `probe_joined` for every support set,
  with the halves named.
* `photon_defect`, `photon_principal_iff_cusp_free` (**proved**): (A) ⟺ (B), and the defect is
  `photonLow − principal = (free rows) − cuspLow`.
* `photonLow_sample_local` (**proved**): for any family `u` not depending on `W₀`, the photon half sees `W₀`
  only at the finitely many sample points `N m / (N g · q_s · X)`. The weight `w_r` is the only place `W₀`
  enters.
* `aliasing_identity` (**proved**): the whole split is sample-local, so for sample-equivalent windows
  `principal(W₀) − principal(W₀') = −(free(W₀) − free(W₀'))`.
* `principal_sample_local_of_windowFree` (**proved**): if one `W₀`-free family gave (A) for every window in
  `[a₀, b₀]`, the principal row would be sample-local.
* Targets `PrincipalRowGapSensitive` ⟹ `PrincipalRowSampleSensitive` (**proved implication**,
  `sampleSensitive_of_gapSensitive`). Under either, `no_windowFree_photon` and `no_windowFree_cusp`
  (**proved**) say that no `W₀`-free family gives (A) or (B).

Why the targets hold (paper level, not formalized): OpenAI's Poisson step (`physical_row_poisson`) writes
`Σ_{m∈𝒪} ψ(m)(m/n)₆ g_s(−m) W₀(N m/K) = (K/N(gn)) Σ_H c_{n,s}(H) Ŵ₀(K·N H/N(gns))`. The coefficient
`c_{n,s}(H)` is a complete sum and depends only on `H mod gns`. The row `u = 1` is `H = a⁶`, a condition on
`H` itself: lattice samples of `W₀` alias every frequency mod `gns`, so they only see `H mod gns`. The
principal row reads `W₀` through `mellin (paperRadialFourier W₀)` on `Re z = 2`, times `L(η₀, 6z)`. That
amounts to `Ŵ₀` evaluated at sixth-power norms, an absolutely continuous functional of `W₀` that finitely
many point samples cannot carry. Tom's convolution subtlety does not rescue this: both periodic factors
are pure *multiplicative* characters (`ψ·χ̄_s` and `χ_n`), and those are maximally spread in additive
frequency.
-/

/-!
## Part II: the photon as the aliasing class, per Poisson block

OpenAI's Poisson step works per block: an amplitude ideal `s` and a row column `A = n` (`physical_row_poisson`),
with modulus `c = (g·A)·s`. The dual coefficient `c_{A,s}(H)` is a complete sum and depends only on
`H mod c`.

* `dualCoeff_filtered`, `filtered_one`, `filtered_add_compl` (**proved**, finite Fourier on any finite ring
  with a primitive additive character): filtering the dual frequencies by any weight `φ` is a periodic
  function `P_φ`, and `P_φ + P_{1−φ} = P`.
* `block_poisson_filtered` (**proved**): **Poisson in reverse.** For every residue filter `φ`,
  `Σ_{m∈𝒪} P_φ(m) W(N m/K) = (K/N(gA)) Σ_H φ(H mod c) c_{A,s}(H) Ŵ(K·N H/N c)`. With `φ = 1` this is
  OpenAI's identity. A residue class of dual frequencies is a lattice sample sum.
* `photonResidues c` (unit sixth powers mod `c`) and `blockPhotonClass c` (free rows `u` that are unit sixth
  powers mod `c`). `sixthFrequency_mem_photonResidues_iff` (**proved**): `H = u·gen(L)⁶` is a photon residue
  iff `u ∈ blockPhotonClass c` and `gen L` is prime to `c`.
* `physicalQuotient_sixth`, `actualCongruenceCoefficient_photon` (**proved**): OpenAI's block function is
  invariant under unit sixth powers, so `c_{A,s}(H) = c_{A,s}(1)` on every photon residue. The photon class
  is the aliasing class of `1`.
* `block_photon_eq_class`, `block_photon_eq_class_one`, `block_cusp_eq_compl`, `block_photon_add_cusp`
  (**proved**): (A′) and (B′) per block.
  The photon half is `(K/N(gA))·c_{A,s}(1)·Σ_{u ∈ class(c), (gen L, c) = 1} Ŵ`, and the cusp half is the
  complementary dual terms; their sum is OpenAI's block.
* `blockPhotonClass_anti`, `blockPhotonClass_mul` (**proved**): the class is local and shrinks with the
  modulus: `class(c₁c₂) = class(c₁) ∩ class(c₂)` for coprime moduli. So it depends on the block through
  `s` (the amplitude) and `A` (the row column), and no single class of free rows serves the summed probe.
-/

namespace OAI

noncomputable section
open scoped InnerProductSpace ComplexConjugate Classical ContDiff
open MeasureTheory CompletedGauss

namespace Bridge.PhotonPrincipalSplit
open SevenEighths SevenEighths.ProbePhysical Bridge.GramPhotonSplit Bridge.LowPhotonCauchy
open Bridge.ProbeBraid
open RayFourExpansion CanonicalQuadraticSieve ProbeCompleted ProbeMellinBoundary
open HeckeInverseAmplification
local notation "O" => ActualEisensteinCubic.O
local notation "Id" => Ideal O

/-! ## Finite support sets and projected rows -/

/-- `R` carries the low numerator weight: it vanishes off `R` for every height `v`. -/
def LowSupport (C : CalibrationData) (Ω : ℝ → ℂ) (X Y : ℝ) (R : Finset O) : Prop :=
  ∀ m ∉ R, ∀ v : ℝ, lowNumeratorWeight C Ω X Y m v = 0

theorem lowSupport_exists (C : CalibrationData) (Ω : ℝ → ℂ) (hΩc : HasCompactSupport Ω)
    (X Y : ℝ) (hX : 0 < X) (hY : 0 < Y) : ∃ R, LowSupport C Ω X Y R :=
  lowNumeratorWeight_common_support C Ω hΩc X Y hX hY

/-- The photon-projected rows: on `R`, `P_σ B_σ`; off `R`, zero. -/
def projRows (R : Finset O) {ι : Type*} [Fintype ι] (u : RayRing → ι → EuclideanSpace ℂ R)
    (B : RayRing → O → ℂ) : RayRing → O → ℂ :=
  fun σ m => if h : m ∈ R then photon (u σ) (rowVec R B σ) ⟨m, h⟩ else 0

theorem rowVec_projRows (R : Finset O) {ι : Type*} [Fintype ι]
    (u : RayRing → ι → EuclideanSpace ℂ R) (B : RayRing → O → ℂ) (σ : RayRing) :
    rowVec R (projRows R u B) σ = photon (u σ) (rowVec R B σ) := by
  apply PiLp.ext
  intro i
  simp [rowVec, projRows]

theorem rowVec_sub_projRows (R : Finset O) {ι : Type*} [Fintype ι]
    (u : RayRing → ι → EuclideanSpace ℂ R) (B : RayRing → O → ℂ) (σ : RayRing) :
    rowVec R (fun σ m => B σ m - projRows R u B σ m) σ =
      rowVec R B σ - photon (u σ) (rowVec R B σ) := by
  apply PiLp.ext
  intro i
  simp [rowVec, projRows]

/-- `lowSeparatedIntegrand_eq_inner` for any support set `R`. -/
theorem lowSeparatedIntegrand_eq_inner_of (C : CalibrationData) (Ω : ℝ → ℂ) (X Y : ℝ)
    (R : Finset O) (hR : LowSupport C Ω X Y R) (W0 W1 : ℝ → ℂ) (B : RayRing → O → ℂ) (v : ℝ) :
    lowSeparatedIntegrand C W0 W1 Ω X Y B v =
      mellin W0 ((v : ℂ) * Complex.I) *
        ∑ σ : RayRing, ⟪ampVec C Ω W1 X Y R σ v, rowVec R B σ⟫_ℂ := by
  simp_rw [inner_ampVec_rowVec]
  unfold lowSeparatedIntegrand
  change mellin W0 ((v : ℂ) * Complex.I) *
    (∑' m : O, lowNumeratorWeight C Ω X Y m v * ∑ σ : RayRing, lowRayAmplitude C W1 Y σ m v * B σ m) = _
  rw [tsum_eq_sum (s := R) (fun m hm => by rw [hR m hm v, zero_mul])]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [mul_assoc]

/-! ## The two halves of the low integral -/

/-- The photon half of the low integral in `probe_joined`. -/
def photonLow (C : CalibrationData) (Ω W0 W1 : ℝ → ℂ) (X Y : ℝ) (R : Finset O)
    {ι : Type*} [Fintype ι] (u : RayRing → ι → EuclideanSpace ℂ R) (B : RayRing → O → ℂ) : ℂ :=
  (Real.sqrt (lowPhysicalScale C X Y) : ℂ)⁻¹ * (1 / (2 * Real.pi) : ℂ) *
    ∫ v : ℝ, mellin W0 ((v : ℂ) * Complex.I) *
      ∑ σ : RayRing, ∑ c, ⟪ampVec C Ω W1 X Y R σ v, u σ c⟫_ℂ * ⟪u σ c, rowVec R B σ⟫_ℂ

/-- The cusp half of the low integral in `probe_joined`. -/
def cuspLow (C : CalibrationData) (Ω W0 W1 : ℝ → ℂ) (X Y : ℝ) (R : Finset O)
    {ι : Type*} [Fintype ι] (u : RayRing → ι → EuclideanSpace ℂ R) (B : RayRing → O → ℂ) : ℂ :=
  (Real.sqrt (lowPhysicalScale C X Y) : ℂ)⁻¹ * (1 / (2 * Real.pi) : ℂ) *
    ∫ v : ℝ, mellin W0 ((v : ℂ) * Complex.I) *
      ∑ σ : RayRing, ⟪ampVec C Ω W1 X Y R σ v - photon (u σ) (ampVec C Ω W1 X Y R σ v),
        rowVec R B σ - photon (u σ) (rowVec R B σ)⟫_ℂ

/-- The cusp pairing loses its left projection: `⟪A − PA, B − PB⟫ = ⟪A, B − PB⟫`. -/
theorem inner_cusp_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {ι : Type*} [Fintype ι] {v : ι → E} (hv : Orthonormal ℂ v) (A B : E) :
    ⟪A - photon v A, B - photon v B⟫_ℂ = ⟪A, B - photon v B⟫_ℂ := by
  rw [inner_sub_left, inner_sub_right (photon v A), inner_photon_left, inner_photon_photon hv]
  ring

/-- **The photon half is OpenAI's probe with projected rows.** No Mellin integral, no Poisson: the photon
half of the low integral is `Σ_r w_r · (P B)_r`, OpenAI's physical row weights against the projected rows. -/
theorem photonLow_eq_rows (C : CalibrationData) (W0 W1 : ℝ → ℂ) (a0 b0 a1 b1 : ℝ)
    (ha0 : 0 < a0) (ha1 : 0 < a1)
    (hW0 : Function.support W0 ⊆ Set.Icc a0 b0) (hW1 : Function.support W1 ⊆ Set.Icc a1 b1)
    (hWs : ContDiff ℝ ∞ W0) (X Y : ℝ) (hX : 0 < X) (hY : 0 < Y) (R : Finset O)
    (hR : LowSupport C (lowOuterCutoff (a0 * a1) (max 1 (b0 * b1))) X Y R)
    {ι : Type*} [Fintype ι] (u : RayRing → ι → EuclideanSpace ℂ R) (B : RayRing → O → ℂ) :
    photonLow C (lowOuterCutoff (a0 * a1) (max 1 (b0 * b1))) W0 W1 X Y R u B =
      ∑' r : PhysicalRowIndex, physicalRowWeight C W0 W1 X Y r *
        projRows R u B (physicalIdealRay r.1) r.2 := by
  rw [physicalRowWeight_low_separated C W0 W1 a0 b0 a1 b1 ha0 ha1 hW0 hW1 hWs X Y hX hY
    (projRows R u B)]
  unfold photonLow
  congr 1
  congr 1
  funext v
  rw [lowSeparatedIntegrand_eq_inner_of C _ X Y R hR]
  congr 1
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [rowVec_projRows, inner_photon_right]

/-- **The cusp half is OpenAI's probe with the complementary rows** `B − P B`. -/
theorem cuspLow_eq_rows (C : CalibrationData) (W0 W1 : ℝ → ℂ) (a0 b0 a1 b1 : ℝ)
    (ha0 : 0 < a0) (ha1 : 0 < a1)
    (hW0 : Function.support W0 ⊆ Set.Icc a0 b0) (hW1 : Function.support W1 ⊆ Set.Icc a1 b1)
    (hWs : ContDiff ℝ ∞ W0) (X Y : ℝ) (hX : 0 < X) (hY : 0 < Y) (R : Finset O)
    (hR : LowSupport C (lowOuterCutoff (a0 * a1) (max 1 (b0 * b1))) X Y R)
    {ι : Type*} [Fintype ι] (u : RayRing → ι → EuclideanSpace ℂ R) (hu : ∀ σ, Orthonormal ℂ (u σ))
    (B : RayRing → O → ℂ) :
    cuspLow C (lowOuterCutoff (a0 * a1) (max 1 (b0 * b1))) W0 W1 X Y R u B =
      ∑' r : PhysicalRowIndex, physicalRowWeight C W0 W1 X Y r *
        (B (physicalIdealRay r.1) r.2 - projRows R u B (physicalIdealRay r.1) r.2) := by
  rw [physicalRowWeight_low_separated C W0 W1 a0 b0 a1 b1 ha0 ha1 hW0 hW1 hWs X Y hX hY
    (fun σ m => B σ m - projRows R u B σ m)]
  unfold cuspLow
  congr 1
  congr 1
  funext v
  rw [lowSeparatedIntegrand_eq_inner_of C _ X Y R hR]
  congr 1
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [rowVec_sub_projRows, inner_cusp_eq (hu σ)]

/-- **`probe_joined`'s low side is exactly the two halves.** On any support set, the joined integral splits
as `photonLow + cuspLow` (each half is integrable: it is OpenAI's separated integrand with projected rows). -/
theorem joined_eq_photon_add_cusp (C : CalibrationData) (W0 W1 : ℝ → ℂ) (a0 b0 a1 b1 : ℝ)
    (ha0 : 0 < a0) (ha1 : 0 < a1)
    (hW0 : Function.support W0 ⊆ Set.Icc a0 b0) (hW1 : Function.support W1 ⊆ Set.Icc a1 b1)
    (hWs : ContDiff ℝ ∞ W0) (X Y : ℝ) (hX : 0 < X) (hY : 0 < Y) (R : Finset O)
    (hR : LowSupport C (lowOuterCutoff (a0 * a1) (max 1 (b0 * b1))) X Y R)
    {ι : Type*} [Fintype ι] (u : RayRing → ι → EuclideanSpace ℂ R) (hu : ∀ σ, Orthonormal ℂ (u σ))
    (B : RayRing → O → ℂ) :
    (Real.sqrt (lowPhysicalScale C X Y) : ℂ)⁻¹ * (1 / (2 * Real.pi) : ℂ) *
        ∫ v : ℝ, mellin W0 ((v : ℂ) * Complex.I) *
          ∑ σ : RayRing,
            ((∑ c, ⟪ampVec C (lowOuterCutoff (a0 * a1) (max 1 (b0 * b1))) W1 X Y R σ v, u σ c⟫_ℂ *
                  ⟪u σ c, rowVec R B σ⟫_ℂ) +
              ⟪ampVec C (lowOuterCutoff (a0 * a1) (max 1 (b0 * b1))) W1 X Y R σ v -
                  photon (u σ) (ampVec C (lowOuterCutoff (a0 * a1) (max 1 (b0 * b1))) W1 X Y R σ v),
                rowVec R B σ - photon (u σ) (rowVec R B σ)⟫_ℂ) =
      photonLow C (lowOuterCutoff (a0 * a1) (max 1 (b0 * b1))) W0 W1 X Y R u B +
        cuspLow C (lowOuterCutoff (a0 * a1) (max 1 (b0 * b1))) W0 W1 X Y R u B := by
  set Ω := lowOuterCutoff (a0 * a1) (max 1 (b0 * b1))
  have hW1c : HasCompactSupport W1 := HasCompactSupport.of_support_subset_isCompact isCompact_Icc hW1
  have hΩc : HasCompactSupport Ω :=
    lowOuterCutoff_compact _ _ (mul_pos ha0 ha1) (lt_of_lt_of_le (by norm_num) (le_max_left _ _))
  have hΩ0 : Ω 0 = 0 := lowOuterCutoff_small _ _ (mul_pos ha0 ha1) 0 (by positivity)
  have hP : (fun v : ℝ => mellin W0 ((v : ℂ) * Complex.I) *
      ∑ σ : RayRing, ∑ c, ⟪ampVec C Ω W1 X Y R σ v, u σ c⟫_ℂ * ⟪u σ c, rowVec R B σ⟫_ℂ) =
      lowSeparatedIntegrand C W0 W1 Ω X Y (projRows R u B) := by
    funext v
    rw [lowSeparatedIntegrand_eq_inner_of C Ω X Y R hR]
    congr 1
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [rowVec_projRows, inner_photon_right]
  have hC : (fun v : ℝ => mellin W0 ((v : ℂ) * Complex.I) *
      ∑ σ : RayRing, ⟪ampVec C Ω W1 X Y R σ v - photon (u σ) (ampVec C Ω W1 X Y R σ v),
        rowVec R B σ - photon (u σ) (rowVec R B σ)⟫_ℂ) =
      lowSeparatedIntegrand C W0 W1 Ω X Y (fun σ m => B σ m - projRows R u B σ m) := by
    funext v
    rw [lowSeparatedIntegrand_eq_inner_of C Ω X Y R hR]
    congr 1
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [rowVec_sub_projRows, inner_cusp_eq (hu σ)]
  have hiP := lowSeparatedIntegrand_integrable C W0 W1 Ω a0 b0 ha0 hW0 hWs hW1c hΩc hΩ0 X Y hX hY
    (projRows R u B)
  have hiC := lowSeparatedIntegrand_integrable C W0 W1 Ω a0 b0 ha0 hW0 hWs hW1c hΩc hΩ0 X Y hX hY
    (fun σ m => B σ m - projRows R u B σ m)
  rw [← hP] at hiP
  rw [← hC] at hiC
  unfold photonLow cuspLow
  rw [← mul_add, ← integral_add hiP hiC]
  congr 2
  funext v
  rw [Finset.sum_add_distrib, mul_add]

/-- The two halves add back to the physical row sum (finite support of the row weights). -/
theorem rows_add_rows (C : CalibrationData) (W0 W1 : ℝ → ℂ) (hW0 : HasCompactSupport W0)
    (hW1 : HasCompactSupport W1) (X Y : ℝ) (hX : 0 < X) (hY : 0 < Y) (F G : PhysicalRowIndex → ℂ) :
    (∑' r, physicalRowWeight C W0 W1 X Y r * F r) +
        (∑' r, physicalRowWeight C W0 W1 X Y r * (G r - F r)) =
      ∑' r, physicalRowWeight C W0 W1 X Y r * G r := by
  have hfin := physicalRowWeight_finite_support C W0 W1 hW0 hW1 X Y hX hY
  have hs : ∀ H : PhysicalRowIndex → ℂ, Summable (fun r => physicalRowWeight C W0 W1 X Y r * H r) :=
    fun H => summable_of_hasFiniteSupport (hfin.subset (Function.support_mul_subset_left _ _))
  rw [← (hs F).tsum_add (hs (fun r => G r - F r))]
  exact tsum_congr fun r => by ring

/-- OpenAI's probe as the physical row sum with the rows `probeRows`, split at the principal row. -/
theorem probeRows_sum_eq_split (η : HeckeFamily.Character) (S : Finset Id) (hS : ∀ P ∈ S, P.IsMaximal)
    (hpS : ∀ P ∈ S, Prime P) (hbad : fixedBadPrimes ⊆ S) (hSne : S.Nonempty)
    (W0 W1 : SchwartzMap ℝ ℂ) (a0 b0 a1 b1 : ℝ) (ha0 : 0 < a0) (ha1 : 0 < a1)
    (hW0 : Function.support W0 ⊆ Set.Icc a0 b0) (hW1 : Function.support W1 ⊆ Set.Icc a1 b1)
    (p : Fin 0 → O) (X Y Z : ℝ) (hX : 0 < X) (hY : 0 < Y) (hZ : 0 < Z) :
    (∑' r : PhysicalRowIndex, physicalRowWeight (calibrationForSet S hS) W0 W1 X Y r *
        probeRows η (calibrationForSet S hS) Z (physicalIdealRay r.1) r.2) =
      principalRowIntegral η S p W0 W1 X Y Z +
        ∑' u : FreeRow, if u = principalFreeRow then 0
          else rowIntegral η S (calibrationForSet S hS) p W0 W1 X Y Z u := by
  set C := calibrationForSet S hS
  rw [physicalRowWeight_low_separated C W0 W1 a0 b0 a1 b1 ha0 ha1 hW0 hW1 (W0.smooth ⊤) X Y hX hY]
  have hlow := markedPhysicalProbe_low_separated η C ⊤ W0 W1 a0 b0 a1 b1 ha0 ha1 hW0 hW1
    (W0.smooth ⊤) X Y Z hX hY hZ
  rw [show (lowSeparatedIntegrand C W0 W1 (lowOuterCutoff (a0 * a1) (max 1 (b0 * b1))) X Y
      (probeRows η C Z)) =
      lowSeparatedIntegrand C W0 W1 (lowOuterCutoff (a0 * a1) (max 1 (b0 * b1))) X Y
        (fun σ m => correctedCompletedT C.excluded ⊤ (physicalRayRowMonoid η C σ m)
          gaussianCompletedProfile Z) from rfl, ← hlow, ← Ideal.one_eq_top]
  change physicalProbe η C W0 W1 X Y Z = _
  rw [← compensatedTuple_zero η C W0 W1 p X Y Z,
    compensatedTuple_eq_row_triple η S hS hpS hbad hSne W0 W1 a0 b0 a1 b1 ha0 ha1 hW0 hW1 p
      (fun i => i.elim0) X Y Z hX hY hZ,
    compensatedRowTripleIntegral_principal_split η S C p (fun i => i.elim0) W0 W1 a0 b0 a1 b1
      ha0 ha1 hW0 hW1 X Y Z hX hY hZ]


/-! ## (A) and (B) on OpenAI's probe -/

section Probe
variable (η : HeckeFamily.Character) (S : Finset Id) (hS : ∀ P ∈ S, P.IsMaximal)
  (hpS : ∀ P ∈ S, Prime P) (hbad : fixedBadPrimes ⊆ S) (hSne : S.Nonempty)
  (W0 W1 : SchwartzMap ℝ ℂ) (a0 b0 a1 b1 : ℝ) (ha0 : 0 < a0) (ha1 : 0 < a1)
  (hW0 : Function.support W0 ⊆ Set.Icc a0 b0) (hW1 : Function.support W1 ⊆ Set.Icc a1 b1)
  (p : Fin 0 → O) (X Y Z : ℝ) (hX : 0 < X) (hY : 0 < Y) (hZ : 0 < Z)
include hpS hbad hSne ha0 ha1 hW0 hW1 hX hY hZ

/-- **`probe_joined` for every support set `R`**, with the two halves named:
`photonLow + cuspLow = principal row + free rows`. -/
theorem photon_add_cusp_eq_split (R : Finset O)
    (hR : LowSupport (calibrationForSet S hS) (lowOuterCutoff (a0 * a1) (max 1 (b0 * b1))) X Y R)
    {ι : Type*} [Fintype ι] (u : RayRing → ι → EuclideanSpace ℂ R) (hu : ∀ σ, Orthonormal ℂ (u σ)) :
    photonLow (calibrationForSet S hS) (lowOuterCutoff (a0 * a1) (max 1 (b0 * b1))) W0 W1 X Y R u
        (probeRows η (calibrationForSet S hS) Z) +
      cuspLow (calibrationForSet S hS) (lowOuterCutoff (a0 * a1) (max 1 (b0 * b1))) W0 W1 X Y R u
        (probeRows η (calibrationForSet S hS) Z) =
      principalRowIntegral η S p W0 W1 X Y Z +
        ∑' u : FreeRow, if u = principalFreeRow then 0
          else rowIntegral η S (calibrationForSet S hS) p W0 W1 X Y Z u := by
  have hW0c : HasCompactSupport (W0 : ℝ → ℂ) :=
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc hW0
  have hW1c : HasCompactSupport (W1 : ℝ → ℂ) :=
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc hW1
  rw [photonLow_eq_rows _ W0 W1 a0 b0 a1 b1 ha0 ha1 hW0 hW1 (W0.smooth ⊤) X Y hX hY R hR u,
    cuspLow_eq_rows _ W0 W1 a0 b0 a1 b1 ha0 ha1 hW0 hW1 (W0.smooth ⊤) X Y hX hY R hR u hu,
    rows_add_rows _ W0 W1 hW0c hW1c X Y hX hY
      (fun r => projRows R u (probeRows η (calibrationForSet S hS) Z) (physicalIdealRay r.1) r.2)
      (fun r => probeRows η (calibrationForSet S hS) Z (physicalIdealRay r.1) r.2),
    probeRows_sum_eq_split η S hS hpS hbad hSne W0 W1 a0 b0 a1 b1 ha0 ha1 hW0 hW1 p X Y Z hX hY hZ]

/-- **The defect identity.** For every orthonormal photon family, the failure of (A) is exactly the failure
of (B), with opposite sign:
`photonLow − principal row = (free rows u ≠ 1) − cuspLow`. -/
theorem photon_defect (R : Finset O)
    (hR : LowSupport (calibrationForSet S hS) (lowOuterCutoff (a0 * a1) (max 1 (b0 * b1))) X Y R)
    {ι : Type*} [Fintype ι] (u : RayRing → ι → EuclideanSpace ℂ R) (hu : ∀ σ, Orthonormal ℂ (u σ)) :
    photonLow (calibrationForSet S hS) (lowOuterCutoff (a0 * a1) (max 1 (b0 * b1))) W0 W1 X Y R u
        (probeRows η (calibrationForSet S hS) Z) - principalRowIntegral η S p W0 W1 X Y Z =
      (∑' u : FreeRow, if u = principalFreeRow then 0
          else rowIntegral η S (calibrationForSet S hS) p W0 W1 X Y Z u) -
        cuspLow (calibrationForSet S hS) (lowOuterCutoff (a0 * a1) (max 1 (b0 * b1))) W0 W1 X Y R u
          (probeRows η (calibrationForSet S hS) Z) := by
  have h := photon_add_cusp_eq_split η S hS hpS hbad hSne W0 W1 a0 b0 a1 b1 ha0 ha1 hW0 hW1 p
    X Y Z hX hY hZ R hR u hu
  linear_combination h

/-- **(A) ⟺ (B).** For any orthonormal photon family: the photon half is the principal row iff the cusp
half is the free rows `u ≠ 1`. -/
theorem photon_principal_iff_cusp_free (R : Finset O)
    (hR : LowSupport (calibrationForSet S hS) (lowOuterCutoff (a0 * a1) (max 1 (b0 * b1))) X Y R)
    {ι : Type*} [Fintype ι] (u : RayRing → ι → EuclideanSpace ℂ R) (hu : ∀ σ, Orthonormal ℂ (u σ)) :
    photonLow (calibrationForSet S hS) (lowOuterCutoff (a0 * a1) (max 1 (b0 * b1))) W0 W1 X Y R u
        (probeRows η (calibrationForSet S hS) Z) = principalRowIntegral η S p W0 W1 X Y Z ↔
      cuspLow (calibrationForSet S hS) (lowOuterCutoff (a0 * a1) (max 1 (b0 * b1))) W0 W1 X Y R u
          (probeRows η (calibrationForSet S hS) Z) =
        ∑' u : FreeRow, if u = principalFreeRow then 0
          else rowIntegral η S (calibrationForSet S hS) p W0 W1 X Y Z u := by
  have h := photon_defect η S hS hpS hbad hSne W0 W1 a0 b0 a1 b1 ha0 ha1 hW0 hW1 p
    X Y Z hX hY hZ R hR u hu
  constructor
  · intro hA; linear_combination h - hA
  · intro hB; linear_combination h - hB

end Probe

/-! ## The obstruction: the photon half only sees samples of `W₀` -/

/-- The sample point of `W₀` at the physical row `r = (s, m)`: `N m / (N g · q_s · X)`. -/
def samplePoint (C : CalibrationData) (X : ℝ) (r : PhysicalRowIndex) : ℝ :=
  elementNorm r.2 / (elementNorm C.generator * (Ideal.absNorm r.1.val : ℝ) * X)

/-- Two windows agree on the samples the probe uses: at every row `r` with `W₁(q_s/Y) ≠ 0`. With `W₁`
compactly supported and `W₀` supported in `[a₀, b₀]`, only finitely many points matter. -/
def SampleEquiv (C : CalibrationData) (W1 : ℝ → ℂ) (X Y : ℝ) (W0 W0' : ℝ → ℂ) : Prop :=
  ∀ r : PhysicalRowIndex, W1 ((Ideal.absNorm r.1.val : ℝ) / Y) ≠ 0 →
    W0 (samplePoint C X r) = W0' (samplePoint C X r)

theorem physicalRowWeight_sample (C : CalibrationData) (W0 W0' W1 : ℝ → ℂ) (X Y : ℝ)
    (h : SampleEquiv C W1 X Y W0 W0') (r : PhysicalRowIndex) :
    physicalRowWeight C W0 W1 X Y r = physicalRowWeight C W0' W1 X Y r := by
  by_cases h1 : W1 ((Ideal.absNorm r.1.val : ℝ) / Y) = 0
  · rw [physicalRowWeight_outer_zero C W0 W1 X Y r h1, physicalRowWeight_outer_zero C W0' W1 X Y r h1]
  · have he := h r h1
    unfold samplePoint at he
    unfold physicalRowWeight
    simp only [he]

/-- **Sample locality of the photon half.** For ANY family `u` (orthonormal or not) that does not depend on
`W₀`, the photon half of the low integral depends on `W₀` only through its finitely many samples
`W₀(N m/(N g q_s X))`. -/
theorem photonLow_sample_local (C : CalibrationData) (W0 W0' W1 : ℝ → ℂ) (a0 b0 a1 b1 : ℝ)
    (ha0 : 0 < a0) (ha1 : 0 < a1)
    (hW0 : Function.support W0 ⊆ Set.Icc a0 b0) (hW0' : Function.support W0' ⊆ Set.Icc a0 b0)
    (hW1 : Function.support W1 ⊆ Set.Icc a1 b1)
    (hWs : ContDiff ℝ ∞ W0) (hWs' : ContDiff ℝ ∞ W0') (X Y : ℝ) (hX : 0 < X) (hY : 0 < Y)
    (hsame : SampleEquiv C W1 X Y W0 W0') (R : Finset O)
    (hR : LowSupport C (lowOuterCutoff (a0 * a1) (max 1 (b0 * b1))) X Y R)
    {ι : Type*} [Fintype ι] (u : RayRing → ι → EuclideanSpace ℂ R) (B : RayRing → O → ℂ) :
    photonLow C (lowOuterCutoff (a0 * a1) (max 1 (b0 * b1))) W0 W1 X Y R u B =
      photonLow C (lowOuterCutoff (a0 * a1) (max 1 (b0 * b1))) W0' W1 X Y R u B := by
  rw [photonLow_eq_rows C W0 W1 a0 b0 a1 b1 ha0 ha1 hW0 hW1 hWs X Y hX hY R hR u B,
    photonLow_eq_rows C W0' W1 a0 b0 a1 b1 ha0 ha1 hW0' hW1 hWs' X Y hX hY R hR u B]
  exact tsum_congr fun r => by rw [physicalRowWeight_sample C W0 W0' W1 X Y hsame r]

/-- **The aliasing identity.** The whole split `principal + free` is sample-local (it is the probe, a
lattice sum in `m`). So whatever the principal row sees of `W₀` between the samples, the free rows `u ≠ 1`
cancel exactly: for sample-equivalent windows,
`principal(W₀) − principal(W₀') = −(free(W₀) − free(W₀'))`. -/
theorem aliasing_identity (η : HeckeFamily.Character) (S : Finset Id) (hS : ∀ P ∈ S, P.IsMaximal)
    (hpS : ∀ P ∈ S, Prime P) (hbad : fixedBadPrimes ⊆ S) (hSne : S.Nonempty)
    (W0 W0' W1 : SchwartzMap ℝ ℂ) (a0 b0 a1 b1 : ℝ) (ha0 : 0 < a0) (ha1 : 0 < a1)
    (hW0 : Function.support W0 ⊆ Set.Icc a0 b0) (hW0' : Function.support W0' ⊆ Set.Icc a0 b0)
    (hW1 : Function.support W1 ⊆ Set.Icc a1 b1)
    (p : Fin 0 → O) (X Y Z : ℝ) (hX : 0 < X) (hY : 0 < Y) (hZ : 0 < Z)
    (hsame : SampleEquiv (calibrationForSet S hS) W1 X Y W0 W0') :
    principalRowIntegral η S p W0 W1 X Y Z - principalRowIntegral η S p W0' W1 X Y Z =
      -((∑' u : FreeRow, if u = principalFreeRow then 0
          else rowIntegral η S (calibrationForSet S hS) p W0 W1 X Y Z u) -
        ∑' u : FreeRow, if u = principalFreeRow then 0
          else rowIntegral η S (calibrationForSet S hS) p W0' W1 X Y Z u) := by
  have h := probeRows_sum_eq_split η S hS hpS hbad hSne W0 W1 a0 b0 a1 b1 ha0 ha1 hW0 hW1 p
    X Y Z hX hY hZ
  have h' := probeRows_sum_eq_split η S hS hpS hbad hSne W0' W1 a0 b0 a1 b1 ha0 ha1 hW0' hW1 p
    X Y Z hX hY hZ
  have he : (∑' r : PhysicalRowIndex, physicalRowWeight (calibrationForSet S hS) W0 W1 X Y r *
        probeRows η (calibrationForSet S hS) Z (physicalIdealRay r.1) r.2) =
      ∑' r : PhysicalRowIndex, physicalRowWeight (calibrationForSet S hS) W0' W1 X Y r *
        probeRows η (calibrationForSet S hS) Z (physicalIdealRay r.1) r.2 :=
    tsum_congr fun r => by rw [physicalRowWeight_sample _ W0 W0' W1 X Y hsame r]
  rw [h, h'] at he
  linear_combination he

/-- **What (A) for every window would force.** If one family `u`, fixed before the window, gave (A) for all
windows in `[a₀, b₀]`, the principal row would be a function of the finitely many samples of `W₀`. -/
theorem principal_sample_local_of_windowFree (η : HeckeFamily.Character) (S : Finset Id)
    (hS : ∀ P ∈ S, P.IsMaximal) (W1 : SchwartzMap ℝ ℂ) (a0 b0 a1 b1 : ℝ) (ha0 : 0 < a0) (ha1 : 0 < a1)
    (hW1 : Function.support W1 ⊆ Set.Icc a1 b1) (p : Fin 0 → O) (X Y Z : ℝ) (hX : 0 < X) (hY : 0 < Y)
    (R : Finset O)
    (hR : LowSupport (calibrationForSet S hS) (lowOuterCutoff (a0 * a1) (max 1 (b0 * b1))) X Y R)
    {ι : Type*} [Fintype ι] (u : RayRing → ι → EuclideanSpace ℂ R)
    (hall : ∀ W0 : SchwartzMap ℝ ℂ, Function.support W0 ⊆ Set.Icc a0 b0 →
      photonLow (calibrationForSet S hS) (lowOuterCutoff (a0 * a1) (max 1 (b0 * b1))) W0 W1 X Y R u
          (probeRows η (calibrationForSet S hS) Z) = principalRowIntegral η S p W0 W1 X Y Z)
    (W0 W0' : SchwartzMap ℝ ℂ) (h0 : Function.support W0 ⊆ Set.Icc a0 b0)
    (h0' : Function.support W0' ⊆ Set.Icc a0 b0)
    (hsame : SampleEquiv (calibrationForSet S hS) W1 X Y W0 W0') :
    principalRowIntegral η S p W0 W1 X Y Z = principalRowIntegral η S p W0' W1 X Y Z := by
  rw [← hall W0 h0, ← hall W0' h0']
  exact photonLow_sample_local _ W0 W0' W1 a0 b0 a1 b1 ha0 ha1 h0 h0' hW1 (W0.smooth ⊤)
    (W0'.smooth ⊤) X Y hX hY hsame R hR u _

/-- **Named target (not proved here).** OpenAI's principal row sees `W₀` between the probe's samples: two
windows in `[a₀, b₀]` with the same samples have different principal rows. The principal row depends on
`W₀` through `mellin (paperRadialFourier W₀)` on `Re z = 2` (`sourceMellinWeight`), i.e. through the Poisson
dual `Ŵ₀` at the sixth powers `H = a⁶`, an absolutely continuous functional of `W₀`; a finite set of point
samples cannot carry it unless the principal row vanishes identically on windows in `[a₀, b₀]`. -/
def PrincipalRowSampleSensitive (η : HeckeFamily.Character) (S : Finset Id) (hS : ∀ P ∈ S, P.IsMaximal)
    (p : Fin 0 → O) (W1 : SchwartzMap ℝ ℂ) (a0 b0 X Y Z : ℝ) : Prop :=
  ∃ W0 W0' : SchwartzMap ℝ ℂ, Function.support W0 ⊆ Set.Icc a0 b0 ∧
    Function.support W0' ⊆ Set.Icc a0 b0 ∧ SampleEquiv (calibrationForSet S hS) W1 X Y W0 W0' ∧
    principalRowIntegral η S p W0 W1 X Y Z ≠ principalRowIntegral η S p W0' W1 X Y Z

/-- The principal row of the zero window is zero. -/
theorem principalRowIntegral_zero_window (η : HeckeFamily.Character) (S : Finset Id) (p : Fin 0 → O)
    (W1 : SchwartzMap ℝ ℂ) (X Y Z : ℝ) : principalRowIntegral η S p 0 W1 X Y Z = 0 := by
  unfold principalRowIntegral sourceMellinWeight EisensteinSchwartzPoisson.paperRadialFourier
    EisensteinSchwartzPoisson.paperFourier
  simp [mellin]

/-- **Named target, cleaner form (not proved here).** Some window in `[a₀, b₀]` whose samples all vanish (a
window living in the gaps between the probe's finitely many sample points) has a nonzero principal row.
This is the statement that the principal row's kernel in `W₀` is not carried by a finite set; it fails
only in degenerate cases (e.g. `W₁ = 0`, where photon half and principal row are both `0`). -/
def PrincipalRowGapSensitive (η : HeckeFamily.Character) (S : Finset Id) (hS : ∀ P ∈ S, P.IsMaximal)
    (p : Fin 0 → O) (W1 : SchwartzMap ℝ ℂ) (a0 b0 X Y Z : ℝ) : Prop :=
  ∃ W0 : SchwartzMap ℝ ℂ, Function.support W0 ⊆ Set.Icc a0 b0 ∧
    (∀ r : PhysicalRowIndex, W1 ((Ideal.absNorm r.1.val : ℝ) / Y) ≠ 0 →
      W0 (samplePoint (calibrationForSet S hS) X r) = 0) ∧
    principalRowIntegral η S p W0 W1 X Y Z ≠ 0

theorem sampleSensitive_of_gapSensitive (η : HeckeFamily.Character) (S : Finset Id)
    (hS : ∀ P ∈ S, P.IsMaximal) (p : Fin 0 → O) (W1 : SchwartzMap ℝ ℂ) (a0 b0 X Y Z : ℝ)
    (h : PrincipalRowGapSensitive η S hS p W1 a0 b0 X Y Z) :
    PrincipalRowSampleSensitive η S hS p W1 a0 b0 X Y Z := by
  obtain ⟨W0, h0, hz, hne⟩ := h
  refine ⟨W0, 0, h0, by simp, fun r hr => by simp [hz r hr], ?_⟩
  rwa [principalRowIntegral_zero_window]

/-- **No window-free photon family gives (A).** Under the named target, no family `u` on any support set
`R` that is chosen independently of `W₀` (sextic characters in `m`, residue-class Fourier modes, any span
fixed before the window) makes the photon half equal to the principal row for every window in `[a₀, b₀]`.
Orthonormality is not even needed. -/
theorem no_windowFree_photon (η : HeckeFamily.Character) (S : Finset Id) (hS : ∀ P ∈ S, P.IsMaximal)
    (W1 : SchwartzMap ℝ ℂ) (a0 b0 a1 b1 : ℝ) (ha0 : 0 < a0) (ha1 : 0 < a1)
    (hW1 : Function.support W1 ⊆ Set.Icc a1 b1) (p : Fin 0 → O) (X Y Z : ℝ) (hX : 0 < X) (hY : 0 < Y)
    (hT : PrincipalRowSampleSensitive η S hS p W1 a0 b0 X Y Z) (R : Finset O)
    (hR : LowSupport (calibrationForSet S hS) (lowOuterCutoff (a0 * a1) (max 1 (b0 * b1))) X Y R)
    {ι : Type*} [Fintype ι] (u : RayRing → ι → EuclideanSpace ℂ R) :
    ¬ ∀ W0 : SchwartzMap ℝ ℂ, Function.support W0 ⊆ Set.Icc a0 b0 →
      photonLow (calibrationForSet S hS) (lowOuterCutoff (a0 * a1) (max 1 (b0 * b1))) W0 W1 X Y R u
          (probeRows η (calibrationForSet S hS) Z) = principalRowIntegral η S p W0 W1 X Y Z := by
  intro hall
  obtain ⟨W0, W0', h0, h0', hsame, hne⟩ := hT
  exact hne (principal_sample_local_of_windowFree η S hS W1 a0 b0 a1 b1 ha0 ha1 hW1 p X Y Z hX hY
    R hR u hall W0 W0' h0 h0' hsame)

/-- **No window-free photon family gives (B)** either (same target, via (A) ⟺ (B)). -/
theorem no_windowFree_cusp (η : HeckeFamily.Character) (S : Finset Id) (hS : ∀ P ∈ S, P.IsMaximal)
    (hpS : ∀ P ∈ S, Prime P) (hbad : fixedBadPrimes ⊆ S) (hSne : S.Nonempty)
    (W1 : SchwartzMap ℝ ℂ) (a0 b0 a1 b1 : ℝ) (ha0 : 0 < a0) (ha1 : 0 < a1)
    (hW1 : Function.support W1 ⊆ Set.Icc a1 b1) (p : Fin 0 → O) (X Y Z : ℝ) (hX : 0 < X) (hY : 0 < Y)
    (hZ : 0 < Z) (hT : PrincipalRowSampleSensitive η S hS p W1 a0 b0 X Y Z) (R : Finset O)
    (hR : LowSupport (calibrationForSet S hS) (lowOuterCutoff (a0 * a1) (max 1 (b0 * b1))) X Y R)
    {ι : Type*} [Fintype ι] (u : RayRing → ι → EuclideanSpace ℂ R) (hu : ∀ σ, Orthonormal ℂ (u σ)) :
    ¬ ∀ W0 : SchwartzMap ℝ ℂ, Function.support W0 ⊆ Set.Icc a0 b0 →
      cuspLow (calibrationForSet S hS) (lowOuterCutoff (a0 * a1) (max 1 (b0 * b1))) W0 W1 X Y R u
          (probeRows η (calibrationForSet S hS) Z) =
        ∑' u : FreeRow, if u = principalFreeRow then 0
          else rowIntegral η S (calibrationForSet S hS) p W0 W1 X Y Z u := by
  intro hall
  apply no_windowFree_photon η S hS W1 a0 b0 a1 b1 ha0 ha1 hW1 p X Y Z hX hY hT R hR u
  intro W0 h0
  exact (photon_principal_iff_cusp_free η S hS hpS hbad hSne W0 W1 a0 b0 a1 b1 ha0 ha1 h0 hW1 p
    X Y Z hX hY hZ R hR u hu).mpr (hall W0 h0)


/-! ## Part II: the aliasing class, per Poisson block

OpenAI's Poisson step is per block: amplitude ideal `s`, row column `n` (OpenAI's `A`), modulus
`c = (g·n)·s` (`physical_row_poisson`). Here a residue filter `φ` on the dual frequency `H mod c` is pushed
back through Poisson. -/

section FiniteFourier
variable {Q : Type*} [CommRing Q] [Fintype Q] [DecidableEq Q] (ψ : AddChar Q ℂ)

/-- The complete sum of a periodic `P` at dual frequency `h` (OpenAI's `Σ_r P(r) ψ(h r)`). -/
def dualCoeff (P : Q → ℂ) (h : Q) : ℂ := ∑ r, P r * ψ (h * r)

/-- The `φ`-filtered periodic function: keep the dual frequencies with weight `φ`. -/
def filtered (φ : Q → ℂ) (P : Q → ℂ) (r : Q) : ℂ :=
  (Fintype.card Q : ℂ)⁻¹ * ∑ h, φ h * dualCoeff ψ P h * ψ (-(h * r))

variable {ψ}

theorem sum_trace (hψ : ψ.IsPrimitive) (a : Q) :
    ∑ r, ψ (r * a) = if a = 0 then (Fintype.card Q : ℂ) else 0 := by
  rw [AddChar.sum_mulShift a hψ]
  split_ifs <;> simp

theorem sum_trace_pair (hψ : ψ.IsPrimitive) (h H : Q) :
    ∑ r, ψ (-(h * r)) * ψ (H * r) = if h = H then (Fintype.card Q : ℂ) else 0 := by
  have e : ∀ r, ψ (-(h * r)) * ψ (H * r) = ψ (r * (H - h)) := fun r => by
    rw [← AddChar.map_add_eq_mul]; congr 1; ring
  simp_rw [e, sum_trace hψ, sub_eq_zero, eq_comm]

/-- **Filtering commutes with the complete sum**: the dual coefficients of the filtered function are
`φ · (dual coefficients)`. -/
theorem dualCoeff_filtered (hψ : ψ.IsPrimitive) (φ P : Q → ℂ) (H : Q) :
    dualCoeff ψ (filtered ψ φ P) H = φ H * dualCoeff ψ P H := by
  have hcard : (Fintype.card Q : ℂ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  rw [dualCoeff]
  simp only [filtered]
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  have h2 : ∀ h, ∑ r, (Fintype.card Q : ℂ)⁻¹ * (φ h * dualCoeff ψ P h * ψ (-(h * r))) * ψ (H * r) =
      (Fintype.card Q : ℂ)⁻¹ * (φ h * dualCoeff ψ P h) *
        (if h = H then (Fintype.card Q : ℂ) else 0) := by
    intro h
    rw [← sum_trace_pair hψ h H, Finset.mul_sum]
    exact Finset.sum_congr rfl fun r _ => by ring
  rw [Finset.sum_congr rfl fun h _ => h2 h]
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  field_simp

/-- **Fourier inversion**: the filter `1` returns `P`. -/
theorem filtered_one (hψ : ψ.IsPrimitive) (P : Q → ℂ) : filtered ψ (fun _ => 1) P = P := by
  funext r
  have hcard : (Fintype.card Q : ℂ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  simp only [filtered, dualCoeff, one_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  have h2 : ∀ r', ∑ h, P r' * ψ (h * r') * ψ (-(h * r)) =
      P r' * (if r = r' then (Fintype.card Q : ℂ) else 0) := by
    intro r'
    rw [← sum_trace_pair hψ r r', Finset.mul_sum]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [show -(r * h) = -(h * r) by ring, show r' * h = h * r' by ring]
    ring
  rw [Finset.sum_congr rfl fun r' _ => h2 r']
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  field_simp

/-- **Photon + cusp filters add back**: `P_φ + P_{1−φ} = P`. -/
theorem filtered_add_compl (hψ : ψ.IsPrimitive) (φ P : Q → ℂ) (r : Q) :
    filtered ψ φ P r + filtered ψ (fun h => 1 - φ h) P r = P r := by
  conv_rhs => rw [← filtered_one hψ P]
  unfold filtered
  rw [← mul_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun h _ => ?_
  ring

end FiniteFourier

section Block
open EisensteinSchwartzPoisson ActualEisensteinCubic CubicEisenstein ConcreteTraceCRT GaussianShiftedPartition

theorem quotientTrace_isPrimitive (c : O) (hc : c ≠ 0) : (quotientTrace c hc).IsPrimitive :=
  GeneralPrimitiveTrace.eisTraceModChar_breveE_primitive c hc

/-- The block's complete sum is OpenAI's congruence coefficient: `Σ_r P(r) ψ(H r) = N(s) · c_{A,s}(H)`. -/
theorem dualCoeff_physicalQuotient (C : CalibrationData) (A s : O) (hA : A ≠ 0) (hs : s ≠ 0) (H : O) :
    letI : Finite (O ⧸ Ideal.span {(C.generator*A)*s}) :=
      finite_quotient_span (mul_ne_zero (mul_ne_zero C.generator_ne_zero hA) hs)
    letI : Fintype (O ⧸ Ideal.span {(C.generator*A)*s}) := Fintype.ofFinite _
    dualCoeff (quotientTrace ((C.generator*A)*s) (mul_ne_zero (mul_ne_zero C.generator_ne_zero hA) hs))
        (physicalQuotient C A s hs) (Ideal.Quotient.mk _ H) =
      (Ideal.absNorm (Ideal.span {s}) : ℂ) * actualCongruenceCoefficient C A s hA H := by
  let : Finite (O ⧸ Ideal.span {(C.generator*A)*s}) :=
    finite_quotient_span (mul_ne_zero (mul_ne_zero C.generator_ne_zero hA) hs)
  let : Fintype (O ⧸ Ideal.span {(C.generator*A)*s}) := Fintype.ofFinite _
  rw [← actualPhysicalFourier_eq C A s hA hs H]
  exact (tsum_fintype _).symm

/-- **Poisson in reverse, per block.** OpenAI's block `Σ_{m∈𝒪} ψ(m)(m/A)₆ g_s(−m) W(N m/K)` with the dual
frequencies filtered by any residue weight `φ(H mod c)` (`c = gAs`) is again a lattice sample sum, of the
filtered periodic function:
`Σ_m P_φ(m) W(N m/K) = (K/N(gA)) Σ_H φ(H mod c) · c_{A,s}(H) · Ŵ(K·N H/N c)`.
With `φ = 1` this is OpenAI's `physical_row_poisson`. -/
theorem block_poisson_filtered (C : CalibrationData) (A s : O) (hA : A ≠ 0) (hs : s ≠ 0)
    (W : ℝ → ℂ) (hWc : HasCompactSupport W) (hWs : ContDiff ℝ ∞ W) (K : ℝ) (hK : 0 < K)
    (φ : O ⧸ Ideal.span {(C.generator*A)*s} → ℂ) :
    letI : Finite (O ⧸ Ideal.span {(C.generator*A)*s}) :=
      finite_quotient_span (mul_ne_zero (mul_ne_zero C.generator_ne_zero hA) hs)
    letI : Fintype (O ⧸ Ideal.span {(C.generator*A)*s}) := Fintype.ofFinite _
    (∑' m : O, filtered (quotientTrace ((C.generator*A)*s)
        (mul_ne_zero (mul_ne_zero C.generator_ne_zero hA) hs)) φ (physicalQuotient C A s hs)
          (Ideal.Quotient.mk _ m) * W (elementNorm m / K)) =
      ((K / elementNorm (C.generator*A) : ℝ) : ℂ) *
        ∑' H : O, φ (Ideal.Quotient.mk _ H) * actualCongruenceCoefficient C A s hA H *
          paperRadialFourier W (K * elementNorm H / elementNorm ((C.generator*A)*s)) := by
  have hc : (C.generator*A)*s ≠ 0 := mul_ne_zero (mul_ne_zero C.generator_ne_zero hA) hs
  let : Finite (O ⧸ Ideal.span {(C.generator*A)*s}) := finite_quotient_span hc
  let : Fintype (O ⧸ Ideal.span {(C.generator*A)*s}) := Fintype.ofFinite _
  have ht := actual_compact_radial_paper_poisson_trace W hWc hWs K hK ((C.generator*A)*s) hc
    (filtered (quotientTrace ((C.generator*A)*s) hc) φ (physicalQuotient C A s hs))
  have hf : ∀ H : O, dualCoeff (quotientTrace ((C.generator*A)*s) hc)
      (filtered (quotientTrace ((C.generator*A)*s) hc) φ (physicalQuotient C A s hs))
        (Ideal.Quotient.mk _ H) =
      φ (Ideal.Quotient.mk _ H) * ((Ideal.absNorm (Ideal.span {s}) : ℂ) *
        actualCongruenceCoefficient C A s hA H) := fun H => by
    rw [dualCoeff_filtered (quotientTrace_isPrimitive _ hc), dualCoeff_physicalQuotient C A s hA hs]
  change (∑' z : O, filtered (quotientTrace ((C.generator*A)*s) hc) φ (physicalQuotient C A s hs)
      (Ideal.Quotient.mk _ z) * W (‖eisEmbedding z‖ ^ 2 / K)) =
    (K / ‖eisEmbedding ((C.generator*A)*s)‖ ^ 2 : ℝ) • ∑' h : O,
      dualCoeff (quotientTrace ((C.generator*A)*s) hc)
        (filtered (quotientTrace ((C.generator*A)*s) hc) φ (physicalQuotient C A s hs))
        (Ideal.Quotient.mk _ h) *
        paperRadialFourier W (K * ‖eisEmbedding h‖ ^ 2 / ‖eisEmbedding ((C.generator*A)*s)‖ ^ 2) at ht
  simp_rw [hf, eisEmbedding_norm_sq_eq_absNorm_span] at ht
  change (∑' m : O, filtered (quotientTrace ((C.generator*A)*s) hc) φ (physicalQuotient C A s hs)
      (Ideal.Quotient.mk _ m) * W (elementNorm m / K)) =
    (K / elementNorm ((C.generator*A)*s) : ℝ) • ∑' H : O,
      φ (Ideal.Quotient.mk _ H) * ((Ideal.absNorm (Ideal.span {s}) : ℂ) *
        actualCongruenceCoefficient C A s hA H) *
        paperRadialFourier W (K * elementNorm H / elementNorm ((C.generator*A)*s)) at ht
  rw [ht]
  have hre : ∀ H : O, φ (Ideal.Quotient.mk _ H) * ((Ideal.absNorm (Ideal.span {s}) : ℂ) *
      actualCongruenceCoefficient C A s hA H) *
      paperRadialFourier W (K * elementNorm H / elementNorm ((C.generator*A)*s)) =
      (Ideal.absNorm (Ideal.span {s}) : ℂ) * (φ (Ideal.Quotient.mk _ H) *
        actualCongruenceCoefficient C A s hA H *
        paperRadialFourier W (K * elementNorm H / elementNorm ((C.generator*A)*s))) := fun H => by
    ring
  simp_rw [hre]
  rw [tsum_mul_left, Complex.real_smul, ← mul_assoc]
  congr 1
  have hn : (elementNorm s : ℂ) ≠ 0 := by
    simp only [elementNorm, Complex.ofReal_natCast]
    exact_mod_cast Ideal.absNorm_eq_zero_iff.not.mpr (Ideal.span_singleton_eq_bot.not.mpr hs)
  have hnorm : elementNorm ((C.generator*A)*s) = elementNorm (C.generator*A) * elementNorm s := by
    dsimp only [elementNorm]
    rw [← Ideal.span_singleton_mul_span_singleton, map_mul, Nat.cast_mul]
  rw [hnorm]
  have hgA : (elementNorm (C.generator*A) : ℂ) ≠ 0 := by
    simp only [elementNorm, Complex.ofReal_natCast]
    exact_mod_cast Ideal.absNorm_eq_zero_iff.not.mpr
      (Ideal.span_singleton_eq_bot.not.mpr (mul_ne_zero C.generator_ne_zero hA))
  simp only [elementNorm, Complex.ofReal_natCast] at hn hgA ⊢
  push_cast
  field_simp

end Block

/-! ### The photon class of a block -/

section PhotonClass

/-- **Photon residues mod `c`**: the unit sixth powers. For `H` prime to `c` this says every sextic symbol
of `H` at the primes of `c` agrees with that of `1`. -/
def photonResidues (c : O) : Set (O ⧸ Ideal.span {c}) := {x | IsUnit x ∧ ∃ t, x = t ^ 6}

/-- **The block photon class of free rows**: `u` is a unit sixth power mod `c`. -/
def blockPhotonClass (c : O) : Set FreeRow :=
  {u | Ideal.Quotient.mk (Ideal.span {c}) u.val ∈ photonResidues c}

/-- The photon filter on dual frequencies of the block. -/
def photonFilter (c : O) (x : O ⧸ Ideal.span {c}) : ℂ := if x ∈ photonResidues c then 1 else 0

theorem unit_sixth_mul_iff {R : Type*} [CommRing R] (x y : R) :
    (IsUnit (x * y ^ 6) ∧ ∃ t, x * y ^ 6 = t ^ 6) ↔ ((IsUnit x ∧ ∃ t, x = t ^ 6) ∧ IsUnit y) := by
  constructor
  · rintro ⟨hu, t, ht⟩
    have hx : IsUnit x := isUnit_of_mul_isUnit_left hu
    have hy : IsUnit y := (isUnit_pow_iff (by norm_num : (6 : ℕ) ≠ 0)).mp (isUnit_of_mul_isUnit_right hu)
    obtain ⟨v, rfl⟩ := hy
    refine ⟨⟨hx, t * ↑v⁻¹, ?_⟩, v.isUnit⟩
    calc x = x * (↑v : R) ^ 6 * (↑v⁻¹ : R) ^ 6 := by
            rw [mul_assoc, ← mul_pow, Units.mul_inv, one_pow, mul_one]
      _ = (t * ↑v⁻¹) ^ 6 := by rw [ht, mul_pow]
  · rintro ⟨⟨hx, t, rfl⟩, hy⟩
    exact ⟨hx.mul (hy.pow 6), t * y, by ring⟩

/-- **The photon residues in free-row coordinates.** `H = u·a⁶` is a photon residue mod `c` iff `u` is in
the block photon class and `a` is prime to `c`. -/
theorem mul_sixth_mem_photonResidues_iff (c u a : O) :
    Ideal.Quotient.mk (Ideal.span {c}) (u * a ^ 6) ∈ photonResidues c ↔
      Ideal.Quotient.mk (Ideal.span {c}) u ∈ photonResidues c ∧
        IsUnit (Ideal.Quotient.mk (Ideal.span {c}) a) := by
  simp only [photonResidues, Set.mem_ofPred_eq, map_mul, map_pow]
  exact unit_sixth_mul_iff _ _

theorem sixthFrequency_mem_photonResidues_iff (c : O) (p : FreeRow × HeckeInverseAmplification.NonzeroIdeal) :
    Ideal.Quotient.mk (Ideal.span {c}) (sixthFrequencyEquiv p).val ∈ photonResidues c ↔
      p.1 ∈ blockPhotonClass c ∧
        IsUnit (Ideal.Quotient.mk (Ideal.span {c}) (ConcretePrimeRowBridge.idealGenerator p.2.val)) := by
  rw [sixthFrequencyEquiv_apply, mul_sixth_mem_photonResidues_iff]
  rfl

theorem zero_not_mem_photonResidues (c : O) (hc : ¬ IsUnit c) : (0 : O ⧸ Ideal.span {c}) ∉ photonResidues c := by
  rintro ⟨hu, -⟩
  apply hc
  have h1 : (1 : O ⧸ Ideal.span {c}) = 0 := (isUnit_zero_iff.mp hu).symm
  have hm : (1 : O) ∈ Ideal.span {c} := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_one, h1]
  exact isUnit_of_dvd_one (Ideal.mem_span_singleton.mp hm)

/-- **How the classes vary with the block**: a finer modulus gives a smaller class. If `c ∣ c'`, the
photon class mod `c'` lies in the photon class mod `c`. -/
theorem blockPhotonClass_anti {c c' : O} (h : c ∣ c') : blockPhotonClass c' ⊆ blockPhotonClass c := by
  intro u hu
  obtain ⟨hunit, t, ht⟩ := hu
  have hle : Ideal.span {c'} ≤ Ideal.span {c} := Ideal.span_singleton_le_span_singleton.mpr h
  let f := Ideal.Quotient.factor hle
  have hf : ∀ x : O, f (Ideal.Quotient.mk _ x) = Ideal.Quotient.mk _ x := fun x => rfl
  refine ⟨?_, f t, ?_⟩
  · rw [← hf]; exact hunit.map f
  · rw [← hf, ht, map_pow]

theorem mk_mem_photonResidues_iff (c u : O) :
    Ideal.Quotient.mk (Ideal.span {c}) u ∈ photonResidues c ↔ IsCoprime c u ∧ ∃ t : O, c ∣ u - t ^ 6 := by
  simp only [photonResidues, Set.mem_ofPred_eq, CubicEisenstein.isUnit_quotient_span_iff]
  refine and_congr Iff.rfl ⟨?_, ?_⟩
  · rintro ⟨t, ht⟩
    obtain ⟨t', rfl⟩ := Ideal.Quotient.mk_surjective t
    refine ⟨t', Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp ?_)⟩
    rw [ht, map_pow]
  · rintro ⟨t', ht⟩
    refine ⟨Ideal.Quotient.mk _ t', ?_⟩
    rw [← map_pow]
    exact Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr ht)

/-- **The block photon class is local (CRT).** For coprime moduli the class of the product is the
intersection: `class(c₁c₂) = class(c₁) ∩ class(c₂)`. So `class(gAs) = class(g) ∩ class(A) ∩ class(s)`:
each block's class is cut out by the sextic symbols at the amplitude's primes (`s`, `g`) and at the row's
primes (`A`). -/
theorem blockPhotonClass_mul {c₁ c₂ : O} (h : IsCoprime c₁ c₂) :
    blockPhotonClass (c₁ * c₂) = blockPhotonClass c₁ ∩ blockPhotonClass c₂ := by
  ext u
  simp only [blockPhotonClass, Set.mem_ofPred_eq, Set.mem_inter_iff, mk_mem_photonResidues_iff]
  constructor
  · rintro ⟨hcop, t, ht⟩
    exact ⟨⟨IsCoprime.of_mul_left_left hcop, t, (dvd_mul_right c₁ c₂).trans ht⟩,
      ⟨IsCoprime.of_mul_left_right hcop, t, (dvd_mul_left c₂ c₁).trans ht⟩⟩
  · rintro ⟨⟨h1, t₁, ht₁⟩, ⟨h2, t₂, ht₂⟩⟩
    refine ⟨IsCoprime.mul_left h1 h2, ?_⟩
    obtain ⟨a, b, hab⟩ := h
    let T := t₁ * (b * c₂) + t₂ * (a * c₁)
    have e1 : c₁ ∣ T - t₁ := ⟨a * (t₂ - t₁), by
      have : b * c₂ = 1 - a * c₁ := by linear_combination hab
      simp only [T, this]; ring⟩
    have e2 : c₂ ∣ T - t₂ := ⟨b * (t₁ - t₂), by
      have : a * c₁ = 1 - b * c₂ := by linear_combination hab
      simp only [T, this]; ring⟩
    refine ⟨T, IsCoprime.mul_dvd ⟨a, b, hab⟩ ?_ ?_⟩
    · have := e1.trans (sub_dvd_pow_sub_pow T t₁ 6)
      have h' := dvd_sub ht₁ this
      rwa [show u - t₁ ^ 6 - (T ^ 6 - t₁ ^ 6) = u - T ^ 6 by ring] at h'
    · have := e2.trans (sub_dvd_pow_sub_pow T t₂ 6)
      have h' := dvd_sub ht₂ this
      rwa [show u - t₂ ^ 6 - (T ^ 6 - t₂ ^ 6) = u - T ^ 6 by ring] at h'

end PhotonClass

/-! ### Per block: (A′) and (B′) -/

section BlockSplit
open EisensteinSchwartzPoisson ActualEisensteinCubic CubicEisenstein ConcreteTraceCRT

variable (C : CalibrationData) (A s : O) (hA : A ≠ 0) (hs : s ≠ 0)

/-- The block's photon sample function: OpenAI's periodic block function with only the photon residues of
the dual frequency kept. -/
def blockPhoton : O ⧸ Ideal.span {(C.generator*A)*s} → ℂ :=
  letI : Finite (O ⧸ Ideal.span {(C.generator*A)*s}) :=
    finite_quotient_span (mul_ne_zero (mul_ne_zero C.generator_ne_zero hA) hs)
  letI : Fintype (O ⧸ Ideal.span {(C.generator*A)*s}) := Fintype.ofFinite _
  filtered (quotientTrace ((C.generator*A)*s) (mul_ne_zero (mul_ne_zero C.generator_ne_zero hA) hs))
    (photonFilter ((C.generator*A)*s)) (physicalQuotient C A s hs)

/-- The block's cusp sample function: the complementary dual frequencies. -/
def blockCusp : O ⧸ Ideal.span {(C.generator*A)*s} → ℂ :=
  letI : Finite (O ⧸ Ideal.span {(C.generator*A)*s}) :=
    finite_quotient_span (mul_ne_zero (mul_ne_zero C.generator_ne_zero hA) hs)
  letI : Fintype (O ⧸ Ideal.span {(C.generator*A)*s}) := Fintype.ofFinite _
  filtered (quotientTrace ((C.generator*A)*s) (mul_ne_zero (mul_ne_zero C.generator_ne_zero hA) hs))
    (fun x => 1 - photonFilter ((C.generator*A)*s) x) (physicalQuotient C A s hs)

theorem blockPhoton_add_blockCusp (x : O ⧸ Ideal.span {(C.generator*A)*s}) :
    blockPhoton C A s hA hs x + blockCusp C A s hA hs x = physicalQuotient C A s hs x := by
  let : Finite (O ⧸ Ideal.span {(C.generator*A)*s}) :=
    finite_quotient_span (mul_ne_zero (mul_ne_zero C.generator_ne_zero hA) hs)
  let : Fintype (O ⧸ Ideal.span {(C.generator*A)*s}) := Fintype.ofFinite _
  exact filtered_add_compl (quotientTrace_isPrimitive _ _) _ _ x

/-- **(A′), per block.** The block's photon half, a lattice sample sum, is exactly the photon-class dual
terms, written in OpenAI's free-row coordinates `H = u·gen(L)⁶`: rows `u` in the block photon class, with
`gen(L)` prime to `c = gAs`. (`H = 0` is not a photon residue when `c` is not a unit.) -/
theorem block_photon_eq_class (W : ℝ → ℂ) (hWc : HasCompactSupport W) (hWs : ContDiff ℝ ∞ W)
    (K : ℝ) (hK : 0 < K) (hc1 : ¬ IsUnit ((C.generator*A)*s)) :
    (∑' m : O, blockPhoton C A s hA hs (Ideal.Quotient.mk _ m) * W (elementNorm m / K)) =
      ((K / elementNorm (C.generator*A) : ℝ) : ℂ) *
        ∑' p : FreeRow × HeckeInverseAmplification.NonzeroIdeal,
          (if p.1 ∈ blockPhotonClass ((C.generator*A)*s) ∧
              IsUnit (Ideal.Quotient.mk (Ideal.span {(C.generator*A)*s})
                (ConcretePrimeRowBridge.idealGenerator p.2.val)) then
            actualCongruenceCoefficient C A s hA (sixthFrequencyEquiv p).val *
              paperRadialFourier W (K * elementNorm (sixthFrequencyEquiv p).val /
                elementNorm ((C.generator*A)*s))
          else 0) := by
  have h := block_poisson_filtered C A s hA hs W hWc hWs K hK (photonFilter ((C.generator*A)*s))
  unfold blockPhoton
  rw [h]
  congr 1
  let F : O → ℂ := fun H => photonFilter ((C.generator*A)*s) (Ideal.Quotient.mk _ H) *
    actualCongruenceCoefficient C A s hA H *
    paperRadialFourier W (K * elementNorm H / elementNorm ((C.generator*A)*s))
  have hsupp : Function.support F ⊆ {H : O | H ≠ 0} := by
    intro H hH h0
    apply hH
    simp only [F, h0, photonFilter, map_zero, zero_not_mem_photonResidues _ hc1, ite_false, zero_mul]
  change (∑' H : O, F H) = _
  rw [← tsum_subtype_eq_of_support_subset hsupp]
  change (∑' H : NonzeroFrequency, F H.val) = _
  rw [← sixthFrequencyEquiv.tsum_eq]
  refine tsum_congr fun p => ?_
  simp only [F, photonFilter]
  rw [if_congr (sixthFrequency_mem_photonResidues_iff _ p) rfl rfl]
  split_ifs <;> ring

/-- **(B′), per block.** The block's cusp half is exactly the complementary dual terms. -/
theorem block_cusp_eq_compl (W : ℝ → ℂ) (hWc : HasCompactSupport W) (hWs : ContDiff ℝ ∞ W)
    (K : ℝ) (hK : 0 < K) :
    (∑' m : O, blockCusp C A s hA hs (Ideal.Quotient.mk _ m) * W (elementNorm m / K)) =
      ((K / elementNorm (C.generator*A) : ℝ) : ℂ) *
        ∑' H : O, (1 - photonFilter ((C.generator*A)*s) (Ideal.Quotient.mk _ H)) *
          actualCongruenceCoefficient C A s hA H *
            paperRadialFourier W (K * elementNorm H / elementNorm ((C.generator*A)*s)) := by
  have h := block_poisson_filtered C A s hA hs W hWc hWs K hK
    (fun x => 1 - photonFilter ((C.generator*A)*s) x)
  unfold blockCusp
  exact h

/-- **Photon + cusp is OpenAI's block**, on the sample side (finite sums). -/
theorem block_photon_add_cusp (W : ℝ → ℂ) (hWc : HasCompactSupport W) (K : ℝ) (hK : 0 < K) :
    (∑' m : O, blockPhoton C A s hA hs (Ideal.Quotient.mk _ m) * W (elementNorm m / K)) +
      (∑' m : O, blockCusp C A s hA hs (Ideal.Quotient.mk _ m) * W (elementNorm m / K)) =
      ∑' m : O, calibratedNumerator C A m * sexticGauss s hs (-m) * W (elementNorm m / K) := by
  have hfin := elementWindow_finite_support W hWc K hK
  have hsum : ∀ F : O → ℂ, Summable (fun m => F m * W (elementNorm m / K)) := fun F =>
    summable_of_hasFiniteSupport (hfin.subset (Function.support_mul_subset_right _ _))
  rw [← (hsum _).tsum_add (hsum _)]
  refine tsum_congr fun m => ?_
  rw [← add_mul, blockPhoton_add_blockCusp, physicalQuotient_mk]

end BlockSplit

/-! ### The photon class is the aliasing class of `1` -/

section Invariance
variable {Q : Type*} [CommRing Q] [Fintype Q] [DecidableEq Q] {ψ : AddChar Q ℂ}

omit [DecidableEq Q] in
/-- If `P` is invariant under multiplication by a unit `v`, its complete sums are invariant under `H ↦ H v`. -/
theorem dualCoeff_mul_unit (P : Q → ℂ) (v : Qˣ) (hP : ∀ r, P (↑v * r) = P r) (H : Q) :
    dualCoeff ψ P (H * ↑v) = dualCoeff ψ P H := by
  unfold dualCoeff
  refine Fintype.sum_equiv (Units.mulLeft v) (fun r => P r * ψ (H * ↑v * r))
    (fun r => P r * ψ (H * r)) fun r => ?_
  simp only [Units.mulLeft_apply]
  rw [hP, mul_assoc]

omit [DecidableEq Q] in
/-- If `P` is invariant under unit sixth powers, its complete sum is the same at every photon residue as
at `1`. -/
theorem dualCoeff_photon (P : Q → ℂ) (hP : ∀ (v : Qˣ) r, P (↑v ^ 6 * r) = P r) (x : Q)
    (hx : IsUnit x ∧ ∃ t, x = t ^ 6) : dualCoeff ψ P x = dualCoeff ψ P 1 := by
  obtain ⟨hu, t, rfl⟩ := hx
  have ht : IsUnit t := (isUnit_pow_iff (by norm_num : (6 : ℕ) ≠ 0)).mp hu
  have h := dualCoeff_mul_unit (ψ := ψ) P (ht.unit ^ 6) (fun r => by
    rw [Units.val_pow_eq_pow_val, IsUnit.unit_spec]; exact hP ht.unit r) 1
  rw [one_mul, Units.val_pow_eq_pow_val, IsUnit.unit_spec] at h
  exact h

end Invariance

section OpenAIInvariance
open ActualEisensteinCubic CubicEisenstein ConcreteTraceCRT GaussianShiftedPartition CanonicalRowCompletion

theorem outerQuotient_mk (s m : O) :
    outerQuotient s (Ideal.Quotient.mk _ m) = idealRowHom m (Ideal.span {s}) :=
  sexticGauss_coefficient_mk s m

/-- OpenAI's outer Gauss-sum numerator is invariant under unit sixth powers. -/
theorem outerQuotient_sixth (s : O) (hsS : Supported (Ideal.span {s}))
    (v : (O ⧸ Ideal.span {s})ˣ) (d : O ⧸ Ideal.span {s}) :
    outerQuotient s (↑v ^ 6 * d) = outerQuotient s d := by
  obtain ⟨w, hw⟩ := Ideal.Quotient.mk_surjective (↑v : O ⧸ Ideal.span {s})
  obtain ⟨m, rfl⟩ := Ideal.Quotient.mk_surjective d
  have hcop : IsCoprime s w := (isUnit_quotient_span_iff s w).mp (by rw [hw]; exact v.isUnit)
  rw [← hw, ← map_pow, ← map_mul, outerQuotient_mk, outerQuotient_mk, idealRowHom_argument_mul,
    idealRowHom_sixth_mask w _ hsS, ite_eq_left ((Ideal.isCoprime_span_singleton_iff _ _).mpr hcop), one_mul]

/-- OpenAI's sextic Gauss sum is invariant under unit sixth powers of the frequency. -/
theorem sexticGauss_sixth (s : O) (hs : s ≠ 0) (hsS : Supported (Ideal.span {s})) (w h : O)
    (hw : IsCoprime s w) : sexticGauss s hs (w ^ 6 * h) = sexticGauss s hs h := by
  let : Finite (O ⧸ Ideal.span {s}) := finite_quotient_span hs
  let : Fintype (O ⧸ Ideal.span {s}) := Fintype.ofFinite _
  have hu : IsUnit (Ideal.Quotient.mk (Ideal.span {s}) w) := (isUnit_quotient_span_iff s w).mpr hw
  have e : ∀ k : O, sexticGauss s hs k =
      dualCoeff (quotientTrace s hs) (outerQuotient s) (Ideal.Quotient.mk _ k) := fun k => by
    rw [← rawFourier_outer]; exact tsum_fintype _
  rw [e, e]
  have h1 := dualCoeff_mul_unit (ψ := quotientTrace s hs) (outerQuotient s) (hu.unit ^ 6)
    (fun r => by rw [Units.val_pow_eq_pow_val]; exact outerQuotient_sixth s hsS hu.unit r)
    (Ideal.Quotient.mk _ h)
  rw [Units.val_pow_eq_pow_val, IsUnit.unit_spec] at h1
  rw [← h1, map_mul, map_pow, mul_comm]

/-- OpenAI's calibrated numerator `ψ(m)(m/A)₆` is invariant under unit sixth powers. -/
theorem calibratedNumerator_sixth (S : Finset Id) (hS : ∀ P ∈ S, P.IsMaximal) (A w m : O)
    (hAS : Supported (Ideal.span {A})) (hwg : IsCoprime (calibrationForSet S hS).generator w)
    (hwA : IsCoprime A w) :
    calibratedNumerator (calibrationForSet S hS) A (w ^ 6 * m) =
      calibratedNumerator (calibrationForSet S hS) A m := by
  unfold calibratedNumerator
  rw [map_mul, map_pow, calibrationForSet_residue_sixth S hS w hwg, one_mul, idealRowHom_argument_mul,
    idealRowHom_sixth_mask w _ hAS, ite_eq_left ((Ideal.isCoprime_span_singleton_iff _ _).mpr hwA), one_mul]

/-- **OpenAI's block function is invariant under unit sixth powers mod `c = gAs`.** -/
theorem physicalQuotient_sixth (S : Finset Id) (hS : ∀ P ∈ S, P.IsMaximal) (A s : O) (hs : s ≠ 0)
    (hAS : Supported (Ideal.span {A})) (hsS : Supported (Ideal.span {s}))
    (v : (O ⧸ Ideal.span {((calibrationForSet S hS).generator*A)*s})ˣ)
    (x : O ⧸ Ideal.span {((calibrationForSet S hS).generator*A)*s}) :
    physicalQuotient (calibrationForSet S hS) A s hs (↑v ^ 6 * x) =
      physicalQuotient (calibrationForSet S hS) A s hs x := by
  obtain ⟨w, hw⟩ := Ideal.Quotient.mk_surjective
    (↑v : O ⧸ Ideal.span {((calibrationForSet S hS).generator*A)*s})
  obtain ⟨m, rfl⟩ := Ideal.Quotient.mk_surjective x
  have hcop : IsCoprime (((calibrationForSet S hS).generator*A)*s) w :=
    (isUnit_quotient_span_iff _ w).mp (by rw [hw]; exact v.isUnit)
  have hgA : IsCoprime ((calibrationForSet S hS).generator*A) w := IsCoprime.of_mul_left_left hcop
  have hsw : IsCoprime s w := IsCoprime.of_mul_left_right hcop
  have hg : IsCoprime (calibrationForSet S hS).generator w := IsCoprime.of_mul_left_left hgA
  have hAw : IsCoprime A w := IsCoprime.of_mul_left_right hgA
  rw [← hw, ← map_pow, ← map_mul, physicalQuotient_mk, physicalQuotient_mk,
    calibratedNumerator_sixth S hS A w m hAS hg hAw, show -(w ^ 6 * m) = w ^ 6 * -m by ring,
    sexticGauss_sixth s hs hsS w (-m) hsw]

/-- **The photon class is the aliasing class of `1`.** On every photon residue, OpenAI's congruence
coefficient equals its value at `H = 1`: these dual frequencies are indistinguishable from the principal
one at modulus `gAs`. -/
theorem actualCongruenceCoefficient_photon (S : Finset Id) (hS : ∀ P ∈ S, P.IsMaximal) (A s : O)
    (hA : A ≠ 0) (hs : s ≠ 0) (hAS : Supported (Ideal.span {A})) (hsS : Supported (Ideal.span {s}))
    (H : O) (hH : Ideal.Quotient.mk _ H ∈ photonResidues (((calibrationForSet S hS).generator*A)*s)) :
    actualCongruenceCoefficient (calibrationForSet S hS) A s hA H =
      actualCongruenceCoefficient (calibrationForSet S hS) A s hA 1 := by
  set C := calibrationForSet S hS
  let : Finite (O ⧸ Ideal.span {(C.generator*A)*s}) :=
    finite_quotient_span (mul_ne_zero (mul_ne_zero C.generator_ne_zero hA) hs)
  let : Fintype (O ⧸ Ideal.span {(C.generator*A)*s}) := Fintype.ofFinite _
  have h1 := dualCoeff_physicalQuotient C A s hA hs H
  have h2 := dualCoeff_physicalQuotient C A s hA hs 1
  have hd := dualCoeff_photon (ψ := quotientTrace ((C.generator*A)*s)
    (mul_ne_zero (mul_ne_zero C.generator_ne_zero hA) hs)) (physicalQuotient C A s hs)
    (fun v r => physicalQuotient_sixth S hS A s hs hAS hsS v r) _ hH
  rw [map_one] at h2
  rw [h1, h2] at hd
  have hn : (Ideal.absNorm (Ideal.span {s}) : ℂ) ≠ 0 := by
    exact_mod_cast Ideal.absNorm_eq_zero_iff.not.mpr (Ideal.span_singleton_eq_bot.not.mpr hs)
  exact mul_left_cancel₀ hn hd

end OpenAIInvariance

/-- **(A′), per block, in final form.** For OpenAI's calibration, with `A`, `s` supported and `c = gAs`
not a unit: the block's photon half (a lattice sample sum) is `c_{A,s}(1)` times the archimedean sum of
`Ŵ` over the free rows of the block photon class, with `gen(L)` prime to `c`:
`Σ_m P_ph(m) W(N m/K) = (K/N(gA)) · c_{A,s}(1) · Σ'_{(u,L) : u ∈ class(c), (gen L, c) = 1} Ŵ(K·N(u gen(L)⁶)/N c)`. -/
theorem block_photon_eq_class_one (S : Finset Id) (hS : ∀ P ∈ S, P.IsMaximal) (A s : O)
    (hA : A ≠ 0) (hs : s ≠ 0) (hAS : CanonicalQuadraticSieve.Supported (Ideal.span {A}))
    (hsS : CanonicalQuadraticSieve.Supported (Ideal.span {s}))
    (W : ℝ → ℂ) (hWc : HasCompactSupport W) (hWs : ContDiff ℝ ∞ W) (K : ℝ) (hK : 0 < K)
    (hc1 : ¬ IsUnit (((calibrationForSet S hS).generator*A)*s)) :
    (∑' m : O, blockPhoton (calibrationForSet S hS) A s hA hs (Ideal.Quotient.mk _ m) *
        W (elementNorm m / K)) =
      ((K / elementNorm ((calibrationForSet S hS).generator*A) : ℝ) : ℂ) *
        ∑' p : FreeRow × HeckeInverseAmplification.NonzeroIdeal,
          (if p.1 ∈ blockPhotonClass (((calibrationForSet S hS).generator*A)*s) ∧
              IsUnit (Ideal.Quotient.mk (Ideal.span {((calibrationForSet S hS).generator*A)*s})
                (ConcretePrimeRowBridge.idealGenerator p.2.val)) then
            actualCongruenceCoefficient (calibrationForSet S hS) A s hA 1 *
              EisensteinSchwartzPoisson.paperRadialFourier W (K * elementNorm (sixthFrequencyEquiv p).val /
                elementNorm (((calibrationForSet S hS).generator*A)*s))
          else 0) := by
  rw [block_photon_eq_class _ A s hA hs W hWc hWs K hK hc1]
  congr 1
  refine tsum_congr fun p => ?_
  split_ifs with hp
  · rw [actualCongruenceCoefficient_photon S hS A s hA hs hAS hsS _
      ((sixthFrequency_mem_photonResidues_iff _ p).mpr hp)]
  · rfl

end Bridge.PhotonPrincipalSplit

end

end OAI

#print axioms OAI.Bridge.PhotonPrincipalSplit.photonLow_eq_rows
#print axioms OAI.Bridge.PhotonPrincipalSplit.cuspLow_eq_rows
#print axioms OAI.Bridge.PhotonPrincipalSplit.joined_eq_photon_add_cusp
#print axioms OAI.Bridge.PhotonPrincipalSplit.photon_add_cusp_eq_split
#print axioms OAI.Bridge.PhotonPrincipalSplit.photon_defect
#print axioms OAI.Bridge.PhotonPrincipalSplit.photon_principal_iff_cusp_free
#print axioms OAI.Bridge.PhotonPrincipalSplit.photonLow_sample_local
#print axioms OAI.Bridge.PhotonPrincipalSplit.aliasing_identity
#print axioms OAI.Bridge.PhotonPrincipalSplit.principal_sample_local_of_windowFree
#print axioms OAI.Bridge.PhotonPrincipalSplit.sampleSensitive_of_gapSensitive
#print axioms OAI.Bridge.PhotonPrincipalSplit.no_windowFree_photon
#print axioms OAI.Bridge.PhotonPrincipalSplit.no_windowFree_cusp
#print axioms OAI.Bridge.PhotonPrincipalSplit.dualCoeff_filtered
#print axioms OAI.Bridge.PhotonPrincipalSplit.filtered_one
#print axioms OAI.Bridge.PhotonPrincipalSplit.filtered_add_compl
#print axioms OAI.Bridge.PhotonPrincipalSplit.block_poisson_filtered
#print axioms OAI.Bridge.PhotonPrincipalSplit.mul_sixth_mem_photonResidues_iff
#print axioms OAI.Bridge.PhotonPrincipalSplit.sixthFrequency_mem_photonResidues_iff
#print axioms OAI.Bridge.PhotonPrincipalSplit.blockPhotonClass_anti
#print axioms OAI.Bridge.PhotonPrincipalSplit.blockPhotonClass_mul
#print axioms OAI.Bridge.PhotonPrincipalSplit.physicalQuotient_sixth
#print axioms OAI.Bridge.PhotonPrincipalSplit.actualCongruenceCoefficient_photon
#print axioms OAI.Bridge.PhotonPrincipalSplit.block_photon_eq_class
#print axioms OAI.Bridge.PhotonPrincipalSplit.block_photon_eq_class_one
#print axioms OAI.Bridge.PhotonPrincipalSplit.block_cusp_eq_compl
#print axioms OAI.Bridge.PhotonPrincipalSplit.block_photon_add_cusp
