import OAI.Bridge.EulerHalf

/-!
# The photon split with OpenAI's own Euler correction, at every boundary θ (2026-10-23)

`EulerHalf` settled clause 1 of `ContractSpine.PhotonSplitAt` at `½` for the probe's own correction
`sourceCorrection η S = c_S · M_S · G_S`. This file does the same at every boundary `½ ≤ θ ≤ 41999/48000` and
**discharges clause 1 outright for `θ ≥ 2/3`**, on OpenAI's own source data `F` and its own exclusion set `F.S`.

* `motiveProduct_analytic` (**proved**): the motive's Euler product `M_S = L_S(λ̄η⁶, 6s − 3)` is analytic on
  `Re s > 2/3`. Together with `EulerHalf` it is also zero-free there.
* `MotiveClauseAt θ S` (clause 1′ at `θ`): for every primitive `η`, `M_S` continues to `Re s > θ` and does not vanish
  at a zero of `L(η, ·)` in the band `θ < Re s ≤ 2/3`. At `θ = ½` it is `EulerHalf.MotiveClauseHalf`
  (`motiveClauseAt_half_iff`).
* `motiveClauseAt_of_two_thirds_le` (**proved**): for `θ ≥ 2/3` clause 1′ holds, with `L = M_S` itself and the band
  empty.
* `PhotonSplitMotiveAt θ c` has clause 1′ at `θ`, the low bound at `θ`, the photon principal rows against OpenAI's own
  `signal(χ, sourceCorrection η F.S)`, and the free rows. `beta_le_of_photonSplitMotiveAt` and
  `zeta_ne_zero_of_photonSplitMotiveAt` hold for `½ ≤ θ ≤ 41999/48000`.
* `PhotonSplitThreeAt θ c` has the three probe clauses only. `beta_le_of_threeAt`: for `2/3 ≤ θ ≤ 41999/48000` they
  alone give `β ≤ θ`. **No Euler input, and no enlarging of OpenAI's exclusion set.** (`EulerClauseTheta` filled the
  strict clause for `θ > 2/3` only after enlarging `S`, which changes the source data.)

* `motiveChar S η : Ideal O →*₀ ℂ` (completely multiplicative, `ψ(𝔭) = A_𝔭` off `S`) and `motiveProduct_eq_series`
  (**proved**): `M_S(s) = IdealEuler.series ψ_{η,S} (6s − 3)` on `Re s > 2/3`. The motive factor is OpenAI's ideal
  L-series of `ψ_{η,S}` at `w = 6s − 3`. Its continuation is proved in `MotiveHecke` (`motiveContinuation`).

So between `2/3` and OpenAI's `41999/48000` the photon split needs only the probe clauses (low, principal, free). Below
`2/3` it also needs the motive's continuation and the no-common-zero condition in the band `θ < Re s ≤ 2/3`.
-/

namespace OAI

noncomputable section
open Filter Asymptotics
open scoped Classical BigOperators Topology

namespace Bridge.MotiveSpine
open SevenEighths SevenEighths.ProbeEuler SevenEighths.ProbePhysical SevenEighths.HeckeFamily
open SevenEighths.HeckeZeroSupremum SevenEighths.HeckeSignal Bridge.ForceHalf Bridge.MotiveEuler
open Bridge.ContractSpine Bridge.ContractHigh Bridge.EulerHalf
local notation "O" => ActualEisensteinCubic.O
local notation "Id" => Ideal O

variable {S : Finset Id}

/-! ## 1. The motive's Euler product is analytic above `2/3` -/

lemma motiveFactor_analytic (η : Character) (P : PrimeIdeal) (hP : 4 ≤ nrm P) :
    AnalyticOnNhd ℂ (motiveFactor η P) {s : ℂ | 1 / 2 < s.re} := by
  apply DifferentiableOn.analyticOnNhd _ (Complex.isOpen_re_gt _)
  intro s hs
  have hQ : (nrm P : ℂ) ≠ 0 := by exact_mod_cast (by linarith : nrm P ≠ 0)
  have hR := one_sub_R_ne_zero η P hP hs
  apply DifferentiableAt.differentiableWithinAt
  unfold motiveFactor
  fun_prop (disch := first | assumption | exact Or.inl hQ)

/-- **`M_S` is analytic on `Re s > 2/3`.** -/
theorem motiveProduct_analytic (hS : NormFour S) (η : Character) :
    AnalyticOnNhd ℂ (motiveProduct S η) {s : ℂ | 2 / 3 < s.re} := by
  intro s₀ hs₀
  have hs₀' : (2 / 3 : ℝ) < s₀.re := hs₀
  have hθ1 : (2 / 3 : ℝ) < (2 / 3 + s₀.re) / 2 := by linarith
  have hθs : (2 / 3 + s₀.re) / 2 < s₀.re := by linarith
  have hr1 : 2 * (4 : ℝ) ^ (3 - 6 * ((2 / 3 + s₀.re) / 2)) < 1 := by
    have : (4 : ℝ) ^ (3 - 6 * ((2 / 3 + s₀.re) / 2)) < 4 ^ (-(1 : ℝ)) :=
      Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
    rw [Real.rpow_neg_one] at this
    linarith
  have hsum : Summable (fun P : {P : PrimeIdeal // P.val ∉ S} =>
      2 * nrm P.val ^ (3 - 6 * ((2 / 3 + s₀.re) / 2))) := by
    have h := ((primeNorm_summable (a := 6 * ((2 / 3 + s₀.re) / 2) - 3) (by linarith)).subtype
      (fun P : PrimeIdeal => P.val ∉ S)).mul_left 2
    refine h.congr (fun P => ?_)
    simp only [Function.comp_apply, neg_sub]
  have hU : AnalyticOnNhd ℂ (fun s => ∏' P : {P : PrimeIdeal // P.val ∉ S}, motiveFactor η P.val s)
      {s : ℂ | (2 / 3 + s₀.re) / 2 < s.re} := by
    refine tprod_analytic_of_lt_one (ι := {P : PrimeIdeal // P.val ∉ S})
      (fun P s => motiveFactor η P.val s)
      (fun P => 2 * nrm P.val ^ (3 - 6 * ((2 / 3 + s₀.re) / 2))) hr1 {s : ℂ | (2 / 3 + s₀.re) / 2 < s.re}
      (Complex.isOpen_re_gt _) hsum ?_ ?_ ?_
    · intro P
      exact (motiveFactor_analytic η P.val (hS.real P)).mono
        (fun s (hs : (2 / 3 + s₀.re) / 2 < s.re) => (by linarith : (1 / 2 : ℝ) < s.re))
    · intro P s hs
      exact motiveFactor_defect η P.val (hS.real P) (by linarith) (le_of_lt hs)
    · intro P
      have h4 := hS.real P
      have := Real.rpow_le_rpow_of_nonpos (by norm_num : (0 : ℝ) < 4) h4
        (by linarith : 3 - 6 * ((2 / 3 + s₀.re) / 2) ≤ 0)
      linarith
  exact hU s₀ hθs

/-! ## 2. Clause 1′ at every boundary -/

/-- `L` continues `M_S` from `Re s > 2/3` to `Re s > θ`. -/
def MotiveContinuationAt (θ : ℝ) (S : Finset Id) (η : Character) (L : ℂ → ℂ) : Prop :=
  AnalyticOnNhd ℂ L {s : ℂ | θ < s.re} ∧ ∀ s : ℂ, 2 / 3 < s.re → L s = motiveProduct S η s

/-- **Clause 1′ at `θ`.** -/
def MotiveClauseAt (θ : ℝ) (S : Finset Id) : Prop :=
  ∀ η : Character, FiniteFourier.IsPrimitiveOnIdeals η.residue → ∃ L : ℂ → ℂ, MotiveContinuationAt θ S η L ∧
    ∀ s : ℂ, θ < s.re → s.re ≤ 2 / 3 → LFunction η s = 0 → L s ≠ 0

theorem motiveClauseAt_half_iff : MotiveClauseAt (1 / 2) S ↔ MotiveClauseHalf S := Iff.rfl

/-- Clause 1′ is monotone in `θ`. -/
theorem MotiveClauseAt.mono {θ θ' : ℝ} (hθ : θ ≤ θ') (h : MotiveClauseAt θ S) : MotiveClauseAt θ' S := by
  intro η hp
  obtain ⟨L, ⟨hL, hLe⟩, hz⟩ := h η hp
  exact ⟨L, ⟨hL.mono (fun s (hs : θ' < s.re) => (lt_of_le_of_lt hθ hs : θ < s.re)), hLe⟩,
    fun s hs h23 hzero => hz s (lt_of_le_of_lt hθ hs) h23 hzero⟩

/-- **Clause 1′ is proved for `θ ≥ 2/3`:** `L = M_S`, and the band is empty. -/
theorem motiveClauseAt_of_two_thirds_le {θ : ℝ} (hθ : 2 / 3 ≤ θ) (hS : NormFour S) : MotiveClauseAt θ S := by
  intro η _
  refine ⟨motiveProduct S η, ⟨(motiveProduct_analytic hS η).mono
    (fun s (hs : θ < s.re) => (by linarith : (2 / 3 : ℝ) < s.re)), fun _ _ => rfl⟩, ?_⟩
  intro s hs h23
  exact absurd (lt_of_le_of_lt hθ hs) (not_lt.mpr h23)

/-- OpenAI's correction continued through `L`, analytic on `Re s > θ`. -/
theorem probeCorrection_analyticAt {θ : ℝ} (hθ : 1 / 2 ≤ θ) (hS : NormFour S) {η : Character} {L : ℂ → ℂ}
    (hL : MotiveContinuationAt θ S η L) :
    AnalyticOnNhd ℂ (probeCorrection S η L) {s : ℂ | θ < s.re} := by
  intro s hs
  have hs' : (1 / 2 : ℝ) < s.re := lt_of_le_of_lt hθ hs
  exact ((analyticAt_const.mul (hL.1 s hs)).mul (residualProduct_analytic hS η s hs'))

theorem probeCorrection_eqAt (hS : NormFour S) {θ : ℝ} {η : Character} {L : ℂ → ℂ}
    (hL : MotiveContinuationAt θ S η L) {s : ℂ} (hs : 2 / 3 < s.re) :
    probeCorrection S η L s = PrincipalSignalComparison.sourceCorrection η S s := by
  rw [sourceCorrection_factor hS η hs, probeCorrection, hL.2 s hs]

/-! ## 3. The spine at every `θ` -/

/-- **The photon split at `θ` with clause 1′ and OpenAI's own correction in clause 3.** -/
def PhotonSplitMotiveAt (θ c : ℝ) : Prop :=
  θ < beta → ∃ ω σ : ℝ, 0 < ω ∧ ω < beta - θ ∧ 0 < σ ∧
    ∃ Δ : ℝ, ∃ D : SevenEighths.Parameters.HighData Δ, ∃ F : SevenEighths.ProbeFinalAssembly.SourceData D,
      MotiveClauseAt θ F.S ∧
      (∀ η, F.probe η =O[atTop] (fun x : ℝ => x ^ (θ + c + ω))) ∧
      (∀ η, (fun Z => sourcePhotonPrincipal F η Z / sourceNorm F Z -
        signal (η.excludePrimes F.S F.exclusions.prime) (PrincipalSignalComparison.sourceCorrection η F.S) c Z)
          =O[atTop] (fun x : ℝ => x ^ (beta + c - σ))) ∧
      (∀ η, (fun Z => sourceFree F η Z / sourceNorm F Z) =O[atTop] (fun x : ℝ => x ^ (beta + c - σ)))

theorem photonSplitMotiveAt_half_iff {c : ℝ} : PhotonSplitMotiveAt (1 / 2) c ↔ PhotonSplitMotiveHalf c := Iff.rfl

/-- **The split fills the loosened contract at `θ`**, with `H = c_S · L_η · G_S`. -/
theorem uniformCommonProbeMotive_of_splitAt {θ c : ℝ} (hθ0 : 1 / 2 ≤ θ)
    (h : PhotonSplitMotiveAt θ c) : UniformCommonProbeMotive θ c := by
  intro hβ
  obtain ⟨ω, σ, hω, hωβ, hσ, Δ, D, F, hM, hlow, hprin, hfree⟩ := h hβ
  refine ⟨ω, σ, hω, hωβ, hσ, ?_⟩
  intro η hp
  have hS : NormFour F.S := F.exclusions.tail.norm_four
  obtain ⟨L, hL, hLz⟩ := hM η hp
  obtain ⟨hmask, -, hb⟩ := ProbeFinalAssembly.actual_source_analytic F.S F.exclusions η
  have hzero : ∀ s : ℂ, θ < s.re → LFunction η s = 0 → probeCorrection F.S η L s ≠ 0 := by
    intro s hs hz
    rw [probeCorrection_ne_zero_iff hS (lt_of_le_of_lt hθ0 hs)]
    rcases le_or_gt s.re (2 / 3) with h23 | h23
    · exact hLz s hs h23 hz
    · rw [hL.2 s h23]
      exact motiveProduct_ne_zero hS η h23
  refine ⟨η.excludePrimes F.S F.exclusions.prime, probeCorrection F.S η L, F.probe η, hmask,
    probeCorrection_analyticAt hθ0 hS hL, ?_, hzero, hlow η, ?_⟩
  · intro s hs
    rw [probeCorrection_eqAt hS hL (by linarith)]
    exact hb s hs
  · have hsig : signal (η.excludePrimes F.S F.exclusions.prime) (probeCorrection F.S η L) c =
        signal (η.excludePrimes F.S F.exclusions.prime) (PrincipalSignalComparison.sourceCorrection η F.S) c :=
      signal_congr _ (fun s hs => probeCorrection_eqAt hS hL (by rw [hs]; norm_num)) c
    rw [hsig]
    refine ((hprin η).add (hfree η)).congr' ?_ (EventuallyEq.refl _ _)
    filter_upwards [probe_eventually_eq F η] with Z hZ
    rw [hZ, add_div]
    ring

/-- **`β ≤ θ` from the photon split with clause 1′**, for `½ ≤ θ ≤ 41999/48000`. -/
theorem beta_le_of_photonSplitMotiveAt {θ c : ℝ} (hθ0 : 1 / 2 ≤ θ) (hθ : θ ≤ 41999 / 48000)
    (h : PhotonSplitMotiveAt θ c) : beta ≤ θ :=
  beta_le_of_probe_motive hθ0 hθ (uniformCommonProbeMotive_of_splitAt hθ0 h)

theorem zeta_ne_zero_of_photonSplitMotiveAt {θ c : ℝ} (hθ0 : 1 / 2 ≤ θ) (hθ : θ ≤ 41999 / 48000)
    (h : PhotonSplitMotiveAt θ c) (s : ℂ) (hs : θ < s.re) : riemannZeta s ≠ 0 :=
  zeta_ne_zero_of_probe_motive hθ0 hθ (uniformCommonProbeMotive_of_splitAt hθ0 h) s hs

/-! ## 4. Above `2/3`: the probe clauses alone -/

/-- **The three probe clauses at `θ`** (low, photon principal rows against OpenAI's own signal, free rows). -/
def PhotonSplitThreeAt (θ c : ℝ) : Prop :=
  θ < beta → ∃ ω σ : ℝ, 0 < ω ∧ ω < beta - θ ∧ 0 < σ ∧
    ∃ Δ : ℝ, ∃ D : SevenEighths.Parameters.HighData Δ, ∃ F : SevenEighths.ProbeFinalAssembly.SourceData D,
      (∀ η, F.probe η =O[atTop] (fun x : ℝ => x ^ (θ + c + ω))) ∧
      (∀ η, (fun Z => sourcePhotonPrincipal F η Z / sourceNorm F Z -
        signal (η.excludePrimes F.S F.exclusions.prime) (PrincipalSignalComparison.sourceCorrection η F.S) c Z)
          =O[atTop] (fun x : ℝ => x ^ (beta + c - σ))) ∧
      (∀ η, (fun Z => sourceFree F η Z / sourceNorm F Z) =O[atTop] (fun x : ℝ => x ^ (beta + c - σ)))

/-- **For `θ ≥ 2/3`, clause 1 is discharged:** the three probe clauses give the full split. -/
theorem photonSplitMotiveAt_of_three {θ c : ℝ} (h23 : 2 / 3 ≤ θ) (h : PhotonSplitThreeAt θ c) :
    PhotonSplitMotiveAt θ c := by
  intro hβ
  obtain ⟨ω, σ, hω, hωβ, hσ, Δ, D, F, hlow, hprin, hfree⟩ := h hβ
  exact ⟨ω, σ, hω, hωβ, hσ, Δ, D, F,
    motiveClauseAt_of_two_thirds_le h23 F.exclusions.tail.norm_four, hlow, hprin, hfree⟩

/-- **`β ≤ θ` from the three probe clauses alone**, for `2/3 ≤ θ ≤ 41999/48000`. -/
theorem beta_le_of_threeAt {θ c : ℝ} (h23 : 2 / 3 ≤ θ) (hθ : θ ≤ 41999 / 48000) (h : PhotonSplitThreeAt θ c) :
    beta ≤ θ :=
  beta_le_of_photonSplitMotiveAt (by linarith) hθ (photonSplitMotiveAt_of_three h23 h)

theorem zeta_ne_zero_of_threeAt {θ c : ℝ} (h23 : 2 / 3 ≤ θ) (hθ : θ ≤ 41999 / 48000)
    (h : PhotonSplitThreeAt θ c) (s : ℂ) (hs : θ < s.re) : riemannZeta s ≠ 0 :=
  zeta_ne_zero_of_photonSplitMotiveAt (by linarith) hθ (photonSplitMotiveAt_of_three h23 h) s hs

/-! ## 5. `M_S` is a named L-series: `L(ψ_{η,S}, 6s − 3)` -/

/-- **The motive's character on ideals**, completely multiplicative: `ψ(𝔭) = A_𝔭 = conj(angular 𝔭)⁶ η(𝔭)⁶` for
`𝔭 ∉ S`, and `0` on `S`. -/
def motiveChar (S : Finset Id) (η : Character) : Ideal O →*₀ ℂ :=
  CanonicalRowCompletion.primeValueHom (fun I => if h : Prime I ∧ I ∉ S then aph η ⟨I, h.1⟩ else 0)

lemma motiveChar_prime (η : Character) (P : PrimeIdeal) :
    motiveChar S η P.val = if P.val ∈ S then 0 else aph η P := by
  rw [motiveChar, CanonicalRowCompletion.primeValueHom_prime _ _ P.property]
  by_cases h : P.val ∈ S
  · rw [dite_eq_right (fun h' => h'.2 h), ite_eq_left h]
  · rw [dite_eq_left ⟨P.property, h⟩, ite_eq_right h]

lemma motiveChar_norm_le (η : Character) (I : Ideal O) : ‖motiveChar S η I‖ ≤ 1 := by
  apply CanonicalRowCompletion.primeValueHom_norm_le_one
  intro J
  split_ifs with h
  · exact aph_norm_le η _
  · simp

/-- **`M_S(s) = L(ψ_{η,S}, 6s − 3)`**, OpenAI's ideal series `IdealEuler.series`, on `Re s > 2/3`. -/
theorem motiveProduct_eq_series (η : Character) {s : ℂ} (hs : 2 / 3 < s.re) :
    motiveProduct S η s = IdealEuler.series (motiveChar S η) (6 * s - 3) := by
  have hw : 1 < (6 * s - 3).re := by simp; linarith
  rw [IdealEuler.series_euler _ (motiveChar_norm_le η) _ hw]
  have hfac : ∀ P : PrimeIdeal, (1 - IdealEuler.weighted (motiveChar S η) (6 * s - 3) P.val)⁻¹ =
      if P.val ∈ S then 1 else motiveFactor η P s := by
    intro P
    change (1 - motiveChar S η P.val * CubicEisenstein.fullIdealWeight (6 * s - 3) P.val)⁻¹ = _
    rw [motiveChar_prime η P]
    by_cases h : P.val ∈ S
    · rw [ite_eq_left h, ite_eq_left h, zero_mul, sub_zero, inv_one]
    · rw [ite_eq_right h, ite_eq_right h, motiveFactor]
      unfold CubicEisenstein.fullIdealWeight
      rw [ite_eq_right P.property.ne_zero, show -(6 * s - 3) = 3 - 6 * s by ring]
      simp only [nrm, Complex.ofReal_natCast]
  rw [tprod_congr hfac]
  symm
  rw [← tprod_subtype_eq_of_mulSupport_subset (s := {P : PrimeIdeal | P.val ∉ S})]
  · unfold motiveProduct
    exact tprod_congr (fun x => ite_eq_right x.property)
  · intro P hP
    by_contra h
    exact hP (ite_eq_left (not_not.mp h))

end Bridge.MotiveSpine

end

end OAI

#print axioms OAI.Bridge.MotiveSpine.motiveProduct_analytic
#print axioms OAI.Bridge.MotiveSpine.motiveClauseAt_of_two_thirds_le
#print axioms OAI.Bridge.MotiveSpine.beta_le_of_photonSplitMotiveAt
#print axioms OAI.Bridge.MotiveSpine.zeta_ne_zero_of_photonSplitMotiveAt
#print axioms OAI.Bridge.MotiveSpine.beta_le_of_threeAt
#print axioms OAI.Bridge.MotiveSpine.zeta_ne_zero_of_threeAt
#print axioms OAI.Bridge.MotiveSpine.motiveProduct_eq_series
