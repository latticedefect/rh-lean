import OAI.Bridge.LowGramTwoTimeBound
import OAI.NumberTheory.DirichletL.Detector.GramInfiniteEstimate

/-!
# OpenAI's Gram estimate at two times, the full sum (2026-10-23)

OpenAI passes from truncations to the full Gram (`original_energy_nonzero_bound`) by summability of the common
blocks over frequencies (`originalCommonBlock_summable`) and a limit (`sourceTruncation_tendsto`). Here the same at
two times, OpenAI's proofs:

* `originalCommonBlock_twoTime_summable`, `sourceTruncation_twoTime_tendsto`;
* **`original_energy_nonzero_bound_twoTime`**: `‖gaussEnergy_twoTime(col v, col v') − zeroMode_twoTime‖ ≤`
  non-exceptional `K₁ (1+|v|+|v'|)^J (Q/Y) P (Y/(M P))^{−1+δ}` (no `P^{1/6}`) `+` exceptional `K₂ (Q/Y) M^ε P^{1/6}`.

This closes (A1): OpenAI's Gram decomposition and estimate hold for the two-time pairing. What remains of
`photon_time_split` is (A2): the exceptional part, integrated over `(v, v')` against `M(v) conj M(v')`, carried by a
photon family; and (B): the rows' photon share.
-/

namespace OAI

noncomputable section
open scoped Classical SchwartzMap ContDiff Topology

namespace SevenEighths.ProbeGramCommon
open Filter ProbePhysical CanonicalQuadraticSieve CompletedGauss ConcreteTraceCRT RayFourExpansion
open CenteredMomentSupportedCorrelation EisensteinSchwartzPoisson CenteredMomentGaussEnergy
local notation "O" => ActualEisensteinCubic.O
local notation "Id" => Ideal O

lemma originalCommonBlock_twoTime_summable (S : Finset (Ideal O)) (hS : ∀p∈S,p.IsMaximal)
    (σ : RayFourExpansion.RayRing) (C : SupportedIdeal) (W : ℝ→ℂ) (hW : HasCompactSupport W)
    (Y Q : ℝ) (hY : 0<Y) (hQ : 0<Q) (U : SchwartzMap ℝ ℂ) (v v' : ℝ) :
    Summable (fun k : GramFrequency=>originalCommonBlock_twoTime S hS σ C k W hW Y Q hY U v v') := by
  unfold originalCommonBlock_twoTime
  apply summable_sum
  intro I hI
  apply summable_sum
  intro J hJ
  by_cases hij : IsCoprime I.val J.val
  · simp only [hij,ite_true]
    have hs := (actual_correlation_radial_summable (supportedIdealProduct C I) (supportedIdealProduct C J)
      (primaryGenerator C.val) (supported_primaryGenerator_ne_zero _ C.property) U Q hQ).subtype (fun k : O=>k≠0)
    simpa only [Function.comp_def,mul_assoc] using hs.mul_left
      ((lowGramCoefficient (calibrationForSet S hS) σ (supportedIdealProduct C I)*
        lowGramProfile W v ((Ideal.absNorm (supportedIdealProduct C I).val:ℝ)/Y))*
       star (lowGramCoefficient (calibrationForSet S hS) σ (supportedIdealProduct C J)*
        lowGramProfile W v' ((Ideal.absNorm (supportedIdealProduct C J).val:ℝ)/Y)))
  · simpa only [hij,ite_false] using (summable_zero : Summable (fun _ : GramFrequency=>(0:ℂ)))

lemma sourceTruncation_twoTime_tendsto (S : Finset Id) (hS : ∀p∈S,p.IsMaximal) (σ : RayRing)
    (F : Finset SupportedIdeal) (W : ℝ→ℂ) (hW : HasCompactSupport W)
    (Y Q : ℝ) (hY : 0<Y) (hQ : 0<Q) (U : SchwartzMap ℝ ℂ) (v v' : ℝ) :
    Tendsto (fun E : Finset GramFrequency=>sourceTruncation_twoTime S hS σ F E W hW Y Q hY U v v') atTop
      (𝓝 (((Q/Y^3:ℝ):ℂ)*∑C∈F,∑'k : GramFrequency,originalCommonBlock_twoTime S hS σ C k W hW Y Q hY U v v')) := by
  have hs (C : SupportedIdeal) :
      Summable (fun k : GramFrequency=>originalCommonBlock_twoTime S hS σ C k W hW Y Q hY U v v') :=
    originalCommonBlock_twoTime_summable S hS σ C W hW Y Q hY hQ U v v'
  have hh := (summable_sum (s:=F) (fun C hC=>hs C)).hasSum.mul_left ((Q/Y^3:ℝ):ℂ)
  rw [Summable.tsum_finsetSum (fun C hC=>hs C)] at hh
  change Tendsto _ atTop (𝓝 _) at hh
  convert hh using 1
  funext E
  unfold sourceTruncation_twoTime
  rw [←Finset.mul_sum,Finset.sum_comm]

/-- **OpenAI's Gram estimate at two times**: the two-time Gauss energy minus the two-time zero mode is bounded by
the non-exceptional term (no `P^{1/6}`, `(1+|v|+|v'|)^J`) plus OpenAI's exceptional `P^{1/6}` term. -/
theorem original_energy_nonzero_bound_twoTime (δ ε : ℝ) (hδ : 0<δ) (hδ1 : δ<1)
    (hε : 0<ε) (hε1 : ε<1/6) (a b M₀ : ℝ) (ha : 0<a) (hab : a<b) (hM₀ : 0≤M₀)
    (W : ℝ→ℂ) (hcompact : HasCompactSupport W) (hs : Function.support W⊆Set.Icc a b)
    (hW : ContDiff ℝ ∞ W) (hWM : ∀x,‖W x‖≤M₀) :
    ∃(J : ℕ)(H₁ H₂ : Finset (ℕ×ℕ))(K₁ K₂ : ℝ),0<K₁ ∧ 0<K₂ ∧
      ∀(S : Finset Id)(hS : ∀p∈S,p.IsMaximal),fixedBadPrimes⊆S→∀(σ : RayRing)
      (U : SchwartzMap ℝ ℂ)(v v' Y Q : ℝ)(hY : 0<Y),0<Q→
      ‖gaussEnergy_twoTime (lowGaussColumns W hcompact Y hY) (fun I=>primaryGenerator I.val)
        (fun I=>(supported_span_primaryGenerator_iff _).mpr I.property)
        (lowGaussColumn (calibrationForSet S hS) W Y σ v) (lowGaussColumn (calibrationForSet S hS) W Y σ v') U Q-
        lowGramZeroMode_twoTime (calibrationForSet S hS) W hcompact Y hY σ v v' U Q‖≤
        K₁*H₁.sup (schwartzSeminormFamily ℝ ℝ ℂ) U*(1+|v|+|v'|)^J*(Q/Y)*(Y^2/Q)*
          (Y/((Ideal.absNorm (jointFixedModulus S hS):ℝ)*(Y^2/Q)))^(-1+δ)+
        K₂*H₂.sup (schwartzSeminormFamily ℝ ℝ ℂ) U*(Q/Y)*
          (Ideal.absNorm (jointFixedModulus S hS):ℝ)^ε*(Y^2/Q)^(1/6:ℝ) := by
  obtain ⟨J,H₁,H₂,K₁,K₂,hK₁,hK₂,hbound⟩ := original_source_truncation_bound_twoTime δ ε hδ hδ1 hε hε1
    a b M₀ ha hab hM₀ W hcompact hs hW hWM
  refine ⟨J,H₁,H₂,K₁,K₂,hK₁,hK₂,?_⟩
  intro S hS hbad σ U v v' Y Q hY hQ
  rw [original_energy_common_blocks_twoTime S hS σ W hcompact Y Q hY hQ U v v',add_sub_cancel_left]
  exact le_of_tendsto (sourceTruncation_twoTime_tendsto S hS σ _ W hcompact Y Q hY hQ U v v').norm
    (Eventually.of_forall (fun E=>hbound S hS hbad σ _ E U v v' Y Q hY hQ))

end SevenEighths.ProbeGramCommon

end

end OAI

#print axioms OAI.SevenEighths.ProbeGramCommon.original_energy_nonzero_bound_twoTime
