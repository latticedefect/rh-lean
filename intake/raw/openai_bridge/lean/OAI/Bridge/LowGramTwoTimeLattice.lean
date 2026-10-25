import OAI.Bridge.LowGramTwoTime
import OAI.NumberTheory.DirichletL.Detector.GramCanonicalSource
import OAI.NumberTheory.DirichletL.Detector.GramSourceDivisors

/-!
# OpenAI's Möbius/lattice step at two times (2026-10-23)

OpenAI writes each common block of its Gram as a Möbius sum of lattice blocks (`originalCommonBlock_eq_lattice`):
the coprimality `IsCoprime I J` of the two columns is removed by Möbius over the divisors `D`
(`finite_pair_mobius_dilation`), and each lattice block sums OpenAI's joint extension against the **shell profile**
`lowGramProfile W v x · star (lowGramProfile W v y) · Û(T/(xy))` (`shellProfile`). The proofs only use that the
profile vanishes off the window (`shellProfile_zero_left/right`).

Here the same step at two times, OpenAI's proofs, with the shell profile
`shellProfile_twoTime W v v' U T x y = lowGramProfile W v x · star (lowGramProfile W v' y) · Û(T/(xy))`
(`shellProfile_twoTime_self`: at `v' = v` it is OpenAI's). The result:

* **`originalCommonBlock_twoTime_eq_lattice`**: the two-time common block is `Σ_D μ(D) · canonicalLatticeBlock_twoTime`.
* `originalCommonBlock_twoTime_eq_rectangle`: the same with OpenAI's source Möbius weights over the divisor union.

With `LowGramTwoTime.original_energy_common_blocks_twoTime` this gives the two-time Gauss energy as the zero mode plus
`(Q/Y³) Σ_C Σ_k Σ_D μ(D) · canonicalLatticeBlock_twoTime`. The time integral `∫∫ M(v) conj M(v') …` acts only on the
shell profile, through `x^{iv} y^{−iv'}`. That is where OpenAI's indefinite `Û(T/(xy))` becomes the `J₀` kernel.
-/

namespace OAI

noncomputable section
open scoped Classical SchwartzMap

namespace SevenEighths.ProbeGramCommon
open ProbePhysical CanonicalQuadraticSieve CanonicalRowCompletion CompletedGauss RayFourExpansion
open ConcreteTraceCRT CenteredMomentMobiusRegroup UniqueFactorizationMonoid
open CenteredMomentSupportedCorrelation EisensteinSchwartzPoisson
local notation "O" => ActualEisensteinCubic.O
local notation "Id" => Ideal O
local notation "λ₀" => ConcretePrimeRowBridge.goodLambda

/-! ## The two-time shell profile -/

/-- OpenAI's shell profile with the starred factor at `v'`. -/
def shellProfile_twoTime (W : ℝ→ℂ) (v v' : ℝ) (U : SchwartzMap ℝ ℂ) (T x y : ℝ) : ℂ :=
  lowGramProfile W v x*star (lowGramProfile W v' y)*paperRadialFourier U (T/(x*y))

theorem shellProfile_twoTime_self (W : ℝ→ℂ) (v : ℝ) (U : SchwartzMap ℝ ℂ) (T x y : ℝ) :
    shellProfile_twoTime W v v U T x y=shellProfile W v U T x y := rfl

lemma shellProfile_twoTime_zero_left (W : ℝ→ℂ) (v v' : ℝ) (U : SchwartzMap ℝ ℂ) (T x y : ℝ)
    (hx : W x=0) : shellProfile_twoTime W v v' U T x y=0 := by
  simp [shellProfile_twoTime,lowGramProfile,hx]

lemma shellProfile_twoTime_zero_right (W : ℝ→ℂ) (v v' : ℝ) (U : SchwartzMap ℝ ℂ) (T x y : ℝ)
    (hy : W y=0) : shellProfile_twoTime W v v' U T x y=0 := by
  simp [shellProfile_twoTime,lowGramProfile,hy]

lemma shell_lattice_support_twoTime (W : ℝ→ℂ) (hW : HasCompactSupport W) (N : ℝ) (hN : 0<N)
    (U : SchwartzMap ℝ ℂ) (v v' T : ℝ) (n m : O)
    (h : n∉shellLatticeColumns W hW N hN ∨ m∉shellLatticeColumns W hW N hN) :
    shellProfile_twoTime W v v' U T (‖eisEmbedding n‖^2/N) (‖eisEmbedding m‖^2/N)=0 := by
  rcases h with h|h
  · apply shellProfile_twoTime_zero_left
    simpa only [shellLatticeColumns_mem,not_not] using h
  · apply shellProfile_twoTime_zero_right
    simpa only [shellLatticeColumns_mem,not_not] using h

lemma shell_lattice_summable_twoTime (W : ℝ→ℂ) (hW : HasCompactSupport W) (N : ℝ) (hN : 0<N)
    (U : SchwartzMap ℝ ℂ) (v v' T : ℝ) (f : O→O→ℂ) :
    Summable (fun m : O×O=>f m.1 m.2*shellProfile_twoTime W v v' U T (‖eisEmbedding m.1‖^2/N) (‖eisEmbedding m.2‖^2/N)) := by
  apply summable_of_ne_finset_zero (s:=(shellLatticeColumns W hW N hN)×ˢ(shellLatticeColumns W hW N hN))
  intro m hm
  have h : m.1∉shellLatticeColumns W hW N hN ∨ m.2∉shellLatticeColumns W hW N hN := by simpa only [Finset.mem_product,not_and_or] using hm
  rw [shell_lattice_support_twoTime W hW N hN U v v' T m.1 m.2 h,mul_zero]

lemma shell_window_support_twoTime (W : ℝ→ℂ) (hW : HasCompactSupport W) (N : ℝ) (hN : 0<N)
    (U : SchwartzMap ℝ ℂ) (v v' T : ℝ) (I J : SupportedIdeal)
    (h : I∉lowGaussColumns W hW N hN ∨ J∉lowGaussColumns W hW N hN) :
    shellProfile_twoTime W v v' U T ((Ideal.absNorm I.val:ℝ)/N) ((Ideal.absNorm J.val:ℝ)/N)=0 := by
  rcases h with h|h
  · apply shellProfile_twoTime_zero_left
    simpa only [lowGaussColumns_mem,not_not] using h
  · apply shellProfile_twoTime_zero_right
    simpa only [lowGaussColumns_mem,not_not] using h

/-! ## Möbius over the divisors (OpenAI's `original_window_mobius_lattice`) -/

section
variable {ι : Type*} [Fintype ι]

theorem original_window_mobius_lattice_twoTime (S : Finset Id) (hS : ∀p∈S,p.IsMaximal)
    (hbad : fixedBadPrimes⊆S) (σ : RayRing) (C k : O) (hC : λ₀^2∣C-1)
    (u : Oˣ) (a b : ℕ) (r : O) (hr : Supported (Ideal.span {r}))
    (P : ι→Id) [∀i,(P i).IsMaximal] (hg : ∀i,λ₀∉P i) (c : ι→ℕ)
    (W : ℝ→ℂ) (hW : HasCompactSupport W) (N : ℝ) (hN : 0<N)
    (U : SchwartzMap ℝ ℂ) (v v' T : ℝ) :
    (∑I∈lowGaussColumns W hW N hN,∑J∈lowGaussColumns W hW N hN,
      if IsCoprime I.val J.val then
        jointExtension S hS σ C k u a b r hr P hg c (primaryGenerator I.val) (primaryGenerator J.val)*
          shellProfile_twoTime W v v' U T ((Ideal.absNorm I.val:ℝ)/N) ((Ideal.absNorm J.val:ℝ)/N) else 0)=
      ∑D∈divisorPool (lowGaussColumns W hW N hN) Subtype.val,(moebius D:ℂ)*
        ∑'n : O,∑'m : O,
          jointExtension S hS σ C k u a b r hr P hg c (primaryGenerator D*n) (primaryGenerator D*m)*
            shellProfile_twoTime W v v' U T (‖eisEmbedding n‖^2/(N/Ideal.absNorm D))
              (‖eisEmbedding m‖^2/(N/Ideal.absNorm D)) := by
  let F := lowGaussColumns W hW N hN
  let f := fun I J : SupportedIdeal=>jointExtension S hS σ C k u a b r hr P hg c
    (primaryGenerator I.val) (primaryGenerator J.val)*
      shellProfile_twoTime W v v' U T ((Ideal.absNorm I.val:ℝ)/N) ((Ideal.absNorm J.val:ℝ)/N)
  have hf : ∀I J,I∉F ∨ J∉F→f I J=0 := by
    intro I J h
    dsimp [f]
    rw [shell_window_support_twoTime W hW N hN U v v' T I J h,mul_zero]
  change (∑I∈F,∑J∈F,if IsCoprime I.val J.val then f I J else 0)=_
  rw [finite_pair_mobius_dilation F F f hf]
  apply Finset.sum_congr rfl
  intro D hD
  congr 1
  let D₀ := poolDivisor F D
  have hd : D₀.val=D := poolDivisor_val F D hD
  have hdp : λ₀^2∣primaryGenerator D₀.val-1 :=
    (primaryGenerator_spec _ (supported_primaryGenerator_ne_zero _ D₀.property)).2
  have he := jointExtension_ideal_lattice S hS hbad σ C k (primaryGenerator D₀.val)
    (primary_product C _ hC hdp) u a b r hr P hg c
    (fun n m=>shellProfile_twoTime W v v' U T (‖eisEmbedding n‖^2/(N/Ideal.absNorm D₀.val))
      (‖eisEmbedding m‖^2/(N/Ideal.absNorm D₀.val)))
  dsimp only [f]
  simp only [supported_dilation_generator,shell_dilated_column]
  convert he using 1
  rw [hd]

theorem original_common_window_source_twoTime (S : Finset Id) (hS : ∀p∈S,p.IsMaximal)
    (hbad : fixedBadPrimes⊆S) (σ : RayRing) (C : SupportedIdeal) (k : O)
    (u : Oˣ) (a b : ℕ) (r : O) (hr : Supported (Ideal.span {r}))
    (hpr : λ₀^2∣r-1) (hk : k=u.val*λ₀^a*(2:O)^b*r)
    (P : ι→Id) [∀i,(P i).IsMaximal] (hg : ∀i,λ₀∉P i) (c : ι→ℕ)
    (hc : ∀i,1≤c i) (hcop : Pairwise (Function.onFun IsCoprime P)) (he : C.val=∏i,P i^c i)
    [Fintype (O⧸∏i,P i^c i)] [∀i,Fintype (O⧸P i^c i)]
    (W : ℝ→ℂ) (hW : HasCompactSupport W) (Y Q : ℝ) (hY : 0<Y) (hQ : 0<Q)
    (U : SchwartzMap ℝ ℂ) (v v' : ℝ) :
    let N:=commonResidualScale C Y
    let hN:=commonResidualScale_pos C Y hY
    let F:=lowGaussColumns W hW N hN
    (∑I∈F,∑J∈F,if IsCoprime I.val J.val then
      (lowGramCoefficient (calibrationForSet S hS) σ (supportedIdealProduct C I)*
        lowGramProfile W v ((Ideal.absNorm (supportedIdealProduct C I).val:ℝ)/Y))*
      star (lowGramCoefficient (calibrationForSet S hS) σ (supportedIdealProduct C J)*
        lowGramProfile W v' ((Ideal.absNorm (supportedIdealProduct C J).val:ℝ)/Y))*
      actualCorrelation (primaryGenerator (supportedIdealProduct C I).val)
        (primaryGenerator (supportedIdealProduct C J).val)
        ((supported_span_primaryGenerator_iff _).mpr (supportedIdealProduct C I).property)
        ((supported_span_primaryGenerator_iff _).mpr (supportedIdealProduct C J).property)
        (primaryGenerator C.val*k)*
      paperRadialFourier U (Q*‖eisEmbedding (primaryGenerator C.val*k)‖^2/
        ‖eisEmbedding (primaryGenerator (supportedIdealProduct C I).val*primaryGenerator (supportedIdealProduct C J).val)‖^2)
      else 0)=
      ∑D∈divisorPool F Subtype.val,(moebius D:ℂ)*∑'n : O,∑'m : O,
        jointExtension S hS σ (primaryGenerator C.val) k u a b r hr P hg c (primaryGenerator D*n) (primaryGenerator D*m)*
          shellProfile_twoTime W v v' U (frequencyScale C k Y Q) (‖eisEmbedding n‖^2/(N/Ideal.absNorm D))
            (‖eisEmbedding m‖^2/(N/Ideal.absNorm D)) := by
  dsimp only
  have hpc : λ₀^2∣primaryGenerator C.val-1 :=
    (primaryGenerator_spec _ (supported_primaryGenerator_ne_zero _ C.property)).2
  rw [←original_window_mobius_lattice_twoTime S hS hbad σ (primaryGenerator C.val) k hpc
    u a b r hr P hg c W hW (commonResidualScale C Y) (commonResidualScale_pos C Y hY)
    U v v' (frequencyScale C k Y Q)]
  apply Finset.sum_congr rfl
  intro I hI
  apply Finset.sum_congr rfl
  intro J hJ
  split_ifs with hIJ
  · have hni : Supported (Ideal.span {primaryGenerator I.val}) := (supported_span_primaryGenerator_iff _).mpr I.property
    have hnj : Supported (Ideal.span {primaryGenerator J.val}) := (supported_span_primaryGenerator_iff _).mpr J.property
    have hpi : λ₀^2∣primaryGenerator I.val-1 := (primaryGenerator_spec _ (supported_primaryGenerator_ne_zero _ I.property)).2
    have hpj : λ₀^2∣primaryGenerator J.val-1 := (primaryGenerator_spec _ (supported_primaryGenerator_ne_zero _ J.property)).2
    have hij : IsCoprime (primaryGenerator I.val) (primaryGenerator J.val) := by
      apply (Ideal.isCoprime_span_singleton_iff _ _).mp
      simpa only [(primaryGenerator_spec _ (supported_primaryGenerator_ne_zero _ I.property)).1,
        (primaryGenerator_spec _ (supported_primaryGenerator_ne_zero _ J.property)).1] using hIJ
    have hf : Ideal.span {primaryGenerator C.val}=∏i,P i^c i := by
      rw [(primaryGenerator_spec _ (supported_primaryGenerator_ne_zero _ C.property)).1,he]
    rw [jointExtension_source S hS σ (primaryGenerator C.val) k
      ((supported_span_primaryGenerator_iff _).mpr C.property) u a b r hr hpr hk P hg c hc hcop hf
      _ _ hni hnj hpi hpj hij]
    rw [lowGramCoefficient_eq_primary S hS hbad σ,lowGramCoefficient_eq_primary S hS hbad σ,
      common_kernel_scale C I J k Y Q hY hQ,common_column_ratio,common_column_ratio]
    simp only [supported_dilation_generator,shellProfile_twoTime,star_mul]
    ring
  · rfl

end

/-! ## The two-time lattice block -/

/-- OpenAI's lattice block with the two-time shell profile. -/
def canonicalLatticeBlock_twoTime (S : Finset Id) (hS : ∀p∈S,p.IsMaximal) (σ : RayRing)
    (C : SupportedIdeal) (k : GramFrequency) (d : O) (W : ℝ→ℂ) (U : SchwartzMap ℝ ℂ)
    (v v' T N : ℝ) : ℂ :=
  ∑'m : O×O,canonicalJoint S hS σ C k (d*m.1) (d*m.2)*
    shellProfile_twoTime W v v' U T (‖eisEmbedding m.1‖^2/N) (‖eisEmbedding m.2‖^2/N)

/-- **The two-time common block is `Σ_D μ(D) · canonicalLatticeBlock_twoTime`** (OpenAI's Möbius/lattice step). -/
theorem originalCommonBlock_twoTime_eq_lattice (S : Finset Id) (hS : ∀p∈S,p.IsMaximal)
    (hbad : fixedBadPrimes⊆S) (σ : RayRing) (C : SupportedIdeal) (k : GramFrequency)
    (W : ℝ→ℂ) (hW : HasCompactSupport W) (Y Q : ℝ) (hY : 0<Y) (hQ : 0<Q)
    (U : SchwartzMap ℝ ℂ) (v v' : ℝ) :
    originalCommonBlock_twoTime S hS σ C k W hW Y Q hY U v v'=
      ∑D∈divisorPool (lowGaussColumns W hW (commonResidualScale C Y) (commonResidualScale_pos C Y hY)) Subtype.val,
        (moebius D:ℂ)*canonicalLatticeBlock_twoTime S hS σ C k (primaryGenerator D) W U v v'
          (frequencyScale C k.val Y Q) (commonResidualScale C Y/Ideal.absNorm D) := by
  have hh := original_common_window_source_twoTime S hS hbad σ C k.val
    (gramNumeratorData k).unit (gramNumeratorData k).lambdaExponent (gramNumeratorData k).twoExponent
    (gramNumeratorData k).good (gramNumeratorData k).supported (gramNumeratorData k).primary
    (gramNumeratorData k).factor (gramPrime C) (gramPrime_good C) (gramExponent C)
    (gramExponent_pos C) (gramPrime_coprime C) (gramPrime_product C) W hW Y Q hY hQ U v v'
  change originalCommonBlock_twoTime S hS σ C k W hW Y Q hY U v v'=_ at hh
  rw [hh]
  apply Finset.sum_congr rfl
  intro D hD
  congr 1
  have hD0 := (divisorPool_supported _ D hD).1
  have hN : 0<commonResidualScale C Y/(Ideal.absNorm D:ℝ) :=
    div_pos (commonResidualScale_pos C Y hY) (by exact_mod_cast Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hD0))
  exact (shell_lattice_summable_twoTime W hW _ hN U v v' (frequencyScale C k.val Y Q)
    (fun n m=>canonicalJoint S hS σ C k (primaryGenerator D*n) (primaryGenerator D*m))).tsum_prod.symm

theorem originalCommonBlock_twoTime_eq_rectangle (S : Finset Id) (hS : ∀p∈S,p.IsMaximal)
    (hbad : fixedBadPrimes⊆S) (σ : RayRing) (F : Finset SupportedIdeal) (C : SupportedIdeal) (hC : C∈F)
    (k : GramFrequency) (W : ℝ→ℂ) (hW : HasCompactSupport W) (Y Q : ℝ) (hY : 0<Y) (hQ : 0<Q)
    (U : SchwartzMap ℝ ℂ) (v v' : ℝ) :
    originalCommonBlock_twoTime S hS σ C k W hW Y Q hY U v v'=
      ∑D∈sourceDivisorUnion F W hW Y hY,sourceMobiusWeight W hW Y hY C D*
        canonicalLatticeBlock_twoTime S hS σ C k (primaryGenerator D.val) W U v v'
          ((Ideal.absNorm (Ideal.span {k.val}):ℝ)/((Y^2/Q)/gramIdealNorm C))
          (Y/(gramIdealNorm C*gramIdealNorm D)) := by
  rw [sourceMobiusWeight_rectangle F W hW Y hY C hC]
  rw [originalCommonBlock_twoTime_eq_lattice S hS hbad σ C k W hW Y Q hY hQ U v v']
  rw [←sourceDivisors_sum W hW Y hY C]
  apply Finset.sum_congr rfl
  intro D hD
  congr 1
  rw [frequencyScale_ratio]
  congr 1
  simp only [commonResidualScale,gramIdealNorm,div_div]

end SevenEighths.ProbeGramCommon

end

end OAI

#print axioms OAI.SevenEighths.ProbeGramCommon.originalCommonBlock_twoTime_eq_lattice
#print axioms OAI.SevenEighths.ProbeGramCommon.originalCommonBlock_twoTime_eq_rectangle
