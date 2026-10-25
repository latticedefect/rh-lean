import OAI.Bridge.LowGramTwoTimeLattice
import OAI.NumberTheory.DirichletL.Detector.GramSourceBlock

/-!
# OpenAI's joint Schwartz profile at two times, with its seminorm bound (2026-10-23)

OpenAI's non-exceptional Gram estimate (`literal_nonexceptional_source`) is a generic lattice-block bound
(`literal_nonexceptional_block`, for any joint Schwartz function with annular support) applied to the joint profile
`jointProfile W U v T` (`ProbeGramJointConstruction`), whose physical points are the shell profile. The `(1+|v|)^J` is
its seminorm bound `jointProfile_uniform_degree`. The profile factors (`jointProfile_factorization`) as
`amplitude(z) · e^{iv(log q₁ − log q₂)} · F̂U(√T · rootScale z)`.

At two times the phase is `q₁^{iv} q₂^{−iv'}`, which splits exactly (`norm_power_pair_twoTime`):
`e^{i(v log q₁ − v' log q₂)} = e^{iν(log q₁ − log q₂)} · e^{i(τ/2)(log q₁ + log q₂)}`, `ν = (v+v')/2`, `τ = v − v'`.
The first factor is OpenAI's phase at frequency `ν`; the second is folded into the amplitude
(`amplitude_twoTime`). OpenAI's generic seminorm theorem (`compact_fourier_profile_finite`) then applies verbatim, and
the twisted amplitude costs `(1+|τ|)^n` (`amplitudeControl_twist`, OpenAI's `mul_derivative_bound` and
`phase_derivative_bound`).

* `jointProfile_twoTime` (Schwartz), `jointProfile_twoTime_self` (`v' = v` is OpenAI's),
  `jointProfile_twoTime_factorization`, `jointProfile_twoTime_annularSupport`,
  `jointProfile_twoTime_physicalPoint` (= `shellProfile_twoTime` on the lattice);
* **`jointProfile_twoTime_uniform_degree`**: `sourceControl H ≤ C · sup U · (1+|v|+|v'|)^{2n} / (1+T)^B`.
-/

namespace OAI

noncomputable section
open Filter Set
open scoped Classical SchwartzMap ContDiff Topology BigOperators

namespace ProbeGramJointConstruction
open ProbeGramLatticeDecay EisensteinSchwartzPoisson

/-- `log₁ + log₂` (OpenAI's `rootScale` is `exp(−(log₁ + log₂)/2)`). -/
def sumLog (a b : ℝ) (ha : 0<a) (z : Joint) : ℝ := log1 a b ha z + log2 a b ha z

lemma sumLog_smooth (a b : ℝ) (ha : 0<a) : ContDiff ℝ ∞ (sumLog a b ha) :=
  (log1_smooth a b ha).add (log2_smooth a b ha)

/-- OpenAI's amplitude twisted by `e^{i(τ/2)(log q₁ + log q₂)}`. -/
def amplitude_twoTime (W : ℝ→ℂ) (a b : ℝ) (ha : 0<a) (τ : ℝ) (z : Joint) : ℂ :=
  amplitude W a b ha z * FourierBridge.logPhase ((τ/2)/(2*Real.pi)) (sumLog a b ha z)

lemma amplitude_twoTime_smooth (W : ℝ→ℂ) (hW : ContDiff ℝ ∞ W) (a b : ℝ) (ha : 0<a) (τ : ℝ) :
    ContDiff ℝ ∞ (amplitude_twoTime W a b ha τ) :=
  (amplitude_smooth W hW a b ha).mul
    ((JointLogSeparation.logPhase_temperate _).1.comp (sumLog_smooth a b ha))

lemma amplitude_twoTime_hasCompactSupport (W : ℝ→ℂ) (a b : ℝ) (ha : 0<a) (hab : a<b)
    (hs : Function.support W⊆Icc a b) (τ : ℝ) : HasCompactSupport (amplitude_twoTime W a b ha τ) :=
  (amplitude_hasCompactSupport W a b ha hab hs).mul_right

lemma tsupport_amplitude_twoTime_subset (W : ℝ→ℂ) (a b : ℝ) (ha : 0<a) (hab : a<b)
    (hs : Function.support W⊆Icc a b) (τ : ℝ) :
    tsupport (amplitude_twoTime W a b ha τ)⊆sourceCompact b :=
  tsupport_mul_subset_left.trans (tsupport_amplitude_subset W a b ha hab hs)

def amplitudeSchwartz_twoTime (W : ℝ→ℂ) (a b : ℝ) (ha : 0<a) (hab : a<b)
    (hs : Function.support W⊆Icc a b) (hW : ContDiff ℝ ∞ W) (τ : ℝ) : 𝓢(Joint,ℂ) :=
  (amplitude_twoTime_hasCompactSupport W a b ha hab hs τ).toSchwartzMap (amplitude_twoTime_smooth W hW a b ha τ)

@[simp] lemma amplitudeSchwartz_twoTime_apply (W : ℝ→ℂ) (a b : ℝ) (ha : 0<a) (hab : a<b)
    (hs : Function.support W⊆Icc a b) (hW : ContDiff ℝ ∞ W) (τ : ℝ) (z : Joint) :
    amplitudeSchwartz_twoTime W a b ha hab hs hW τ z=amplitude_twoTime W a b ha τ z := rfl

/-- OpenAI's raw profile with the starred factor at `v'`. -/
def rawProfile_twoTime (W : ℝ→ℂ) (U : 𝓢(ℝ,ℂ)) (v v' T : ℝ) (z : Joint) : ℂ :=
  (W (q1 z)*(q1 z:ℂ)^(-1+(v:ℂ)*Complex.I))*
    star (W (q2 z)*(q2 z:ℂ)^(-1+(v':ℂ)*Complex.I))*
    paperRadialFourier U (T/(q1 z*q2 z))

theorem rawProfile_twoTime_self (W : ℝ→ℂ) (U : 𝓢(ℝ,ℂ)) (v T : ℝ) :
    rawProfile_twoTime W U v v T=rawProfile W U v T := rfl

lemma rawProfile_twoTime_zero_left (W : ℝ→ℂ) (U : 𝓢(ℝ,ℂ)) (v v' T : ℝ) (z : Joint)
    (hz : W (q1 z)=0) : rawProfile_twoTime W U v v' T z=0 := by simp [rawProfile_twoTime,hz]
lemma rawProfile_twoTime_zero_right (W : ℝ→ℂ) (U : 𝓢(ℝ,ℂ)) (v v' T : ℝ) (z : Joint)
    (hz : W (q2 z)=0) : rawProfile_twoTime W U v v' T z=0 := by simp [rawProfile_twoTime,hz]

/-- **The two-time phase splits** into OpenAI's phase at `ν = (v+v')/2` and the twist at `τ/2 = (v−v')/2`. -/
lemma norm_power_pair_twoTime (v v' x y : ℝ) (hx : 0<x) (hy : 0<y) :
    (x:ℂ)^(-1+(v:ℂ)*Complex.I)*star ((y:ℂ)^(-1+(v':ℂ)*Complex.I)) =
      Complex.exp (-((Real.log x+Real.log y):ℂ))*
        FourierBridge.logPhase (((v+v')/2)/(2*Real.pi)) (Real.log x-Real.log y)*
        FourierBridge.logPhase (((v-v')/2)/(2*Real.pi)) (Real.log x+Real.log y) := by
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne'),
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hy.ne')]
  rw [←Complex.ofReal_log hx.le,←Complex.ofReal_log hy.le]
  simp only [Complex.star_def,←Complex.exp_conj,map_mul,map_add,map_neg,map_one,
    Complex.conj_ofReal,Complex.conj_I]
  unfold FourierBridge.logPhase
  rw [←Complex.exp_add,←Complex.exp_add,←Complex.exp_add]
  congr 1
  push_cast
  have hpi : (Real.pi:ℂ)≠0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp
  ring

/-- On the support the two-time raw profile is the twisted amplitude, OpenAI's phase at `ν`, and OpenAI's kernel. -/
theorem rawProfile_twoTime_eq_patched (W : ℝ→ℂ) (U : 𝓢(ℝ,ℂ))
    (a b : ℝ) (ha : 0<a) (hs : Function.support W⊆Icc a b)
    (v v' T : ℝ) (hT : 0≤T) (z : Joint) :
    rawProfile_twoTime W U v v' T z=
      amplitude_twoTime W a b ha (v-v') z * FourierBridge.logPhase (((v+v')/2)/(2*Real.pi)) (phase a b ha z) *
        paperFourierRayCLM U (Real.sqrt T*rootScale a b ha z) := by
  by_cases h1 : W (q1 z)=0
  · rw [rawProfile_twoTime_zero_left W U v v' T z h1]
    simp [amplitude_twoTime,amplitude,h1]
  by_cases h2 : W (q2 z)=0
  · rw [rawProfile_twoTime_zero_right W U v v' T z h2]
    simp [amplitude_twoTime,amplitude,h2]
  have hx := ha.trans_le (hs h1).1
  have hy := ha.trans_le (hs h2).1
  have hl1 : log1 a b ha z=Real.log (q1 z) := CompletedHeight.patchedLog_eq_log a b ha _ (hs h1)
  have hl2 : log2 a b ha z=Real.log (q2 z) := CompletedHeight.patchedLog_eq_log a b ha _ (hs h2)
  have hker : paperRadialFourier U (T/(q1 z*q2 z)) =
      paperFourierRayCLM U (Real.sqrt T*rootScale a b ha z) := by
    rw [paperRadialFourier_eq_ray]
    change paperFourierRayCLM U (Real.sqrt (T/(q1 z*q2 z))) = _
    rw [sqrt_reciprocal_product T _ _ hT hx hy]
    simp only [rootScale,hl1,hl2]
  unfold rawProfile_twoTime amplitude_twoTime amplitude phase sumLog
  rw [hker,hl1,hl2]
  simp only [star_mul]
  calc
    _ = (W (q1 z)*star (W (q2 z)))*
        ((q1 z:ℂ)^(-1+(v:ℂ)*Complex.I)*star ((q2 z:ℂ)^(-1+(v':ℂ)*Complex.I)))*
        paperFourierRayCLM U (Real.sqrt T*rootScale a b ha z) := by ring
    _ = _ := by
      rw [norm_power_pair_twoTime v v' _ _ hx hy]
      ring

lemma rawProfile_twoTime_smooth (W : ℝ→ℂ) (U : 𝓢(ℝ,ℂ))
    (a b : ℝ) (ha : 0<a) (hs : Function.support W⊆Icc a b) (hW : ContDiff ℝ ∞ W)
    (v v' T : ℝ) (hT : 0≤T) : ContDiff ℝ ∞ (rawProfile_twoTime W U v v' T) := by
  have he : rawProfile_twoTime W U v v' T=fun z =>
      amplitude_twoTime W a b ha (v-v') z * FourierBridge.logPhase (((v+v')/2)/(2*Real.pi)) (phase a b ha z) *
        paperFourierRayCLM U (Real.sqrt T*rootScale a b ha z) :=
    funext (rawProfile_twoTime_eq_patched W U a b ha hs v v' T hT)
  rw [he]
  have hp : ContDiff ℝ ∞ (fun z => FourierBridge.logPhase (((v+v')/2)/(2*Real.pi)) (phase a b ha z)) :=
    (JointLogSeparation.logPhase_temperate _).1.comp (phase_smooth a b ha)
  exact ((amplitude_twoTime_smooth W hW a b ha _).mul hp).mul
    (((paperFourierRayCLM U).smooth (⊤ : ℕ∞)).comp (contDiff_const.mul (rootScale_smooth a b ha)))

lemma support_rawProfile_twoTime (W : ℝ→ℂ) (U : 𝓢(ℝ,ℂ))
    (a b : ℝ) (hs : Function.support W⊆Icc a b) (v v' T : ℝ) :
    Function.support (rawProfile_twoTime W U v v' T)⊆{z | a≤q1 z ∧ q1 z≤b ∧ a≤q2 z ∧ q2 z≤b} := by
  intro z hz
  have h1 : W (q1 z)≠0 := fun h => hz (rawProfile_twoTime_zero_left W U v v' T z h)
  have h2 : W (q2 z)≠0 := fun h => hz (rawProfile_twoTime_zero_right W U v v' T z h)
  exact ⟨(hs h1).1,(hs h1).2,(hs h2).1,(hs h2).2⟩

lemma rawProfile_twoTime_hasCompactSupport (W : ℝ→ℂ) (U : 𝓢(ℝ,ℂ))
    (a b : ℝ) (ha : 0<a) (hab : a<b) (hs : Function.support W⊆Icc a b) (v v' T : ℝ) :
    HasCompactSupport (rawProfile_twoTime W U v v' T) :=
  HasCompactSupport.of_support_subset_isCompact (sourceCompact_isCompact b)
    ((support_rawProfile_twoTime W U a b hs v v' T).trans (annulus_subset_sourceCompact a b ha hab))

/-- **OpenAI's joint Schwartz profile at two times.** -/
def jointProfile_twoTime (W : ℝ→ℂ) (U : 𝓢(ℝ,ℂ)) (a b : ℝ) (ha : 0<a) (hab : a<b)
    (hs : Function.support W⊆Icc a b) (hW : ContDiff ℝ ∞ W)
    (v v' T : ℝ) (hT : 0≤T) : 𝓢(Joint,ℂ) :=
  (rawProfile_twoTime_hasCompactSupport W U a b ha hab hs v v' T).toSchwartzMap
    (rawProfile_twoTime_smooth W U a b ha hs hW v v' T hT)

@[simp] theorem jointProfile_twoTime_apply (W : ℝ→ℂ) (U : 𝓢(ℝ,ℂ)) (a b : ℝ) (ha : 0<a) (hab : a<b)
    (hs : Function.support W⊆Icc a b) (hW : ContDiff ℝ ∞ W)
    (v v' T : ℝ) (hT : 0≤T) (z : Joint) :
    jointProfile_twoTime W U a b ha hab hs hW v v' T hT z=rawProfile_twoTime W U v v' T z := rfl

theorem jointProfile_twoTime_self (W : ℝ→ℂ) (U : 𝓢(ℝ,ℂ)) (a b : ℝ) (ha : 0<a) (hab : a<b)
    (hs : Function.support W⊆Icc a b) (hW : ContDiff ℝ ∞ W) (v T : ℝ) (hT : 0≤T) :
    jointProfile_twoTime W U a b ha hab hs hW v v T hT=jointProfile W U a b ha hab hs hW v T hT := by
  ext z; rfl

theorem jointProfile_twoTime_factorization (W : ℝ→ℂ) (U : 𝓢(ℝ,ℂ))
    (a b : ℝ) (ha : 0<a) (hab : a<b)
    (hs : Function.support W⊆Icc a b) (hW : ContDiff ℝ ∞ W)
    (v v' T : ℝ) (hT : 0≤T) (z : Joint) :
    jointProfile_twoTime W U a b ha hab hs hW v v' T hT z=
      amplitudeSchwartz_twoTime W a b ha hab hs hW (v-v') z *
        FourierBridge.logPhase (((v+v')/2)/(2*Real.pi)) (phase a b ha z) *
        paperFourierRayCLM U (Real.sqrt T*rootScale a b ha z) :=
  rawProfile_twoTime_eq_patched W U a b ha hs v v' T hT z

theorem jointProfile_twoTime_annularSupport (W : ℝ→ℂ) (U : 𝓢(ℝ,ℂ))
    (a b : ℝ) (ha : 0<a) (hab : a<b)
    (hs : Function.support W⊆Icc a b) (hW : ContDiff ℝ ∞ W)
    (v v' T : ℝ) (hT : 0≤T) :
    ProbeGramAnnularLattice.AnnularSupport a b (jointProfile_twoTime W U a b ha hab hs hW v v' T hT) :=
  support_rawProfile_twoTime W U a b hs v v' T

end ProbeGramJointConstruction

/-! ## The seminorm bound -/

namespace ProbeGramJointProfile
open ProbeGramLatticeDecay EisensteinSchwartzPoisson FourierBridge ProbeGramJointConstruction

/-- **A phase twist costs `(1+|τ|)^n`** on amplitudes supported in a fixed compact set (OpenAI's derivative tools). -/
theorem amplitudeControl_twist {K : Set Joint} (hK : IsCompact K) {ψ : Joint → ℝ} (hψ : ContDiff ℝ ∞ ψ) (n : ℕ) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ (A A' : 𝓢(Joint, ℂ)), tsupport (A : Joint → ℂ) ⊆ K → ∀ τ : ℝ,
      (∀ x, A' x = A x * logPhase (τ/(2*Real.pi)) (ψ x)) →
      amplitudeControl n A' ≤ 2^n*amplitudeControl n A*((n.factorial : ℝ)*D^n*(1+|τ|)^n) := by
  obtain ⟨D, hD, hb⟩ := compact_derivatives hK hψ n
  refine ⟨D, hD, ?_⟩
  intro A A' hA τ hA'
  have hp : ContDiff ℝ ∞ (fun y => logPhase (τ/(2*Real.pi)) (ψ y)) :=
    (JointLogSeparation.logPhase_temperate _).1.comp hψ
  have hfun : (A' : Joint → ℂ) = fun x => A x * logPhase (τ/(2*Real.pi)) (ψ x) := funext hA'
  have hAn := amplitudeControl_nonneg n A
  have hbound : 0 ≤ 2^n*amplitudeControl n A*((n.factorial : ℝ)*D^n*(1+|τ|)^n) := by positivity
  apply Seminorm.finset_sup_apply_le hbound
  intro ki hki
  have hk : ki.1 = 0 := by have := (Finset.mem_Iic.mp hki).1; omega
  have hi : ki.2 ≤ n := (Finset.mem_Iic.mp hki).2
  obtain ⟨k, i⟩ := ki
  simp only at hk hi
  subst hk
  apply SchwartzMap.seminorm_le_bound ℝ 0 i A' hbound
  intro x
  simp only [pow_zero, one_mul]
  by_cases hx : x ∈ K
  · rw [hfun]
    calc
      _ ≤ 2^i*amplitudeControl n A*((n.factorial : ℝ)*D^n*(1+|τ|)^n) :=
        mul_derivative_bound i (A.smooth ⊤) hp x hAn (by positivity)
          (fun j hj => amplitude_derivative_bound n j (hj.trans hi) A x)
          (fun j hj => phase_derivative_bound hψ hD n j (hj.trans hi) x (fun l hl => hb l hl x hx) τ)
      _ ≤ _ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hi) hAn) (by positivity)
  · have hFs : tsupport (A' : Joint → ℂ) ⊆ K := by
      rw [hfun]; exact tsupport_mul_subset_left.trans hA
    have hz : iteratedFDeriv ℝ i (A' : Joint → ℂ) x = 0 := by
      apply Function.notMem_support.mp
      intro hx'
      exact hx (hFs ((support_iteratedFDeriv_subset i) hx'))
    rw [hz, norm_zero]
    exact hbound

/-- **The two-time joint profile's seminorm bound**: `(1+|v|+|v'|)^{2n}` in place of OpenAI's `(1+|v|)^n`. -/
theorem jointProfile_twoTime_uniform_degree (a b : ℝ) (ha : 0 < a) (hab : a < b)
    (B : ℕ) (H : Finset (ℕ × ℕ)) :
    ∃ (J : ℕ) (S : Finset (ℕ × ℕ)),
      ∀ (W : ℝ → ℂ) (hs : Function.support W ⊆ Icc a b) (hW : ContDiff ℝ ∞ W),
      ∃ C : ℝ, 0 < C ∧ ∀ (U : 𝓢(ℝ, ℂ)) (v v' T : ℝ) (hT : 0 ≤ T),
        sourceControl H (jointProfile_twoTime W U a b ha hab hs hW v v' T hT) ≤
          C*S.sup (schwartzSeminormFamily ℝ ℝ ℂ) U*(1+|v|+|v'|)^J/(1+T)^B := by
  obtain ⟨S, C, hC, hb⟩ := compact_fourier_profile_finite
    (sourceCompact_isCompact b) (phase_smooth a b ha) (rootScale_smooth a b ha)
    (fun z _ => rootScale_pos a b ha z) B H
  set n := heightOrder H
  obtain ⟨D, hD, htw⟩ := amplitudeControl_twist (sourceCompact_isCompact b) (sumLog_smooth a b ha) n
  refine ⟨2*n, S, ?_⟩
  intro W hs hW
  let A := amplitudeSchwartz W a b ha hab hs hW
  let Am := amplitudeControl n A
  have hAm : 0 ≤ Am := amplitudeControl_nonneg _ _
  refine ⟨C*(2^n*(1+Am)*((n.factorial : ℝ)*D^n)), by positivity, ?_⟩
  intro U v v' T hT
  have hU : 0 ≤ S.sup (schwartzSeminormFamily ℝ ℝ ℂ) U := apply_nonneg _ _
  have h1 := hb (amplitudeSchwartz_twoTime W a b ha hab hs hW (v-v'))
    (tsupport_amplitude_twoTime_subset W a b ha hab hs (v-v')) U ((v+v')/2) T hT
    (jointProfile_twoTime W U a b ha hab hs hW v v' T hT)
    (jointProfile_twoTime_factorization W U a b ha hab hs hW v v' T hT)
  have h2 := htw A (amplitudeSchwartz_twoTime W a b ha hab hs hW (v-v'))
    (tsupport_amplitude_subset W a b ha hab hs) ((v-v')/2) (fun x => by
      simp only [amplitudeSchwartz_twoTime_apply, amplitude_twoTime, amplitudeSchwartz_apply, A])
  have hν : (1+|(v+v')/2|)^n ≤ (1+|v|+|v'|)^n := by
    apply pow_le_pow_left₀ (by positivity)
    have : |(v+v')/2| ≤ |v|+|v'| := by
      rw [abs_div, abs_two]; linarith [abs_add_le v v', abs_nonneg v, abs_nonneg v']
    linarith
  have hτ : (1+|(v-v')/2|)^n ≤ (1+|v|+|v'|)^n := by
    apply pow_le_pow_left₀ (by positivity)
    have : |(v-v')/2| ≤ |v|+|v'| := by
      rw [abs_div, abs_two]; linarith [abs_sub v v', abs_nonneg v, abs_nonneg v']
    linarith
  have hT0 : 0 < (1+T)^B := by positivity
  calc
    _ ≤ C*amplitudeControl n (amplitudeSchwartz_twoTime W a b ha hab hs hW (v-v'))*
        S.sup (schwartzSeminormFamily ℝ ℝ ℂ) U*(1+|(v+v')/2|)^n/(1+T)^B := h1
    _ ≤ C*(2^n*Am*((n.factorial : ℝ)*D^n*(1+|v|+|v'|)^n))*
        S.sup (schwartzSeminormFamily ℝ ℝ ℂ) U*(1+|v|+|v'|)^n/(1+T)^B := by
      apply div_le_div_of_nonneg_right _ hT0.le
      apply mul_le_mul _ hν (by positivity) (by positivity)
      apply mul_le_mul_of_nonneg_right _ hU
      apply mul_le_mul_of_nonneg_left _ hC.le
      refine h2.trans ?_
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact mul_le_mul_of_nonneg_left hτ (by positivity)
    _ ≤ _ := by
      apply div_le_div_of_nonneg_right _ hT0.le
      have hAm1 : Am ≤ 1+Am := by linarith
      have hpow : (1+|v|+|v'|)^n*(1+|v|+|v'|)^n = (1+|v|+|v'|)^(2*n) := by
        rw [← pow_add]; ring_nf
      calc C*(2^n*Am*((n.factorial : ℝ)*D^n*(1+|v|+|v'|)^n))*
            S.sup (schwartzSeminormFamily ℝ ℝ ℂ) U*(1+|v|+|v'|)^n
          = C*(2^n*Am*((n.factorial : ℝ)*D^n))*S.sup (schwartzSeminormFamily ℝ ℝ ℂ) U*
              ((1+|v|+|v'|)^n*(1+|v|+|v'|)^n) := by ring
        _ ≤ C*(2^n*(1+Am)*((n.factorial : ℝ)*D^n))*S.sup (schwartzSeminormFamily ℝ ℝ ℂ) U*
              ((1+|v|+|v'|)^n*(1+|v|+|v'|)^n) := by gcongr
        _ = _ := by rw [hpow]

end ProbeGramJointProfile

/-! ## Physical points -/

namespace SevenEighths.ProbeGramCommon
open ProbePhysical CanonicalQuadraticSieve CanonicalRowCompletion CompletedGauss RayFourExpansion
open ConcretePrimeRowBridge UniqueFactorizationMonoid ConcreteTraceCRT EisensteinSchwartzPoisson
local notation "O" => ActualEisensteinCubic.O

lemma jointProfile_twoTime_physicalPoint (W : ℝ→ℂ) (U : SchwartzMap ℝ ℂ)
    (a b : ℝ) (ha : 0<a) (hab : a<b) (hs : Function.support W⊆Set.Icc a b)
    (hW : ContDiff ℝ ∞ W) (v v' T : ℝ) (hT : 0≤T) (N : ℝ) (hN : 0<N) (m : O×O) :
    ProbeGramJointConstruction.jointProfile_twoTime W U a b ha hab hs hW v v' T hT
      (ProbeGramLatticeDecay.physicalPoint N m)=
      shellProfile_twoTime W v v' U T (‖eisEmbedding m.1‖^2/N) (‖eisEmbedding m.2‖^2/N) := by
  rw [ProbeGramJointConstruction.jointProfile_twoTime_apply]
  unfold ProbeGramJointConstruction.rawProfile_twoTime ProbeGramJointConstruction.q1 ProbeGramJointConstruction.q2
  change lowGramProfile W v _ * star (lowGramProfile W v' _) * _ = _
  have h₁ : ‖WithLp.fst (ProbeGramLatticeDecay.physicalPoint N m)‖^2=‖eisEmbedding m.1‖^2/N := physicalPoint_first_norm N hN m
  have h₂ : ‖WithLp.snd (ProbeGramLatticeDecay.physicalPoint N m)‖^2=‖eisEmbedding m.2‖^2/N := physicalPoint_second_norm N hN m
  rw [h₁,h₂]
  rfl

end SevenEighths.ProbeGramCommon

end

end OAI

#print axioms OAI.ProbeGramJointProfile.jointProfile_twoTime_uniform_degree
#print axioms OAI.SevenEighths.ProbeGramCommon.jointProfile_twoTime_physicalPoint
