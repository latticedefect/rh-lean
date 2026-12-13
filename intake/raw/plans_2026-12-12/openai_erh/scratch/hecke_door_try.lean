import ERHNodes
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
import Mathlib.Analysis.Meromorphic.Order
import Mathlib.Analysis.Complex.Polynomial.Basic

set_option autoImplicit false
noncomputable section
namespace RH.OpenAIERH
open NumberField IsDedekindDomain Filter Topology

theorem absNorm_span_natCast (n : ℕ) : Ideal.absNorm (Ideal.span {(n : 𝓞 ℚ)}) = n := by
  rw [Ideal.absNorm_span_natCast, RingOfIntegers.rank, Module.finrank_self, pow_one]

theorem eq_span_of_absNorm_eq (I : Ideal (𝓞 ℚ)) (n : ℕ) (h : Ideal.absNorm I = n) :
    I = Ideal.span {(n : 𝓞 ℚ)} := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [Ideal.absNorm_eq_zero_iff] at h; simp [h]
  · have hle : Ideal.span {(n : 𝓞 ℚ)} ≤ I := by
      rw [Ideal.span_singleton_le_iff_mem, ← h]; exact Ideal.absNorm_mem I
    obtain ⟨J, hJ⟩ := Ideal.dvd_iff_le.2 hle
    have h1 : Ideal.absNorm J = 1 := by
      have := congrArg Ideal.absNorm hJ
      rw [absNorm_span_natCast, map_mul, h] at this
      have : n * Ideal.absNorm J = n * 1 := by linarith
      exact Nat.eq_of_mul_eq_mul_left hn this
    rw [Ideal.absNorm_eq_one_iff] at h1
    rw [hJ, h1, Ideal.mul_top]

theorem absNorm_prime (v : FinitePrime ℚ) : (Ideal.absNorm v.asIdeal).Prime := by
  set n := Ideal.absNorm v.asIdeal with hn
  have hv : v.asIdeal = Ideal.span {(n : 𝓞 ℚ)} := eq_span_of_absNorm_eq _ n rfl
  have hn0 : n ≠ 0 := fun h => v.ne_bot (Ideal.absNorm_eq_zero_iff.1 h)
  have hn1 : n ≠ 1 := fun h => v.isPrime.ne_top (Ideal.absNorm_eq_one_iff.1 h)
  have key : ∀ c : ℕ, (c : 𝓞 ℚ) ∈ v.asIdeal → n ∣ c := fun c hc => by
    have := Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem _).2 hc)
    rwa [absNorm_span_natCast] at this
  rw [Nat.prime_iff]
  refine ⟨hn0, fun h => hn1 (Nat.isUnit_iff.1 h), fun a b hab => ?_⟩
  have hmem : (a : 𝓞 ℚ) * (b : 𝓞 ℚ) ∈ v.asIdeal := by
    obtain ⟨k, hk⟩ := hab
    rw [← Nat.cast_mul, hk, Nat.cast_mul, hv]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
  rcases v.isPrime.mem_or_mem hmem with h | h
  · exact Or.inl (key a h)
  · exact Or.inr (key b h)

def primeOf (p : Nat.Primes) : FinitePrime ℚ where
  asIdeal := Ideal.span {((p : ℕ) : 𝓞 ℚ)}
  isPrime := Ideal.isPrime_of_irreducible_absNorm (by rw [absNorm_span_natCast]; exact p.2)
  ne_bot := fun h => by
    have := congrArg Ideal.absNorm h
    rw [absNorm_span_natCast, Ideal.absNorm_bot] at this
    exact p.2.ne_zero this

def primeEquiv : FinitePrime ℚ ≃ Nat.Primes where
  toFun v := ⟨Ideal.absNorm v.asIdeal, absNorm_prime v⟩
  invFun := primeOf
  left_inv v := HeightOneSpectrum.ext (eq_span_of_absNorm_eq v.asIdeal _ rfl).symm
  right_inv p := Subtype.ext (absNorm_span_natCast p)

open scoped Classical in
theorem dirichletCriticalLine_of_heckeCriticalStrip (hH : HeckeCriticalStrip) (hC : HeckeOfDirichlet) :
    DirichletCriticalLine := by
  intro N _ χ s h0 h1 hz
  by_contra hne
  obtain ⟨ψ, hψ⟩ := hC N χ
  obtain ⟨D, hD, hL⟩ := hH ℚ ψ
  have hfin : {v : FinitePrime ℚ | Ideal.absNorm v.asIdeal ∣ N}.Finite := by
    have := (N.divisors.finite_toSet).preimage (f := fun v : FinitePrime ℚ => Ideal.absNorm v.asIdeal)
      (fun v _ w _ hvw => primeEquiv.injective (Subtype.ext hvw))
    refine this.subset fun v hv => ?_
    simpa [Nat.mem_divisors, NeZero.ne N] using hv
  obtain ⟨L, hLf, -, hreg⟩ := hL hfin.toFinset
  -- the Euler factors: `1` on the omitted primes, `(1 − χ(p) p^{-w})⁻¹` elsewhere
  have hfac : ∀ w : ℂ, (fun v => if v ∈ hfin.toFinset then 1 else (D v w)⁻¹) =
      (fun p : Nat.Primes => (1 - χ p * (p : ℂ) ^ (-w))⁻¹) ∘ primeEquiv := by
    intro w; funext v
    simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Function.comp_apply]
    show _ = (1 - χ ((Ideal.absNorm v.asIdeal : ℕ) : ZMod N) * ((Ideal.absNorm v.asIdeal : ℕ) : ℂ) ^ (-w))⁻¹
    by_cases hv : Ideal.absNorm v.asIdeal ∣ N
    · rw [if_pos hv, MulChar.map_nonunit χ ?_, zero_mul, sub_zero, inv_one]
      rw [ZMod.isUnit_iff_coprime, Nat.Prime.coprime_iff_not_dvd (absNorm_prime v)]
      exact fun h => h hv
    · have hu : IsUnit ((Ideal.absNorm v.asIdeal : ℕ) : ZMod N) := by
        rw [ZMod.isUnit_iff_coprime, Nat.Prime.coprime_iff_not_dvd (absNorm_prime v)]; exact hv
      rw [if_neg hv, hψ D hD v w hu]
  have heq : ∀ w : ℂ, 1 < w.re → L w = DirichletCharacter.LFunction χ w := by
    intro w hw
    have h1 := hLf.euler w hw
    rw [hfac w, primeEquiv.hasProd_iff] at h1
    rw [h1.unique (DirichletCharacter.LSeries_eulerProduct_hasProd χ hw),
      DirichletCharacter.LFunction_eq_LSeries χ hw]
  have hs1 : s ≠ 1 := fun e => by rw [e] at h1; norm_num at h1
  have hLχ : ∀ z : ℂ, z ≠ 1 → AnalyticAt ℂ (DirichletCharacter.LFunction χ) z := fun z hz =>
    DifferentiableOn.analyticAt (fun w hw => (DirichletCharacter.differentiableAt_LFunction χ w
      (Or.inl hw)).differentiableWithinAt) (isOpen_compl_singleton.mem_nhds hz)
  have hmer : MeromorphicOn (L - DirichletCharacter.LFunction χ) ({1}ᶜ : Set ℂ) := fun z hz =>
    (hLf.nf.meromorphicOn z (Set.mem_univ z)).sub (hLχ z hz).meromorphicAt
  have htop2 : meromorphicOrderAt (L - DirichletCharacter.LFunction χ) 2 = ⊤ := by
    rw [meromorphicOrderAt_eq_top_iff]
    have hopen : IsOpen {w : ℂ | 1 < w.re} := isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds (show (1 : ℝ) < (2 : ℂ).re by norm_num))] with w hw
    simp [heq w hw]
  have htops : meromorphicOrderAt (L - DirichletCharacter.LFunction χ) s = ⊤ := by
    by_contra hne'
    exact hmer.meromorphicOrderAt_ne_top_of_isPreconnected
      (isConnected_compl_singleton_of_one_lt_rank (by simp) 1).isPreconnected hs1
      (show (2 : ℂ) ∈ ({1}ᶜ : Set ℂ) by norm_num) hne' htop2
  have hev : L =ᶠ[𝓝[≠] s] DirichletCharacter.LFunction χ := by
    filter_upwards [meromorphicOrderAt_eq_top_iff.1 htops] with w hw
    exact sub_eq_zero.1 hw
  obtain ⟨hLa, hLne⟩ := hreg s h0 h1 hne
  have hLs : L s = DirichletCharacter.LFunction χ s :=
    tendsto_nhds_unique ((hLa.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' hev)
      ((hLχ s hs1).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  exact hLne (hLs.trans hz)

#print axioms dirichletCriticalLine_of_heckeCriticalStrip
end RH.OpenAIERH
