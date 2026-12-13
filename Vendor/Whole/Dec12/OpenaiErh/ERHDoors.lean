import Vendor.Whole.Dec12.OpenaiErh.ERHNodes
import Solutions.S_RH_riemann_hypothesis_of_zeta_ne_zero
import Mathlib.NumberTheory.NumberField.DedekindZeta
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
import Mathlib.Analysis.Meromorphic.Order
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Doors from OpenAI's extended Riemann hypothesis to the roots

- `CriticalLine.riemannHypothesis`: `CriticalLine` at `K = ℚ` gives `RiemannHypothesis`, through `ζ_ℚ = ζ` on `Re s > 1`
  (`dedekindZeta_rat`), the identity theorem on `ℂ ∖ {1}` and the record's first reduction
  `P2MW.S_RH_riemann_hypothesis_of_zeta_ne_zero.solution`.
- `dirichletCriticalLine_of_heckeCriticalStrip`: their `HeckeCriticalStrip` at `K = ℚ`, with `HeckeOfDirichlet`, gives
  `DirichletCriticalLine`, through the primes of `𝓞 ℚ` (`primeEquiv`), Mathlib's Euler product for `L(χ, s)` and the
  identity theorem for their normal-form continuation.
- `generalizedRH_of_dirichletCriticalLine`: `DirichletCriticalLine` gives the GRH root's statement.
- `riemannHypothesis_of_dirichletCriticalLine`: `DirichletCriticalLine` at the character mod `1` gives `RiemannHypothesis`.
- `dedekindZeta_zeros_re_of_criticalLine`: `CriticalLine` gives Masullo's Dedekind target (every meromorphic continuation
  of `ζ_K` has its strip zeros on the line) at every number field `K`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.OpenAIERH

open NumberField IsDedekindDomain Filter Topology

/-! ## The ideals and primes of `𝓞 ℚ`; `ζ_ℚ = ζ` on `Re s > 1` -/

/-- The ideal `(n)` of `𝓞 ℚ` has absolute norm `n`. -/
theorem absNorm_span_natCast (n : ℕ) : Ideal.absNorm (Ideal.span {(n : 𝓞 ℚ)}) = n := by
  rw [Ideal.absNorm_span_natCast, RingOfIntegers.rank, Module.finrank_self, pow_one]

/-- An ideal of `𝓞 ℚ` of absolute norm `n` is `(n)`. -/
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

/-- `𝓞 ℚ` has exactly one ideal of each absolute norm (their `cardinality_ideals_rat`). -/
theorem cardinality_ideals_rat (n : ℕ) : Nat.card {I : Ideal (𝓞 ℚ) // Ideal.absNorm I = n} = 1 := by
  rw [Nat.card_eq_one_iff_exists]
  exact ⟨⟨_, absNorm_span_natCast n⟩, fun ⟨I, hI⟩ => Subtype.ext (eq_span_of_absNorm_eq I n hI)⟩

/-- `ζ_ℚ(s) = ζ(s)` for `Re s > 1` (their `dedekindZeta_rat`). On the proof path: it identifies `CriticalLine` at `K = ℚ`
with a statement about Mathlib's `riemannZeta`. -/
theorem dedekindZeta_rat (s : ℂ) (hs : 1 < s.re) : dedekindZeta ℚ s = riemannZeta s := by
  rw [← LSeries_one_eq_riemannZeta hs, dedekindZeta]
  congr 1
  funext n
  simp [cardinality_ideals_rat]

/-- The absolute norm of a nonzero prime of `𝓞 ℚ` is a prime number. -/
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

/-- The prime `(p)` of `𝓞 ℚ`. -/
def primeOf (p : Nat.Primes) : FinitePrime ℚ where
  asIdeal := Ideal.span {((p : ℕ) : 𝓞 ℚ)}
  isPrime := Ideal.isPrime_of_irreducible_absNorm (by rw [absNorm_span_natCast]; exact p.2)
  ne_bot := fun h => by
    have := congrArg Ideal.absNorm h
    rw [absNorm_span_natCast, Ideal.absNorm_bot] at this
    exact p.2.ne_zero this

/-- The nonzero primes of `𝓞 ℚ` are the prime numbers, by the absolute norm. On the proof path: it carries their Euler
products over `FinitePrime ℚ` to Mathlib's over `Nat.Primes`. -/
def primeEquiv : FinitePrime ℚ ≃ Nat.Primes where
  toFun v := ⟨Ideal.absNorm v.asIdeal, absNorm_prime v⟩
  invFun := primeOf
  left_inv v := HeightOneSpectrum.ext (eq_span_of_absNorm_eq v.asIdeal _ rfl).symm
  right_inv p := Subtype.ext (absNorm_span_natCast p)

/-! ## Door (a): `K = ℚ` to `RiemannHypothesis` -/

/-- If an entire `g`, equal to `(s - 1) ζ_ℚ(s)` on `Re s > 1`, has all its strip zeros on `Re s = 1/2`, then `ζ` has no
zero with `Re s > 1/2`. On the proof path: the `K = ℚ` instance of `CriticalLine` feeding the root's first reduction. -/
theorem zeta_ne_zero_of_rat
    (h : ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ g 1 ≠ 0 ∧
      (∀ s : ℂ, 1 < s.re → g s = (s - 1) * dedekindZeta ℚ s) ∧
      (∀ s : ℂ, 0 < s.re → s.re < 1 → g s = 0 → s.re = 1 / 2))
    (s : ℂ) (hs : 1 / 2 < s.re) : riemannZeta s ≠ 0 := by
  obtain ⟨g, hg, -, hgζ, hline⟩ := h
  rcases le_or_gt 1 s.re with h1 | h1
  · exact riemannZeta_ne_zero_of_one_le_re h1
  intro hz
  have hs1 : s ≠ 1 := fun e => by rw [e] at h1; norm_num at h1
  have hU : IsOpen ({1}ᶜ : Set ℂ) := isOpen_compl_singleton
  have hA : AnalyticOnNhd ℂ (fun w => (w - 1) * riemannZeta w) ({1}ᶜ : Set ℂ) :=
    DifferentiableOn.analyticOnNhd (fun w hw =>
      ((differentiableAt_id.sub (differentiableAt_const 1)).mul
        (differentiableAt_riemannZeta hw)).differentiableWithinAt) hU
  have hG : AnalyticOnNhd ℂ g ({1}ᶜ : Set ℂ) := fun w _ => hg.analyticAt w
  have h2 : (2 : ℂ) ∈ ({1}ᶜ : Set ℂ) := by norm_num
  have heq : g =ᶠ[𝓝 (2 : ℂ)] fun w => (w - 1) * riemannZeta w := by
    have hopen : IsOpen {w : ℂ | 1 < w.re} := isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [hopen.mem_nhds (show (1 : ℝ) < (2 : ℂ).re by norm_num)] with w hw
    rw [hgζ w hw, dedekindZeta_rat w hw]
  have hconn : IsPreconnected ({1}ᶜ : Set ℂ) :=
    (isConnected_compl_singleton_of_one_lt_rank (by simp) 1).isPreconnected
  have hgs : g s = 0 := by
    rw [hG.eqOn_of_preconnected_of_eventuallyEq hA hconn h2 heq hs1]; simp [hz]
  have := hline s (by linarith) h1 hgs
  linarith

/-- **Door (a)** (their `CriticalLine.riemannHypothesis`, proved here on our pin). `CriticalLine` gives Mathlib's
`RiemannHypothesis` (the root's statement), from its `K = ℚ` instance. -/
theorem CriticalLine.riemannHypothesis (h : CriticalLine) : RiemannHypothesis :=
  P2MW.S_RH_riemann_hypothesis_of_zeta_ne_zero.solution (zeta_ne_zero_of_rat (h ℚ))

/-! ## Their Hecke statement at `ℚ` to the Dirichlet characters -/

open scoped Classical in
/-- **Hecke to Dirichlet.** Their `HeckeCriticalStrip` at `K = ℚ`, with `HeckeOfDirichlet`, gives `DirichletCriticalLine`.
For `χ` mod `N` take the Hecke character `ψ` of `HeckeOfDirichlet` and the continuation `L` that omits the primes dividing
`N`: on `Re s > 1` its Euler product is Mathlib's for `L(χ, s)`, so `L = L(χ, ·)` on `ℂ ∖ {1}`, and `L` has no zero off the
line in the strip. On the proof path: it carries the Hecke node to the GRH root. -/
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
  -- the Euler factors: `1` at the omitted primes, `(1 − χ(p) p^{-w})⁻¹` elsewhere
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
  -- `L − L(χ, ·)` vanishes on `Re w > 1`, so it vanishes near every point of `ℂ ∖ {1}`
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
  -- off the line, `L` is analytic and nonzero at `s`, so `L(χ, s) = L s ≠ 0`
  obtain ⟨hLa, hLne⟩ := hreg s h0 h1 hne
  have hLs : L s = DirichletCharacter.LFunction χ s :=
    tendsto_nhds_unique ((hLa.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' hev)
      ((hLχ s hs1).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  exact hLne (hLs.trans hz)

/-! ## Door (b): the Dirichlet characters to the GRH root -/

/-- **Door (b).** `DirichletCriticalLine` gives the GRH root's statement: `L(χ, s) ≠ 0` for every Dirichlet character `χ`
and every `s` with `Re s > 1/2`, except the pole of the trivial character at `s = 1`. -/
theorem generalizedRH_of_dirichletCriticalLine (h : DirichletCriticalLine) :
    ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
      1 / 2 < s.re → (χ ≠ 1 ∨ s ≠ 1) → DirichletCharacter.LFunction χ s ≠ 0 := by
  intro N _ χ s hs hχs hz
  rcases le_or_gt 1 s.re with h1 | h1
  · exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ hχs h1 hz
  · have := h N χ s (by linarith) h1 hz
    linarith

/-- `DirichletCriticalLine` at the character mod `1` (where `L = ζ`) gives `RiemannHypothesis`. On the proof path: a
second door to the first root, through the root's first reduction. -/
theorem riemannHypothesis_of_dirichletCriticalLine (h : DirichletCriticalLine) : RiemannHypothesis :=
  P2MW.S_RH_riemann_hypothesis_of_zeta_ne_zero.solution fun s hs => by
    rcases le_or_gt 1 s.re with h1 | h1
    · exact riemannZeta_ne_zero_of_one_le_re h1
    · intro hz
      have := h 1 (1 : DirichletCharacter ℂ 1) s (by linarith) h1
        (by rw [DirichletCharacter.LFunction_modOne_eq]; exact hz)
      linarith

/-! ## Masullo's Dedekind target at every number field -/

/-- `CriticalLine` gives Masullo's `DedekindZetaZerosOnLine` at `K`: for every meromorphic `f` on `ℂ` with `f = ζ_K` on
`Re s > 1`, every `s` with `0 < Re s < 1` at which `f` has positive order has `Re s = 1/2`. On the proof path: the Dedekind
target of `RH.MasulloGolden`, at every number field rather than only the golden one. -/
theorem dedekindZeta_zeros_re_of_criticalLine (h : CriticalLine)
    (K : Type) [Field K] [NumberField K] (f : ℂ → ℂ)
    (hf : MeromorphicOn f Set.univ) (hfK : ∀ s : ℂ, 1 < s.re → f s = dedekindZeta K s)
    (s : ℂ) (h0 : 0 < s.re) (h1 : s.re < 1) (hord : 0 < meromorphicOrderAt f s) : s.re = 1 / 2 := by
  obtain ⟨g, hg, -, hgK, hline⟩ := h K
  set q : ℂ → ℂ := fun w => g w / (w - 1) with hq
  have hs1 : s ≠ 1 := fun e => by rw [e] at h1; norm_num at h1
  have hsub : ∀ z : ℂ, AnalyticAt ℂ (fun w : ℂ => w - 1) z := fun z => analyticAt_id.sub analyticAt_const
  have hqm : MeromorphicOn q Set.univ := fun z _ =>
    (hg.analyticAt z).meromorphicAt.div (hsub z).meromorphicAt
  have hmer : MeromorphicOn (f - q) Set.univ := hf.sub hqm
  -- `f − q` vanishes on `Re w > 1`, so near `2`; hence its order is `⊤` everywhere.
  have htop2 : meromorphicOrderAt (f - q) 2 = ⊤ := by
    rw [meromorphicOrderAt_eq_top_iff]
    have hopen : IsOpen {w : ℂ | 1 < w.re} := isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds (show (1 : ℝ) < (2 : ℂ).re by norm_num))] with w hw
    have hw1 : w - 1 ≠ 0 := sub_ne_zero.2 fun e => by rw [e] at hw; norm_num at hw
    simp only [Pi.sub_apply, hq]
    rw [hfK w hw, hgK w hw, mul_div_cancel_left₀ _ hw1, sub_self]
  have htops : meromorphicOrderAt (f - q) s = ⊤ := by
    by_contra hne
    exact hmer.meromorphicOrderAt_ne_top_of_isPreconnected isPreconnected_univ (Set.mem_univ s)
      (Set.mem_univ 2) hne htop2
  have hfq : f =ᶠ[𝓝[≠] s] q := by
    filter_upwards [meromorphicOrderAt_eq_top_iff.1 htops] with w hw
    exact sub_eq_zero.1 hw
  -- so `q` has positive order at `s`, and `q` is analytic there: `q s = 0`, so `g s = 0`.
  have hqord : 0 < meromorphicOrderAt q s := by rwa [← meromorphicOrderAt_congr hfq]
  have hqa : AnalyticAt ℂ q s := (hg.analyticAt s).div (hsub s) (sub_ne_zero.2 hs1)
  have hqs : q s = 0 := by
    by_contra hne
    have h0' : analyticOrderAt q s = 0 := hqa.analyticOrderAt_eq_zero.2 hne
    rw [hqa.meromorphicOrderAt_eq, h0'] at hqord
    simp at hqord
  have hgs : g s = 0 := by
    simp only [hq, div_eq_zero_iff] at hqs
    exact hqs.resolve_right (sub_ne_zero.2 hs1)
  exact hline s h0 h1 hgs

/-! ## The doors applied to the nodes -/

/-- Their `riemannHypothesis`: `RiemannHypothesis` from `dedekindZeta_criticalLine` (OpenAI's Main theorem, from the port)
through door (a). -/
theorem riemannHypothesis : RiemannHypothesis :=
  CriticalLine.riemannHypothesis dedekindZeta_criticalLine

/-- `DirichletCriticalLine` from the closed nodes `dedekindZeta_criticalLine` and `heckeCriticalStrip_of_criticalLine`
(the port's theorems) and the open input `HeckeOfDirichlet`, taken as hypothesis. -/
theorem dirichletCriticalLine_of_nodes (hHD : HeckeOfDirichlet) : DirichletCriticalLine :=
  dirichletCriticalLine_of_heckeCriticalStrip (heckeCriticalStrip_of_criticalLine dedekindZeta_criticalLine) hHD

/-- The GRH root's statement from the closed nodes and the open input `HeckeOfDirichlet` (hypothesis), through the Hecke
door and door (b). -/
theorem generalizedRH_of_nodes (hHD : HeckeOfDirichlet) :
    ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
      1 / 2 < s.re → (χ ≠ 1 ∨ s ≠ 1) → DirichletCharacter.LFunction χ s ≠ 0 :=
  generalizedRH_of_dirichletCriticalLine (dirichletCriticalLine_of_nodes hHD)

end RH.OpenAIERH
