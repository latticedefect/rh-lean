import OAI.Bridge.ForceHalf
import OAI.Bridge.DeBruijnLadder

/-!
# Filling OpenAI's contract forced to `½`, clause by clause (2026-10-20)

`ForceHalf.PrimitiveContractAt θ c ω σ` has five clauses: mask, `H` analytic, `‖H − 1‖ ≤ ½`,
low bound on the probe `J`, and high bound `J − signal`. Here they are filled by brute force:

* **mask and Euler clauses: filled outright** at every `θ`, with `χ = η` (`idealCoeff_mask_self`)
  and `H = 1`. So only the probe pair `ProbePairAt` remains (`contract_of_probePair`,
  `rh_of_probePair_half`).
* **The probe pair is the size of the signal, nothing more.** It forces the signal (with
  `H = 1`) to be `O(x^{max(θ+c+ω, β+c−σ)})` (`signal_small_of_probePair`), and `J := signal`
  fills it as soon as the signal is `O(x^{θ+c+ω})` (`probePair_of_signal_small`). The signal is
  the Gaussian-smoothed inverse Mellin transform of `1/L(η, s)`. OpenAI's own
  `signal_isBigO_atTop` bounds it only from a zero-free region (`hβ : beta < a`), and their
  detector turns a bound on it back into one. So at `½` the remaining clause is the family's
  zero-freeness itself, up to the growth bound. A probe `J` built independently of the zeros
  (from primes) is the only way to supply it.
* **Casimir.** The forced contract at `θ` puts every nontrivial zero at Casimir level
  `Re s(1 − s) ≥ ¼ − (θ − ½)²` (`casimir_level_of_contract`). At `θ = ½` that is exactly the
  thesis's `RHClose.CasimirHub.CasimirFloor`, imaginary part `0` and real part `≥ ¼`
  (`casimirFloor_of_contract_half`). The thesis proves `CasimirFloor ↔ RH` for `ζ` only. OpenAI's
  contract quantifies over the whole Hecke family of `ℚ(√−3)`, so the floor is a consequence of
  the contract, not a way to fill it.
-/

namespace OAI

noncomputable section
open Filter Asymptotics
open scoped Classical

namespace Bridge.HalfFill
open SevenEighths SevenEighths.HeckeFamily SevenEighths.HeckeZeroSupremum SevenEighths.HeckeSignal
open Bridge.ForceHalf Bridge.DeBruijnLadder
local notation "O" => HeckeFamily.O

/-! ## 1. Mask and Euler clauses, filled -/

/-- A character is its own mask: it vanishes off the ideals coprime to its modulus. -/
theorem idealCoeff_mask_self (ν : Character) (I : Ideal O) :
    idealCoeff ν I = if IsCoprime I ν.modulus then idealCoeff ν I else 0 := by
  split_ifs with h
  · rfl
  · by_cases hI : I = 0
    · subst hI
      exact idealCoeff_zero ν
    · have hg := ConcretePrimeRowBridge.idealGenerator_ne_zero I hI
      rw [← ConcretePrimeRowBridge.span_idealGenerator I, idealCoeff_span ν hg]
      unfold elementCoeff
      apply MulChar.map_nonunit
      intro hu
      apply h
      have := (IdealCharacter.isUnit_mk_iff_isCoprime ν.modulus _).mp hu
      simpa only [ConcretePrimeRowBridge.span_idealGenerator] using this

/-- What is left of the contract once `χ = η` and `H = 1`: a probe and its two bounds. -/
def ProbePairAt (θ c ω σ : ℝ) : Prop :=
  ∀ η : Character, FiniteFourier.IsPrimitiveOnIdeals η.residue →
    ∃ J : ℝ → ℂ, J =O[atTop] (fun x : ℝ => x ^ (θ + c + ω)) ∧
      (fun x => J x - signal η (fun _ => (1 : ℂ)) c x) =O[atTop]
        (fun x : ℝ => x ^ (beta + c - σ))

/-- **Mask and Euler clauses filled**: the probe pair gives the whole contract. -/
theorem contract_of_probePair {θ c ω σ : ℝ} (h : ProbePairAt θ c ω σ) :
    PrimitiveContractAt θ c ω σ := by
  intro η hp
  obtain ⟨J, hJ, herr⟩ := h η hp
  refine ⟨η, fun _ => 1, J, idealCoeff_mask_self η, analyticOnNhd_const, ?_, hJ, herr⟩
  intro s _
  simp

/-- **RH from the probe pair at `½` alone.** -/
theorem rh_of_probePair_half {c : ℝ}
    (h : (1 / 2 : ℝ) < beta → ∃ ω σ : ℝ, 0 < ω ∧ ω < beta - 1 / 2 ∧ 0 < σ ∧ ProbePairAt (1 / 2) c ω σ)
    (s : ℂ) (hs : 1 / 2 < s.re) : riemannZeta s ≠ 0 := by
  apply rh_of_probe_half (c := c) _ s hs
  intro hb
  obtain ⟨ω, σ, h1, h2, h3, h4⟩ := h hb
  exact ⟨ω, σ, h1, h2, h3, contract_of_probePair h4⟩

/-! ## 2. The probe pair is the size of the signal -/

lemma rpow_bigO_add_left (a b : ℝ) :
    (fun x : ℝ => x ^ a) =O[atTop] (fun x : ℝ => x ^ a + x ^ b) := by
  apply IsBigO.of_bound 1
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
  have h1 := Real.rpow_nonneg hx a
  have h2 := Real.rpow_nonneg hx b
  rw [Real.norm_of_nonneg h1, Real.norm_of_nonneg (by linarith), one_mul]
  linarith

lemma rpow_bigO_add_right (a b : ℝ) :
    (fun x : ℝ => x ^ b) =O[atTop] (fun x : ℝ => x ^ a + x ^ b) := by
  apply IsBigO.of_bound 1
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
  have h1 := Real.rpow_nonneg hx a
  have h2 := Real.rpow_nonneg hx b
  rw [Real.norm_of_nonneg h2, Real.norm_of_nonneg (by linarith), one_mul]
  linarith

/-- The probe pair forces the signal itself to be small. -/
theorem signal_small_of_probePair {θ c ω σ : ℝ} (h : ProbePairAt θ c ω σ) (η : Character)
    (hp : FiniteFourier.IsPrimitiveOnIdeals η.residue) :
    signal η (fun _ => (1 : ℂ)) c =O[atTop]
      (fun x : ℝ => x ^ (θ + c + ω) + x ^ (beta + c - σ)) := by
  obtain ⟨J, hJ, herr⟩ := h η hp
  have hsig : signal η (fun _ => (1 : ℂ)) c =
      fun x => J x - (J x - signal η (fun _ => (1 : ℂ)) c x) := by
    funext x; ring
  rw [hsig]
  exact (hJ.trans (rpow_bigO_add_left _ _)).sub (herr.trans (rpow_bigO_add_right _ _))

/-- And `J := signal` fills the probe pair whenever the signal is `O(x^{θ+c+ω})`. -/
theorem probePair_of_signal_small {θ c ω σ : ℝ}
    (h : ∀ η : Character, FiniteFourier.IsPrimitiveOnIdeals η.residue →
      signal η (fun _ => (1 : ℂ)) c =O[atTop] (fun x : ℝ => x ^ (θ + c + ω))) :
    ProbePairAt θ c ω σ := by
  intro η hp
  refine ⟨signal η (fun _ => (1 : ℂ)) c, h η hp, ?_⟩
  simp only [sub_self]
  exact isBigO_zero _ _

/-! ## 3. Casimir -/

/-- **The forced contract at `θ` gives the Casimir level `¼ − (θ − ½)²`** for every nontrivial
zero of `ζ`. -/
theorem casimir_level_of_contract {θ c : ℝ} (hθ0 : 1 / 2 ≤ θ) (hθ : θ ≤ 41999/48000)
    (h : UniformCommonProbeAt θ c) {s : ℂ} (hs : IsNontrivialZero s) :
    1 / 4 - (θ - 1 / 2) ^ 2 ≤ (s * (1 - s)).re := by
  have hnear := near_line_of_zero_free (fun z hz => zeta_ne_zero_of_probe_at hθ0 hθ h z hz) hs
  have hre : (s * (1 - s)).re = 1 / 4 - (s.re - 1 / 2) ^ 2 + s.im ^ 2 := by
    simp only [Complex.mul_re, Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im]
    ring
  rw [hre]
  have habs : (s.re - 1 / 2) ^ 2 ≤ (θ - 1 / 2) ^ 2 := by
    have := abs_le.mp hnear
    nlinarith [this.1, this.2]
  nlinarith [sq_nonneg s.im]

/-- **At `½` the forced contract gives the thesis's `CasimirFloor`**: every nontrivial zero has
`s(1 − s)` real and at least `¼`. -/
theorem casimirFloor_of_contract_half {c : ℝ} (h : UniformCommonProbeAt (1 / 2) c) {s : ℂ}
    (hs : IsNontrivialZero s) : (s * (1 - s)).im = 0 ∧ 1 / 4 ≤ (s * (1 - s)).re := by
  have hnear := near_line_of_zero_free (fun z hz => rh_of_probe_half h z hz) hs
  have hline : s.re = 1 / 2 := by
    have := abs_le.mp hnear
    linarith [this.1, this.2]
  constructor
  · simp only [Complex.mul_im, Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, hline]
    ring
  · have := casimir_level_of_contract le_rfl (by norm_num) h hs
    linarith

end Bridge.HalfFill

end

end OAI
