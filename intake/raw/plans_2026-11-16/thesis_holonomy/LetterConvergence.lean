import Mathlib
import Theorems.Thm_RH_ConnesVS_theorem_6_1
import Theorems.Thm_RH_Hurwitz_hurwitz_ne_zero
import Theorems.Thm_RH_Thesis_Xi_xi_zero_iff
import Theorems.Thm_RH_Shot_riemannZeta_ne_zero_of_real
import Theorems.Thm_RH_FoldOrbits_rh_iff_strip

/-!
# The convergence input of the ground-state route, split in two

The route through `RH.ConnesVS.theorem_6_1` needs the transforms of the ground states to converge to `Ξ`. The letter
to Riemann gives a candidate for that convergence: explicit functions `k_λ`, built from two prolate functions, whose
transforms converge to `Ξ` on the open strip `|Im z| < ½` (its Fact 6.4). This file

* states the paper's objects (`scaleSum` = `ℰ`, `hRiemann`, `kRiemann`, `mellinLine`, `Xi`, `IsProlate`,
  `IsLetterApprox`, `kLam`) and its Facts 6.2 and 6.4 as propositions (`Fact62`, `LetterFact64`, `RateOnLines`); they
  are stated, not proved;
* proves that convergence on closed substrips gives locally uniform convergence on the half strip `½ < Re s < 1`
  (`tendsto_half_strip`), that approximants close to a convergent family converge (`tendsto_of_close`), and the
  Hurwitz step on that half strip (`riemannHypothesis_of_half_strip_limit`, on the sealed
  `RH.Hurwitz.hurwitz_ne_zero`, `RH.Thesis.Xi.xi_zero_iff`, `RH.Shot.riemannZeta_ne_zero_of_real`,
  `RH.FoldOrbits.rh_iff_strip`);
* proves the door `riemannHypothesis_of_fact64`: convergence on substrips of a family `G` (Fact 6.4), and functions
  `F k` without zeros on the half strip that are close to `G (lam k)` there, give RH; and
  `riemannHypothesis_of_theorem61_and_fact64`, the same with the `F k` the transforms of the ground states of the
  sealed `RH.ConnesVS.theorem_6_1`.

The open input is the closeness (`hclose`), with Fact 6.4 itself and the hypotheses H1, H2, H3 of Theorem 6.1.
-/

namespace RH.Letter

open Real Filter Topology Complex

/-! ### The paper's objects -/

/-- Riemann's `Ξ(z) = ξ(½ + i z)`. -/
noncomputable def Xi (z : ℂ) : ℂ := RH.Thesis.Xi.xi (1 / 2 + I * z)

/-- The summation map `ℰ(f)(u) = u^(1/2) ∑_{n ≥ 1} f(n u)`. -/
noncomputable def scaleSum (f : ℝ → ℝ) (u : ℝ) : ℝ := u ^ (1 / 2 : ℝ) * ∑' n : ℕ, f ((n + 1 : ℕ) * u)

/-- `h(u) = (π/2) u² (2π u² − 3) e^(−π u²)`: up to a scalar, the combination of the Hermite functions `h₀`, `h₄`
with vanishing integral. -/
noncomputable def hRiemann (u : ℝ) : ℝ := π / 2 * u ^ 2 * (2 * π * u ^ 2 - 3) * Real.exp (-π * u ^ 2)

/-- Riemann's kernel `k = ℰ(h)`. -/
noncomputable def kRiemann : ℝ → ℝ := scaleSum hRiemann

/-- The transform for the duality between `ℝ₊*` and `ℝ`: `∫₀^∞ k(u) u^(i z) du/u`. -/
noncomputable def mellinLine (k : ℝ → ℝ) (z : ℂ) : ℂ :=
  ∫ u in Set.Ioi (0 : ℝ), (k u : ℂ) * (u : ℂ) ^ (I * z) / u

/-- The paper's Fact 6.2: `Ξ` is the transform of `k = ℰ(h)`. Stated, not proved. -/
def Fact62 : Prop := ∀ t : ℝ, Xi t = mellinLine kRiemann t

/-- `f` is supported in `[−lam, lam]`, even, continuous there, and reproduced up to the factor `χ` by the Fourier
transform cut to that interval: a prolate function of the interval, with `χ` its eigenvalue. -/
def IsProlate (lam χ : ℝ) (f : ℝ → ℝ) : Prop :=
  (∀ x, lam < |x| → f x = 0) ∧ (∀ x, f (-x) = f x) ∧ ContinuousOn f (Set.Icc (-lam) lam) ∧
    ∀ x ∈ Set.Icc (-lam) lam,
      ∫ y in (-lam)..lam, (f y : ℂ) * Complex.exp (2 * π * I * x * y) = χ * f x

/-- `hl` is, up to a scalar, the combination with vanishing integral of the two even prolate functions of
`[−lam, lam]` with the largest positive eigenvalues (the paper's `h_{0,λ}`, `h_{4,λ}`). -/
def IsLetterApprox (lam : ℝ) (hl : ℝ → ℝ) : Prop :=
  ∃ (χ0 χ2 : ℝ) (f0 f2 : ℝ → ℝ) (a b : ℝ),
    IsProlate lam χ0 f0 ∧ IsProlate lam χ2 f2 ∧ f0 ≠ 0 ∧ f2 ≠ 0 ∧ 0 < χ2 ∧ χ2 < χ0 ∧
    (∀ (χ : ℝ) (f : ℝ → ℝ), IsProlate lam χ f → f ≠ 0 → 0 < χ → χ = χ0 ∨ χ ≤ χ2) ∧
    (hl = fun x => a * f0 x + b * f2 x) ∧ hl ≠ 0 ∧ ∫ x in (-lam)..lam, hl x = 0

/-- The approximant `k_λ = ℰ(h_λ)` on `[λ⁻¹, λ]`, zero outside. -/
noncomputable def kLam (lam : ℝ) (hl : ℝ → ℝ) (u : ℝ) : ℝ :=
  if u ∈ Set.Icc lam⁻¹ lam then scaleSum hl u else 0

/-- `G lam` is the transform of the approximant `k_λ` for some admissible `h_λ`, with a nonzero scalar (the paper
fixes `h_λ` only up to a scalar). -/
def IsLetterTransform (lam : ℝ) (G : ℂ → ℂ) : Prop :=
  ∃ (hl : ℝ → ℝ) (c : ℂ), IsLetterApprox lam hl ∧ c ≠ 0 ∧ G = fun z => c * mellinLine (kLam lam hl) z

/-- Convergence to `Ξ`, as `lam → ∞`, uniformly on every closed substrip of `|Im z| < ½`. -/
def ConvergesOnSubstrips (G : ℝ → ℂ → ℂ) : Prop :=
  ∀ a b : ℝ, -1 / 2 < a → a ≤ b → b < 1 / 2 →
    TendstoUniformlyOn G Xi atTop {z : ℂ | a ≤ z.im ∧ z.im ≤ b}

/-- The paper's Fact 6.4, first sentence: the transforms of the `k_λ` converge to `Ξ` uniformly on closed substrips
of the open strip `|Im z| < ½`. Stated, not proved. -/
def LetterFact64 : Prop :=
  ∃ G : ℝ → ℂ → ℂ, (∀ lam : ℝ, 1 < lam → IsLetterTransform lam (G lam)) ∧ ConvergesOnSubstrips G

/-- The paper's Fact 6.4, second sentence: on the line `Im z = α` the difference is at most
`c · λ^(−1/2−α) (1 − 2α)⁻¹`. Stated, not proved. -/
def RateOnLines (G : ℝ → ℂ → ℂ) : Prop :=
  ∀ α : ℝ, -1 / 2 < α → α < 1 / 2 → ∃ C : ℝ, ∀ lam : ℝ, 1 < lam → ∀ z : ℂ, z.im = α →
    ‖G lam z - Xi z‖ ≤ C * lam ^ (-1 / 2 - α) / (1 - 2 * α)

/-! ### The half strip `½ < Re s < 1` -/

/-- The right half of the critical strip, in the variable `s = ½ + i z`. -/
def halfStrip : Set ℂ := {s : ℂ | 1 / 2 < s.re ∧ s.re < 1}

lemma isOpen_halfStrip : IsOpen halfStrip :=
  (isOpen_lt continuous_const Complex.continuous_re).inter (isOpen_lt Complex.continuous_re continuous_const)

lemma isPreconnected_halfStrip : IsPreconnected halfStrip :=
  ((convex_halfSpace_re_gt (1 / 2)).inter (convex_halfSpace_re_lt 1)).isPreconnected

lemma Xi_rotate (s : ℂ) : Xi (-I * (s - 1 / 2)) = RH.Thesis.Xi.xi s := by
  unfold Xi
  congr 1
  linear_combination (-(s - 1 / 2)) * Complex.I_mul_I

/-- `ξ(1 − s) = ξ(s)`. -/
lemma xi_one_sub (s : ℂ) : RH.Thesis.Xi.xi (1 - s) = RH.Thesis.Xi.xi s := by
  unfold RH.Thesis.Xi.xi
  rw [completedRiemannZeta₀_one_sub]
  ring

/-- If `ξ` has no zero with `½ < Re s < 1`, RH holds. -/
theorem rh_of_xi_ne_zero_halfStrip (h : ∀ s ∈ halfStrip, RH.Thesis.Xi.xi s ≠ 0) : RiemannHypothesis := by
  rw [RH.FoldOrbits.rh_iff_strip]
  rintro ρ ⟨hz, h0, h1⟩
  have hx : RH.Thesis.Xi.xi ρ = 0 := (RH.Thesis.Xi.xi_zero_iff ρ).mpr ⟨hz, h0, h1⟩
  rcases lt_trichotomy ρ.re (1 / 2) with hlt | heq | hgt
  · exfalso
    refine h (1 - ρ) ⟨?_, ?_⟩ (by rw [xi_one_sub, hx])
    · simp; linarith
    · simp; linarith
  · exact heq
  · exact absurd hx (h ρ ⟨hgt, h1⟩)

/-- **The Hurwitz step on the half strip.** Functions differentiable and without zeros on `½ < Re s < 1` that
converge to `ξ` locally uniformly there give RH. -/
theorem riemannHypothesis_of_half_strip_limit (F : ℕ → ℂ → ℂ)
    (hF : ∀ k, DifferentiableOn ℂ (F k) halfStrip) (hFne : ∀ k, ∀ s ∈ halfStrip, F k s ≠ 0)
    (hconv : TendstoLocallyUniformlyOn F RH.Thesis.Xi.xi atTop halfStrip) : RiemannHypothesis := by
  refine rh_of_xi_ne_zero_halfStrip
    (RH.Hurwitz.hurwitz_ne_zero isOpen_halfStrip isPreconnected_halfStrip hF hFne hconv
      (z₁ := ((3 / 4 : ℝ) : ℂ)) ?_ ?_)
  · refine ⟨?_, ?_⟩ <;> simp <;> norm_num
  · intro h0
    exact RH.Shot.riemannZeta_ne_zero_of_real (3 / 4) (by norm_num) (by norm_num)
      ((RH.Thesis.Xi.xi_zero_iff _).mp h0).1

/-! ### From Fact 6.4 to the convergence input -/

/-- Uniform convergence on every closed substrip `a ≤ Re s ≤ b` of the half strip is locally uniform convergence on
the half strip. -/
theorem tendsto_half_strip {G : ℕ → ℂ → ℂ} {L : ℂ → ℂ}
    (h : ∀ a b : ℝ, 1 / 2 < a → a ≤ b → b < 1 → TendstoUniformlyOn G L atTop {s : ℂ | a ≤ s.re ∧ s.re ≤ b}) :
    TendstoLocallyUniformlyOn G L atTop halfStrip := by
  refine tendstoLocallyUniformlyOn_of_forall_exists_nhds fun x hx => ?_
  obtain ⟨hx1, hx2⟩ := hx
  refine ⟨{s : ℂ | (1 / 2 + x.re) / 2 ≤ s.re ∧ s.re ≤ (x.re + 1) / 2}, ?_,
    h _ _ (by linarith) (by linarith) (by linarith)⟩
  refine mem_nhdsWithin_of_mem_nhds (Filter.mem_of_superset
    (((isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt Complex.continuous_re continuous_const)).mem_nhds
      (show x ∈ {s : ℂ | (1 / 2 + x.re) / 2 < s.re} ∩ {s : ℂ | s.re < (x.re + 1) / 2} from
        ⟨by show (1 / 2 + x.re) / 2 < x.re; linarith, by show x.re < (x.re + 1) / 2; linarith⟩))
    (fun s hs => ⟨le_of_lt hs.1, le_of_lt hs.2⟩))

/-- Functions close to a convergent family converge to the same limit. -/
theorem tendsto_of_close {F G : ℕ → ℂ → ℂ} {L : ℂ → ℂ} {U : Set ℂ}
    (hG : TendstoLocallyUniformlyOn G L atTop U)
    (hclose : TendstoLocallyUniformlyOn (fun k s => F k s - G k s) 0 atTop U) :
    TendstoLocallyUniformlyOn F L atTop U := by
  have h := hG.add hclose
  have e1 : (G + fun k s => F k s - G k s) = F := by
    funext k s; simp
  rw [e1, add_zero] at h
  exact h

/-- Fact 6.4, in the variable `s = ½ + i z` and along a sequence `lam k → ∞`: the approximants' transforms converge
to `ξ` locally uniformly on the half strip. -/
theorem tendsto_of_convergesOnSubstrips {G : ℝ → ℂ → ℂ} (hG : ConvergesOnSubstrips G) {lam : ℕ → ℝ}
    (hlam : Tendsto lam atTop atTop) :
    TendstoLocallyUniformlyOn (fun k s => G (lam k) (-I * (s - 1 / 2))) RH.Thesis.Xi.xi atTop halfStrip := by
  refine tendsto_half_strip fun a b ha hab hb => ?_
  have h := hG (1 / 2 - b) (1 / 2 - a) (by linarith) (by linarith) (by linarith)
  intro u hu
  have h1 := hlam.eventually (h u hu)
  filter_upwards [h1] with k hk s hs
  have hmem : (-I * (s - 1 / 2)) ∈ {z : ℂ | 1 / 2 - b ≤ z.im ∧ z.im ≤ 1 / 2 - a} := by
    have him : (-I * (s - 1 / 2)).im = -(s.re - 1 / 2) := by simp
    refine ⟨?_, ?_⟩
    · show 1 / 2 - b ≤ (-I * (s - 1 / 2)).im
      rw [him]; linarith [hs.2]
    · show (-I * (s - 1 / 2)).im ≤ 1 / 2 - a
      rw [him]; linarith [hs.1]
  have := hk _ hmem
  rwa [Xi_rotate] at this

/-- **The door.** If a family `G` converges to `Ξ` on closed substrips (Fact 6.4), and functions `F k`,
differentiable and without zeros on the half strip, are close to `G (lam k)` there along some `lam k → ∞`, then RH
holds. -/
theorem riemannHypothesis_of_fact64 (G : ℝ → ℂ → ℂ) (hG : ConvergesOnSubstrips G) (lam : ℕ → ℝ)
    (hlam : Tendsto lam atTop atTop) (F : ℕ → ℂ → ℂ)
    (hF : ∀ k, DifferentiableOn ℂ (F k) halfStrip) (hFne : ∀ k, ∀ s ∈ halfStrip, F k s ≠ 0)
    (hclose : TendstoLocallyUniformlyOn (fun k s => F k s - G (lam k) (-I * (s - 1 / 2))) 0 atTop halfStrip) :
    RiemannHypothesis :=
  riemannHypothesis_of_half_strip_limit F hF hFne
    (tendsto_of_close (tendsto_of_convergesOnSubstrips hG hlam) hclose)

/-- A function all of whose zeros are real gives, in the variable `s`, a function without zeros off the critical
line. -/
theorem ne_zero_of_real_zeros {T : ℂ → ℂ} (hT : ∀ w : ℂ, T w = 0 → w.im = 0) {c : ℂ} (hc : c ≠ 0) {σ : ℝ}
    (hσ : σ ≠ 0) {s : ℂ} (hs : s.re ≠ 1 / 2) : c * T ((σ : ℂ) * (-I * (s - 1 / 2))) ≠ 0 := by
  intro h
  have h0 := (mul_eq_zero.mp h).resolve_left hc
  have him := hT _ h0
  have e : ((σ : ℂ) * (-I * (s - 1 / 2))).im = -(σ * (s.re - 1 / 2)) := by simp
  rw [e] at him
  rcases mul_eq_zero.mp (neg_eq_zero.mp him) with h1 | h1
  · exact hσ h1
  · exact hs (by linarith)

open RH.ConnesVS Finset Matrix in
/-- **The door on Theorem 6.1.** At levels `k`, kernels `q k` of the special form whose lowest value is simple with
even eigenvector `ξ k` (the hypotheses of the sealed `RH.ConnesVS.theorem_6_1`); if the transforms of the `ξ k`,
rescaled, are differentiable on the half strip and close there to a family that converges to `Ξ` on closed substrips
(Fact 6.4), then RH holds. -/
theorem riemannHypothesis_of_theorem61_and_fact64
    (q : ℕ → ℤ → ℤ → ℝ) (a b : ℕ → ℤ → ℝ) (hq : ∀ k, SpecialQ (q k) (a k) (b k))
    (lamStar δ : ℕ → ℝ) (hδ : ∀ k, 0 < δ k) (ξ : ℕ → ℤ → ℝ) (hξ : ∀ k, Summable fun j => ξ k j ^ 2)
    (H1 : ∀ k (N : ℕ) (v : Idx N → ℝ), lamStar k * (v ⬝ᵥ v) ≤ v ⬝ᵥ trunc (q k) N *ᵥ v)
    (H2 : ∀ k (N : ℕ) (v : Idx N → ℝ), (∑ i, v i * ξ k i.1) = 0 →
      (lamStar k + δ k) * (v ⬝ᵥ v) ≤ v ⬝ᵥ trunc (q k) N *ᵥ v)
    (H3 : ∀ k, ∀ ε : ℝ, 0 < ε → ∃ (N : ℕ) (u : Idx N → ℝ), (∀ i, u i.neg = u i) ∧ u ⬝ᵥ u = 1 ∧
      ∑' j, (extZ u j - ξ k j) ^ 2 < ε ^ 2 ∧ u ⬝ᵥ trunc (q k) N *ᵥ u < lamStar k + ε)
    (hev : ∀ k j, ξ k (-j) = ξ k j) (hU : ∀ k, ∃ z₁ : ℂ, 0 < z₁.im ∧ ftl2 (ξ k) z₁ ≠ 0)
    (c : ℕ → ℂ) (hc : ∀ k, c k ≠ 0) (σ : ℕ → ℝ) (hσ : ∀ k, σ k ≠ 0)
    (hdiff : ∀ k, DifferentiableOn ℂ (fun s => c k * ftl2 (ξ k) ((σ k : ℂ) * (-I * (s - 1 / 2)))) halfStrip)
    (G : ℝ → ℂ → ℂ) (hG : ConvergesOnSubstrips G) (lam : ℕ → ℝ) (hlam : Tendsto lam atTop atTop)
    (hclose : TendstoLocallyUniformlyOn
      (fun k s => c k * ftl2 (ξ k) ((σ k : ℂ) * (-I * (s - 1 / 2))) - G (lam k) (-I * (s - 1 / 2)))
      0 atTop halfStrip) :
    RiemannHypothesis :=
  riemannHypothesis_of_fact64 G hG lam hlam
    (fun k s => c k * ftl2 (ξ k) ((σ k : ℂ) * (-I * (s - 1 / 2)))) hdiff
    (fun k _ hs => ne_zero_of_real_zeros
      (theorem_6_1 (hq k) (lamStar k) (δ k) (hδ k) (ξ k) (hξ k) (H1 k) (H2 k) (H3 k) (hev k) (hU k))
      (hc k) (hσ k) (ne_of_gt hs.1))
    hclose

end RH.Letter
