import Mathlib
import Theorems.Thm_RH_ConnesVS_theorem_6_1
import Theorems.Thm_RH_Hurwitz_hurwitz_ne_zero
import Theorems.Thm_RH_Thesis_Xi_xi_zero_iff
import Theorems.Thm_RH_Shot_riemannZeta_ne_zero_of_real
import Theorems.Thm_RH_FoldOrbits_rh_iff_strip
import Theorems.Thm_RH_Thesis_PhotonFree_zeta_ne_zero_of_photonFree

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

/-- The paper's Fact 6.2: `Ξ` is the transform of `k = ℰ(h)`, with the constant that the paper's own `h` and `ξ`
give: `ζ(s) · ∫ h(u) u^(s−1) du = ξ(s)/4`. Stated, not proved. -/
def Fact62 : Prop := ∀ t : ℝ, Xi t = 4 * mellinLine kRiemann t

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
rescaled and multiplied by functions `c k` without zeros on the half strip, are differentiable there and close to a
family that converges to `Ξ` on closed substrips (Fact 6.4), then RH holds. The factor `c k` is a function of `s`:
`ftl2` is the transform on `[0, 1]`, which differs from the centred transform by an exponential in `s`. -/
theorem riemannHypothesis_of_theorem61_and_fact64
    (q : ℕ → ℤ → ℤ → ℝ) (a b : ℕ → ℤ → ℝ) (hq : ∀ k, SpecialQ (q k) (a k) (b k))
    (lamStar δ : ℕ → ℝ) (hδ : ∀ k, 0 < δ k) (ξ : ℕ → ℤ → ℝ) (hξ : ∀ k, Summable fun j => ξ k j ^ 2)
    (H1 : ∀ k (N : ℕ) (v : Idx N → ℝ), lamStar k * (v ⬝ᵥ v) ≤ v ⬝ᵥ trunc (q k) N *ᵥ v)
    (H2 : ∀ k (N : ℕ) (v : Idx N → ℝ), (∑ i, v i * ξ k i.1) = 0 →
      (lamStar k + δ k) * (v ⬝ᵥ v) ≤ v ⬝ᵥ trunc (q k) N *ᵥ v)
    (H3 : ∀ k, ∀ ε : ℝ, 0 < ε → ∃ (N : ℕ) (u : Idx N → ℝ), (∀ i, u i.neg = u i) ∧ u ⬝ᵥ u = 1 ∧
      ∑' j, (extZ u j - ξ k j) ^ 2 < ε ^ 2 ∧ u ⬝ᵥ trunc (q k) N *ᵥ u < lamStar k + ε)
    (hev : ∀ k j, ξ k (-j) = ξ k j) (hU : ∀ k, ∃ z₁ : ℂ, 0 < z₁.im ∧ ftl2 (ξ k) z₁ ≠ 0)
    (c : ℕ → ℂ → ℂ) (hc : ∀ k, ∀ s ∈ halfStrip, c k s ≠ 0) (σ : ℕ → ℝ) (hσ : ∀ k, σ k ≠ 0)
    (hdiff : ∀ k, DifferentiableOn ℂ (fun s => c k s * ftl2 (ξ k) ((σ k : ℂ) * (-I * (s - 1 / 2)))) halfStrip)
    (G : ℝ → ℂ → ℂ) (hG : ConvergesOnSubstrips G) (lam : ℕ → ℝ) (hlam : Tendsto lam atTop atTop)
    (hclose : TendstoLocallyUniformlyOn
      (fun k s => c k s * ftl2 (ξ k) ((σ k : ℂ) * (-I * (s - 1 / 2))) - G (lam k) (-I * (s - 1 / 2)))
      0 atTop halfStrip) :
    RiemannHypothesis :=
  riemannHypothesis_of_fact64 G hG lam hlam
    (fun k s => c k s * ftl2 (ξ k) ((σ k : ℂ) * (-I * (s - 1 / 2)))) hdiff
    (fun k s hs => ne_zero_of_real_zeros
      (theorem_6_1 (hq k) (lamStar k) (δ k) (hδ k) (ξ k) (hξ k) (H1 k) (H2 k) (H3 k) (hev k) (hU k))
      (hc k s hs) (hσ k) (ne_of_gt hs.1))
    hclose

/-! ### Closeness from a gap and a trial energy

The closeness of the ground state's transform to the approximant's is a statement about entire functions. It follows
from two numbers at each level: the gap `δ` above the lowest value `ε` of the form, and the excess `η` of the
approximant's energy over `ε`. A trial vector whose energy is within `η` of the bottom is within `√(η/δ)` of the
ground state, and a bounded transform carries that to the transforms. -/

section Gap

open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **The gap inequality.** For a symmetric form `B` with unit eigenvector `θ` of eigenvalue `ε` and gap `δ` on the
orthogonal complement of `θ`: the energy of any `v` above `ε ‖v‖²` is at least `δ` times the squared distance from
`v` to the line of `θ`. -/
theorem gap_closeness (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (hsymm : ∀ x y, B x y = B y x) {θ : E} (hθ : ‖θ‖ = 1)
    {ε δ : ℝ} (heig : ∀ w, B θ w = ε * ⟪θ, w⟫_ℝ)
    (hgap : ∀ w, ⟪θ, w⟫_ℝ = 0 → (ε + δ) * ‖w‖ ^ 2 ≤ B w w) (v : E) :
    δ * ‖v - ⟪θ, v⟫_ℝ • θ‖ ^ 2 ≤ B v v - ε * ‖v‖ ^ 2 := by
  have hθθ : ⟪θ, θ⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hθ]; norm_num
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = ⟪θ, v⟫_ℝ := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w : E, w = v - a • θ := ⟨_, rfl⟩
  rw [← ha, ← hw]
  have hw0 : ⟪θ, w⟫_ℝ = 0 := by rw [hw, inner_sub_right, inner_smul_right, hθθ, ← ha]; ring
  have hv : v = a • θ + w := by rw [hw]; abel
  have h1 : B θ w = 0 := by rw [heig, hw0, mul_zero]
  have h2 : B w θ = 0 := by rw [hsymm, h1]
  have h3 : B θ θ = ε := by rw [heig, hθθ, mul_one]
  have hB : B v v = a ^ 2 * ε + B w w := by
    rw [hv]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, h1, h2, h3]
    ring
  have hn : ‖v‖ ^ 2 = a ^ 2 + ‖w‖ ^ 2 := by
    rw [hv, norm_add_sq_real, norm_smul, inner_smul_left, hw0, hθ]
    simp
  have hg := hgap w hw0
  rw [hB, hn]
  nlinarith

/-- **A trial vector with energy near the bottom is near the ground state.** With gap `δ > 0`, a vector `v` of energy
at most `(ε + η) ‖v‖²` is within `√(η/δ) ‖v‖` of its component along `θ`. -/
theorem trial_close (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (hsymm : ∀ x y, B x y = B y x) {θ : E} (hθ : ‖θ‖ = 1)
    {ε δ η : ℝ} (hδ : 0 < δ) (hη : 0 ≤ η) (heig : ∀ w, B θ w = ε * ⟪θ, w⟫_ℝ)
    (hgap : ∀ w, ⟪θ, w⟫_ℝ = 0 → (ε + δ) * ‖w‖ ^ 2 ≤ B w w) {v : E}
    (hv : B v v ≤ (ε + η) * ‖v‖ ^ 2) :
    ‖v - ⟪θ, v⟫_ℝ • θ‖ ≤ Real.sqrt (η / δ) * ‖v‖ := by
  have h := gap_closeness B hsymm hθ heig hgap v
  have h2 : ‖v - ⟪θ, v⟫_ℝ • θ‖ ^ 2 ≤ (Real.sqrt (η / δ) * ‖v‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (div_nonneg hη hδ.le), div_mul_eq_mul_div, le_div_iff₀ hδ]
    nlinarith
  exact (abs_le_of_sq_le_sq' h2 (by positivity)).2

end Gap

/-- Functions bounded on `U` by numbers that tend to zero converge to zero locally uniformly on `U`. -/
theorem tendsto_zero_of_bound {f : ℕ → ℂ → ℂ} {U : Set ℂ} {m : ℕ → ℝ}
    (hb : ∀ k, ∀ s ∈ U, ‖f k s‖ ≤ m k) (hm : Tendsto m atTop (𝓝 0)) :
    TendstoLocallyUniformlyOn f 0 atTop U := by
  refine TendstoUniformlyOn.tendstoLocallyUniformlyOn ?_
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [hm.eventually (gt_mem_nhds hε)] with k hk s hs
  rw [Pi.zero_apply, dist_zero_left]
  exact lt_of_le_of_lt (hb k s hs) hk

open scoped InnerProductSpace in
/-- **The door with the closeness reduced to two numbers per level.** At each level `k`: a symmetric form `B k` on an
inner product space, with unit eigenvector `θ k` of eigenvalue `ε k` and gap `δ k > 0` on its orthogonal complement;
a trial vector `v k` of energy at most `(ε k + η k) ‖v k‖²`, not orthogonal to `θ k`; a transform `T k s`, linear in
the vector, bounded on the half strip by `Mbar k` times the norm, with the transform of `θ k` differentiable and
without zeros on the half strip (Theorem 6.1) and the transform of `v k` the letter's approximant at `lam k`. If the
approximants converge to `Ξ` on closed substrips (Fact 6.4) and `Mbar k · √(η k / δ k) · ‖v k‖ → 0`, RH holds. -/
theorem riemannHypothesis_of_gap_and_trial {E : ℕ → Type*} [∀ k, NormedAddCommGroup (E k)]
    [∀ k, InnerProductSpace ℝ (E k)]
    (B : ∀ k, E k →ₗ[ℝ] E k →ₗ[ℝ] ℝ) (hsymm : ∀ k x y, B k x y = B k y x)
    (θ : ∀ k, E k) (hθ : ∀ k, ‖θ k‖ = 1) (ε δ η : ℕ → ℝ) (hδ : ∀ k, 0 < δ k) (hη : ∀ k, 0 ≤ η k)
    (heig : ∀ k w, B k (θ k) w = ε k * ⟪θ k, w⟫_ℝ)
    (hgap : ∀ k w, ⟪θ k, w⟫_ℝ = 0 → (ε k + δ k) * ‖w‖ ^ 2 ≤ B k w w)
    (v : ∀ k, E k) (hv : ∀ k, B k (v k) (v k) ≤ (ε k + η k) * ‖v k‖ ^ 2)
    (hav : ∀ k, ⟪θ k, v k⟫_ℝ ≠ 0)
    (T : ∀ k, ℂ → E k →ₗ[ℝ] ℂ) (Mbar : ℕ → ℝ) (hM0 : ∀ k, 0 ≤ Mbar k)
    (hTbound : ∀ k, ∀ s ∈ halfStrip, ∀ g : E k, ‖T k s g‖ ≤ Mbar k * ‖g‖)
    (hTdiff : ∀ k, DifferentiableOn ℂ (fun s => T k s (θ k)) halfStrip)
    (hTne : ∀ k, ∀ s ∈ halfStrip, T k s (θ k) ≠ 0)
    (G : ℝ → ℂ → ℂ) (hG : ConvergesOnSubstrips G) (lam : ℕ → ℝ) (hlam : Tendsto lam atTop atTop)
    (hTv : ∀ k, ∀ s ∈ halfStrip, T k s (v k) = G (lam k) (-I * (s - 1 / 2)))
    (hsmall : Tendsto (fun k => Mbar k * (Real.sqrt (η k / δ k) * ‖v k‖)) atTop (𝓝 0)) :
    RiemannHypothesis := by
  refine riemannHypothesis_of_fact64 G hG lam hlam
    (fun k s => ((⟪θ k, v k⟫_ℝ : ℝ) : ℂ) * T k s (θ k))
    (fun k => (hTdiff k).const_mul _)
    (fun k s hs => mul_ne_zero (Complex.ofReal_ne_zero.mpr (hav k)) (hTne k s hs))
    (tendsto_zero_of_bound (fun k s hs => ?_) hsmall)
  have e : ((⟪θ k, v k⟫_ℝ : ℝ) : ℂ) * T k s (θ k) - G (lam k) (-I * (s - 1 / 2)) =
      -(T k s (v k - ⟪θ k, v k⟫_ℝ • θ k)) := by
    rw [← hTv k s hs, map_sub, map_smul, Complex.real_smul]
    ring
  rw [e, norm_neg]
  exact (hTbound k s hs _).trans (mul_le_mul_of_nonneg_left
    (trial_close (B k) (hsymm k) (hθ k) (hδ k) (hη k) (heig k) (hgap k) (hv k)) (hM0 k))

/-! ### Positivity at a level from one trial vector (Temple's inequality)

The same eigen-data give positivity of the form directly, with no limit: if the form has lowest eigenvalue `ε₁` with
eigenvector `θ` and is at least `ε₂` on the orthogonal complement, then `(A − ε₁)(A − ε₂) ≥ 0`, and a trial vector
`v` with `‖A v‖² ≤ ε₂ ⟪A v, v⟫` and `⟪A v, v⟫ < ε₂ ‖v‖²` forces `ε₁ ≥ 0`. The condition on `v` is in the graph norm
and at the scale of `ε₁` itself. -/

section Temple

open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Temple's inequality.** For a symmetric `A` with unit eigenvector `θ` of eigenvalue `ε₁ ≤ ε₂` and
`⟪A w, w⟫ ≥ ε₂ ‖w‖²` on the orthogonal complement of `θ`: `‖A v‖² − (ε₁ + ε₂) ⟪A v, v⟫ + ε₁ ε₂ ‖v‖² ≥ 0`. -/
theorem temple (A : E →ₗ[ℝ] E) (hsymm : ∀ x y, ⟪A x, y⟫_ℝ = ⟪x, A y⟫_ℝ) {θ : E} (hθ : ‖θ‖ = 1)
    {ε₁ ε₂ : ℝ} (heig : A θ = ε₁ • θ) (h12 : ε₁ ≤ ε₂)
    (hgap : ∀ w, ⟪θ, w⟫_ℝ = 0 → ε₂ * ‖w‖ ^ 2 ≤ ⟪A w, w⟫_ℝ) (v : E) :
    0 ≤ ‖A v‖ ^ 2 - (ε₁ + ε₂) * ⟪A v, v⟫_ℝ + ε₁ * ε₂ * ‖v‖ ^ 2 := by
  have hθθ : ⟪θ, θ⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hθ]; norm_num
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = ⟪θ, v⟫_ℝ := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w : E, w = v - a • θ := ⟨_, rfl⟩
  have hw0 : ⟪θ, w⟫_ℝ = 0 := by rw [hw, inner_sub_right, real_inner_smul_right, hθθ, ← ha]; ring
  have hv : v = a • θ + w := by rw [hw]; abel
  have hc : ⟪θ, A w⟫_ℝ = 0 := by rw [← hsymm, heig, real_inner_smul_left, hw0, mul_zero]
  have hc' : ⟪A w, θ⟫_ℝ = 0 := by rw [real_inner_comm]; exact hc
  have hAv : A v = (a * ε₁) • θ + A w := by rw [hv, map_add, map_smul, heig, smul_smul]
  have hn : ‖v‖ ^ 2 = a ^ 2 + ‖w‖ ^ 2 := by
    rw [hv, norm_add_sq_real, norm_smul, real_inner_smul_left, hw0, hθ, Real.norm_eq_abs, mul_one, sq_abs]
    ring
  have hq : ‖A v‖ ^ 2 = (a * ε₁) ^ 2 + ‖A w‖ ^ 2 := by
    rw [hAv, norm_add_sq_real, norm_smul, real_inner_smul_left, hc, hθ, Real.norm_eq_abs, mul_one, sq_abs]
    ring
  have hi : ⟪A v, v⟫_ℝ = a ^ 2 * ε₁ + ⟪A w, w⟫_ℝ := by
    rw [hAv, hv]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, hθθ, hw0, hc']
    ring
  have hg := hgap w hw0
  have hsq : 0 ≤ ‖A w - ε₂ • w‖ ^ 2 := sq_nonneg _
  rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at hsq
  rw [hq, hi, hn]
  nlinarith [mul_nonneg (sub_nonneg.mpr h12) (sub_nonneg.mpr hg)]

/-- **The bottom is nonnegative, from one trial vector.** With the data of `temple`, a vector `v` with
`⟪A v, v⟫ < ε₂ ‖v‖²` and `‖A v‖² ≤ ε₂ ⟪A v, v⟫` gives `0 ≤ ε₁`. -/
theorem bottom_nonneg_of_trial (A : E →ₗ[ℝ] E) (hsymm : ∀ x y, ⟪A x, y⟫_ℝ = ⟪x, A y⟫_ℝ) {θ : E}
    (hθ : ‖θ‖ = 1) {ε₁ ε₂ : ℝ} (heig : A θ = ε₁ • θ) (h12 : ε₁ ≤ ε₂)
    (hgap : ∀ w, ⟪θ, w⟫_ℝ = 0 → ε₂ * ‖w‖ ^ 2 ≤ ⟪A w, w⟫_ℝ) {v : E}
    (hρ : ⟪A v, v⟫_ℝ < ε₂ * ‖v‖ ^ 2) (hres : ‖A v‖ ^ 2 ≤ ε₂ * ⟪A v, v⟫_ℝ) : 0 ≤ ε₁ := by
  have h := temple A hsymm hθ heig h12 hgap v
  by_contra hneg
  rw [not_le] at hneg
  nlinarith [mul_pos (neg_pos.mpr hneg) (sub_pos.mpr hρ)]

/-- With a nonnegative bottom and the gap, the form is nonnegative on every vector. -/
theorem form_nonneg_of_bottom (A : E →ₗ[ℝ] E) (hsymm : ∀ x y, ⟪A x, y⟫_ℝ = ⟪x, A y⟫_ℝ) {θ : E}
    (hθ : ‖θ‖ = 1) {ε₁ ε₂ : ℝ} (heig : A θ = ε₁ • θ) (h1 : 0 ≤ ε₁) (h12 : ε₁ ≤ ε₂)
    (hgap : ∀ w, ⟪θ, w⟫_ℝ = 0 → ε₂ * ‖w‖ ^ 2 ≤ ⟪A w, w⟫_ℝ) (u : E) : 0 ≤ ⟪A u, u⟫_ℝ := by
  have hθθ : ⟪θ, θ⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hθ]; norm_num
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = ⟪θ, u⟫_ℝ := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w : E, w = u - a • θ := ⟨_, rfl⟩
  have hw0 : ⟪θ, w⟫_ℝ = 0 := by rw [hw, inner_sub_right, real_inner_smul_right, hθθ, ← ha]; ring
  have hu : u = a • θ + w := by rw [hw]; abel
  have hc : ⟪θ, A w⟫_ℝ = 0 := by rw [← hsymm, heig, real_inner_smul_left, hw0, mul_zero]
  have hc' : ⟪A w, θ⟫_ℝ = 0 := by rw [real_inner_comm]; exact hc
  have hAu : A u = (a * ε₁) • θ + A w := by rw [hu, map_add, map_smul, heig, smul_smul]
  have hi : ⟪A u, u⟫_ℝ = a ^ 2 * ε₁ + ⟪A w, w⟫_ℝ := by
    rw [hAu, hu]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, hθθ, hw0, hc']
    ring
  have hg := hgap w hw0
  rw [hi]
  nlinarith [sq_nonneg a, sq_nonneg ‖w‖, mul_nonneg (sq_nonneg a) h1, mul_nonneg (h1.trans h12) (sq_nonneg ‖w‖)]

end Temple

open scoped InnerProductSpace in
/-- **The door through Temple's inequality.** A family of symmetric operators `A i`, each with a unit eigenvector
`θ i` of eigenvalue `ε₁ i ≤ ε₂ i`, at least `ε₂ i` on its orthogonal complement, and a trial vector `v i` with
`⟪A v, v⟫ < ε₂ ‖v‖²` and `‖A v‖² ≤ ε₂ ⟪A v, v⟫`. If the Weil form of every window of zero pole moment is, up to any
`η > 0`, at least the form of some `A i` at some vector, then RH holds (on the sealed
`RH.Thesis.PhotonFree.zeta_ne_zero_of_photonFree`). -/
theorem riemannHypothesis_of_temple {ι : Type*} {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)]
    [∀ i, InnerProductSpace ℝ (E i)]
    (A : ∀ i, E i →ₗ[ℝ] E i) (hsymm : ∀ i x y, ⟪A i x, y⟫_ℝ = ⟪x, A i y⟫_ℝ)
    (θ : ∀ i, E i) (hθ : ∀ i, ‖θ i‖ = 1) (ε₁ ε₂ : ι → ℝ) (heig : ∀ i, A i (θ i) = ε₁ i • θ i)
    (h12 : ∀ i, ε₁ i ≤ ε₂ i)
    (hgap : ∀ i w, ⟪θ i, w⟫_ℝ = 0 → ε₂ i * ‖w‖ ^ 2 ≤ ⟪A i w, w⟫_ℝ)
    (v : ∀ i, E i) (hρ : ∀ i, ⟪A i (v i), v i⟫_ℝ < ε₂ i * ‖v i‖ ^ 2)
    (hres : ∀ i, ‖A i (v i)‖ ^ 2 ≤ ε₂ i * ⟪A i (v i), v i⟫_ℝ)
    (hrep : ∀ x : ℝ, 1 < x → ∀ g : ℝ → ℝ, RH.Thesis.IsWindow x g → RH.Thesis.poleMoment g = 0 →
      ∀ η : ℝ, 0 < η → ∃ (i : ι) (u : E i), ⟪A i u, u⟫_ℝ ≤ RH.Thesis.weilForm x g + η) :
    RiemannHypothesis := by
  have hPF : RH.Thesis.PhotonFree.PhotonFreePositivity := by
    intro x hx g hg hp
    refine le_of_forall_pos_le_add fun η hη => ?_
    obtain ⟨i, u, hu⟩ := hrep x hx g hg hp η hη
    have h1 := bottom_nonneg_of_trial (A i) (hsymm i) (hθ i) (heig i) (h12 i) (hgap i) (hρ i) (hres i)
    have h2 := form_nonneg_of_bottom (A i) (hsymm i) (hθ i) (heig i) h1 (h12 i) (hgap i) u
    linarith
  exact rh_of_xi_ne_zero_halfStrip fun s hs h0 =>
    RH.Thesis.PhotonFree.zeta_ne_zero_of_photonFree hPF s hs.1 ((RH.Thesis.Xi.xi_zero_iff s).mp h0).1

/-! ### The pointwise door: one level, one point, no limit

At a zero of `ζ` the transform of a function of the form `ℰ(f)` vanishes, because it is `ζ(s)` times the transform of
`f`. So if at a point `s` a function `F` is closer to such a transform than `|F(s)|`, then `ζ(s) ≠ 0`. The intake
`RH.Sections.zeta_ne_zero_of_close` is this statement for the sections spanned by the dilates of the periodized
Gaussian, in the norm of a strip. Here the section is any value of the form `ζ(s) · M`, and the comparison function is
the ground state of a level: no limit over levels and no convergence to `Ξ` enters. -/

/-- If `S = ζ(s) · M` and `F` is closer to `S` than its own size, then `ζ(s) ≠ 0`. -/
theorem zeta_ne_zero_of_close_at {s : ℂ} {F S M : ℂ} (hS : S = riemannZeta s * M) (h : ‖F - S‖ < ‖F‖) :
    riemannZeta s ≠ 0 := by
  intro hz
  rw [hS, hz, zero_mul, sub_zero] at h
  exact lt_irrefl _ h

/-- **The pointwise door at a level.** `T` the transform at the point `s`, bounded by `Mbar` times the norm; `v` a
trial vector whose transform, up to a tail `τ`, is `ζ(s) · M`; `θ` any vector and `a` a real number. If
`Mbar · ‖v − aθ‖ + |τ| < |a · Tθ|`, then `ζ(s) ≠ 0`. -/
theorem zeta_ne_zero_of_level_close {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (T : E →ₗ[ℝ] ℂ) {Mbar : ℝ} (hT : ∀ g, ‖T g‖ ≤ Mbar * ‖g‖) (θ v : E) (a : ℝ) {s : ℂ} {M τ : ℂ}
    (hsec : T v + τ = riemannZeta s * M)
    (h : Mbar * ‖v - a • θ‖ + ‖τ‖ < ‖(a : ℂ) * T θ‖) : riemannZeta s ≠ 0 := by
  refine zeta_ne_zero_of_close_at (F := (a : ℂ) * T θ) hsec ?_
  have e : (a : ℂ) * T θ - (T v + τ) = -(T (v - a • θ)) - τ := by
    rw [map_sub, map_smul, Complex.real_smul]; ring
  rw [e]
  calc ‖-(T (v - a • θ)) - τ‖ ≤ ‖-(T (v - a • θ))‖ + ‖τ‖ := norm_sub_le _ _
    _ = ‖T (v - a • θ)‖ + ‖τ‖ := by rw [norm_neg]
    _ ≤ Mbar * ‖v - a • θ‖ + ‖τ‖ := by gcongr; exact hT _
    _ < _ := h

open scoped InnerProductSpace in
/-- **The pointwise door from a gap and a trial energy.** With the eigen-data of `trial_close` (a simple bottom `ε`
with eigenvector `θ`, gap `δ`, a trial vector `v` of energy at most `(ε + η)‖v‖²`) and a transform at `s` bounded by
`Mbar`: if the trial vector's transform is `ζ(s) · M` up to a tail `τ` and
`Mbar · √(η/δ) · ‖v‖ + |τ| < |⟨θ, v⟩ · Tθ|`, then `ζ(s) ≠ 0`. -/
theorem zeta_ne_zero_of_gap_trial_at {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (hsymm : ∀ x y, B x y = B y x) {θ : E} (hθ : ‖θ‖ = 1)
    {ε δ η : ℝ} (hδ : 0 < δ) (hη : 0 ≤ η) (heig : ∀ w, B θ w = ε * ⟪θ, w⟫_ℝ)
    (hgap : ∀ w, ⟪θ, w⟫_ℝ = 0 → (ε + δ) * ‖w‖ ^ 2 ≤ B w w) {v : E}
    (hv : B v v ≤ (ε + η) * ‖v‖ ^ 2)
    (T : E →ₗ[ℝ] ℂ) {Mbar : ℝ} (hM0 : 0 ≤ Mbar) (hT : ∀ g, ‖T g‖ ≤ Mbar * ‖g‖) {s : ℂ} {M τ : ℂ}
    (hsec : T v + τ = riemannZeta s * M)
    (h : Mbar * (Real.sqrt (η / δ) * ‖v‖) + ‖τ‖ < ‖((⟪θ, v⟫_ℝ : ℝ) : ℂ) * T θ‖) : riemannZeta s ≠ 0 := by
  refine zeta_ne_zero_of_level_close T hT θ v ⟪θ, v⟫_ℝ hsec (lt_of_le_of_lt ?_ h)
  have hd := trial_close B hsymm hθ hδ hη heig hgap hv
  gcongr

/-- If `ζ` has no zero with `½ < Re s < 1`, RH holds. -/
theorem rh_of_zeta_ne_zero_halfStrip (h : ∀ s ∈ halfStrip, riemannZeta s ≠ 0) : RiemannHypothesis :=
  rh_of_xi_ne_zero_halfStrip fun s hs h0 => h s hs ((RH.Thesis.Xi.xi_zero_iff s).mp h0).1

/-- **RH, pointwise.** RH iff at every point of the half strip some `F` is closer to some `S = ζ(s) · M` than its own
size. The pair may depend on the point, so this is RH said again; the route's content is in taking `F` and `S` from one
level for a whole region. -/
theorem rh_iff_pointwise :
    RiemannHypothesis ↔ ∀ s ∈ halfStrip, ∃ F S M : ℂ, S = riemannZeta s * M ∧ ‖F - S‖ < ‖F‖ := by
  constructor
  · intro hRH s hs
    have hz : riemannZeta s ≠ 0 := by
      intro h0
      have hre := hRH s h0 (by
        rintro ⟨n, rfl⟩
        have h1 := hs.1
        have e : ((-2 : ℂ) * ((n : ℂ) + 1)).re = -2 * ((n : ℝ) + 1) := by simp
        rw [e] at h1
        have := Nat.cast_nonneg (α := ℝ) n
        linarith) (by
        intro h1; have := hs.2; rw [h1] at this; simp at this)
      have := hs.1
      linarith
    exact ⟨riemannZeta s, riemannZeta s, 1, by ring, by simpa using hz⟩
  · intro h
    exact rh_of_zeta_ne_zero_halfStrip fun s hs => by
      obtain ⟨F, S, M, hS, hlt⟩ := h s hs
      exact zeta_ne_zero_of_close_at hS hlt

/-! ### What real zeros give off the line

A function with only real zeros cannot be small off the real axis: for a product over real roots, the modulus at
`x + iy` is at least the modulus at `x`, and at least `|y|` to the number of roots. This is why the ground state's
transform (real zeros, Theorem 6.1) is a usable comparison function: its size off the line is bounded below by data on
the line. -/

/-- A product over real roots is at least as large at `z` as the product of the distances of `Re z` to the roots. -/
theorem prod_abs_re_le_norm {ι : Type*} (t : Finset ι) (r : ι → ℝ) (z : ℂ) :
    ∏ i ∈ t, |z.re - r i| ≤ ‖∏ i ∈ t, (z - (r i : ℂ))‖ := by
  rw [norm_prod]
  refine Finset.prod_le_prod (fun i _ => abs_nonneg _) fun i _ => ?_
  have := Complex.abs_re_le_norm (z - (r i : ℂ))
  simpa using this

/-- A product over real roots is at least `|Im z|` to the number of roots. -/
theorem abs_im_pow_le_norm {ι : Type*} (t : Finset ι) (r : ι → ℝ) (z : ℂ) :
    |z.im| ^ t.card ≤ ‖∏ i ∈ t, (z - (r i : ℂ))‖ := by
  rw [norm_prod, ← Finset.prod_const]
  refine Finset.prod_le_prod (fun i _ => abs_nonneg _) fun i _ => ?_
  have := Complex.abs_im_le_norm (z - (r i : ℂ))
  simpa using this

end RH.Letter
