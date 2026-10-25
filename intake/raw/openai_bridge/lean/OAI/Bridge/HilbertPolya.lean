import OAI.Bridge.HalfFill
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.CStarAlgebra.Exponential

/-!
# Lemma A through OpenAI's machinery (2026-10-20)

Tom's finish: (1) the Brandt tower is self-adjoint at every level (Eichler, exact); (2) **Lemma A**:
the tower converges to the zeros; (3)–(4) the limit is self-adjoint and realizes the zeros. Here
OpenAI's proved chain does steps (3)–(4), and Lemma A is stated in OpenAI's own variable, the
`signal` (the Gaussian-smoothed inverse Mellin transform of `1/L(η, s)`, `HeckeSignal.signal`).

* **Born from Eichler, proved.** For a self-adjoint `A_k`, `exp(i t A_k)` is unitary
  (`Tower.evolution`, via `selfAdjoint.expUnitary`). So every tower matrix coefficient
  `⟪u, e^{i t A_k} v⟫` is bounded by `‖u‖‖v‖`, at every level and every time
  (`coefficient_bound`).
* **Lemma A, in OpenAI's variable.** At time `t = log x` the level-`k` coefficient is
  `∑_j ū_j v_j x^{iλ_j}` over the eigenvalues `λ_j` of `A_k`. The explicit formula writes
  `x^{−½−c}·signal(x)` as a sum of `x^{ρ−½}` over the zeros `ρ`. `LemmaA T η c` says the second is
  the limit in `k` of the first, with tower vectors of bounded norm and independent of `x`. So the
  eigenvalue `λ` matches `γ` in `ρ = ½ + iγ`.
* **No limit operator is needed.** The unitary bound is uniform in `k`, so it survives the limit
  (`signal_isBigO_of_lemmaA`). Strong-resolvent convergence, and self-adjointness of a limit
  operator, never enter: they are replaced by the uniform bound plus one identity.
* **OpenAI's chain does the rest.** The bound `signal = O(x^{½+c})` fills the probe pair at `½`
  (`HalfFill.probePair_of_signal_small`; mask and Euler clauses already filled with `χ = η`,
  `H = 1`). Then `ForceHalf.rh_of_probe_half` gives `β ≤ ½` and `ζ ≠ 0` on `Re s > ½`
  (`zeta_ne_zero_of_lemmaA`). The functional equation then gives Mathlib's `RiemannHypothesis`
  (`riemannHypothesis_of_lemmaA`).

Open: `LemmaA T η c` for every primitive `η` of OpenAI's Hecke family. It is exactly as strong as
the zero-freeness it gives: the signal bound at `½` is RH for the family.
-/

namespace OAI

noncomputable section
open Filter Asymptotics Topology
open scoped Classical InnerProductSpace

namespace Bridge.HilbertPolya
open SevenEighths SevenEighths.HeckeFamily SevenEighths.HeckeZeroSupremum SevenEighths.HeckeSignal
open Bridge.ForceHalf Bridge.HalfFill

/-- **The Brandt tower**: one self-adjoint operator per level (Eichler). -/
structure Tower (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] where
  A : ℕ → E →L[ℂ] E
  selfAdjoint : ∀ k, IsSelfAdjoint (A k)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- **Born, from Eichler.** The level-`k` evolution `exp(i t A_k)` is unitary. -/
def Tower.evolution (T : Tower E) (k : ℕ) (t : ℝ) : unitary (E →L[ℂ] E) :=
  selfAdjoint.expUnitary ⟨(t : ℂ) • T.A k,
    IsSelfAdjoint.smul (by rw [IsSelfAdjoint, Complex.star_def, Complex.conj_ofReal])
      (T.selfAdjoint k)⟩

theorem Tower.evolution_coe (T : Tower E) (k : ℕ) (t : ℝ) :
    (T.evolution k t : E →L[ℂ] E) = NormedSpace.exp (Complex.I • ((t : ℂ) • T.A k)) :=
  selfAdjoint.expUnitary_coe _

/-- **Every tower matrix coefficient is bounded by the vector norms**, at every level and time. -/
theorem coefficient_bound (T : Tower E) (k : ℕ) (t : ℝ) (u v : E) :
    ‖⟪u, (T.evolution k t : E →L[ℂ] E) v⟫_ℂ‖ ≤ ‖u‖ * ‖v‖ := by
  calc ‖⟪u, (T.evolution k t : E →L[ℂ] E) v⟫_ℂ‖
      ≤ ‖u‖ * ‖(T.evolution k t : E →L[ℂ] E) v‖ := norm_inner_le_norm _ _
    _ = ‖u‖ * ‖v‖ := by rw [Unitary.norm_map]

/-- **Lemma A for one character, in OpenAI's variable.** The signal of `η` at `x`, divided by
`x^{½+c}`, is the limit in `k` of tower matrix coefficients at time `log x`, with vectors of
bounded norm that do not depend on `x`. -/
def LemmaA (T : Tower E) (η : Character) (c : ℝ) : Prop :=
  ∃ (u v : ℕ → E) (B : ℝ), (∀ k, ‖u k‖ ≤ B ∧ ‖v k‖ ≤ B) ∧
    ∀ᶠ x in atTop, Tendsto (fun k => ((x ^ (1 / 2 + c) : ℝ) : ℂ) *
        ⟪u k, (T.evolution k (Real.log x) : E →L[ℂ] E) (v k)⟫_ℂ) atTop
      (𝓝 (signal η (fun _ => (1 : ℂ)) c x))

/-- **The unitary bound survives the limit.** Lemma A bounds OpenAI's signal by `x^{½+c}`. -/
theorem signal_isBigO_of_lemmaA {T : Tower E} {η : Character} {c : ℝ} (h : LemmaA T η c) :
    signal η (fun _ => (1 : ℂ)) c =O[atTop] (fun x : ℝ => x ^ (1 / 2 + c)) := by
  obtain ⟨u, v, B, hB, hlim⟩ := h
  apply IsBigO.of_bound (B * B)
  filter_upwards [hlim, eventually_ge_atTop (0 : ℝ)] with x hx hx0
  have hpos : 0 ≤ x ^ (1 / 2 + c) := Real.rpow_nonneg hx0 _
  rw [Real.norm_of_nonneg hpos]
  apply le_of_tendsto' hx.norm
  intro k
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hpos, mul_comm]
  apply mul_le_mul_of_nonneg_right _ hpos
  calc _ ≤ ‖u k‖ * ‖v k‖ := coefficient_bound T k _ _ _
    _ ≤ B * B := mul_le_mul (hB k).1 (hB k).2 (norm_nonneg _) ((norm_nonneg _).trans (hB k).1)

lemma rpow_isBigO_rpow_of_le {a b : ℝ} (hab : a ≤ b) :
    (fun x : ℝ => x ^ a) =O[atTop] (fun x : ℝ => x ^ b) := by
  apply IsBigO.of_bound 1
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _),
    Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _), one_mul]
  exact Real.rpow_le_rpow_of_exponent_le hx hab

/-- **Lemma A fills OpenAI's probe pair at `½`**, for every `ω ≥ 0`. -/
theorem probePair_of_lemmaA (T : Tower E) (c : ℝ)
    (h : ∀ η : Character, FiniteFourier.IsPrimitiveOnIdeals η.residue → LemmaA T η c)
    {ω σ : ℝ} (hω : 0 ≤ ω) : ProbePairAt (1 / 2) c ω σ :=
  probePair_of_signal_small fun η hp =>
    (signal_isBigO_of_lemmaA (h η hp)).trans (rpow_isBigO_rpow_of_le (by linarith))

/-- **Lemma A ⇒ `ζ ≠ 0` on `Re s > ½`, through OpenAI's chain.** -/
theorem zeta_ne_zero_of_lemmaA (T : Tower E) (c : ℝ)
    (h : ∀ η : Character, FiniteFourier.IsPrimitiveOnIdeals η.residue → LemmaA T η c)
    (s : ℂ) (hs : 1 / 2 < s.re) : riemannZeta s ≠ 0 :=
  rh_of_probePair_half (c := c) (fun hb => ⟨(beta - 1 / 2) / 2, 1, by linarith, by linarith,
    one_pos, probePair_of_lemmaA T c h (by linarith)⟩) s hs

/-- A zero with `Re s ≤ 0` is trivial or `0`; `ζ(0) = −½`, so it is trivial. -/
theorem trivial_of_zero_of_re_nonpos {s : ℂ} (hz : riemannZeta s = 0) (hre : s.re ≤ 0) :
    ∃ n : ℕ, s = -2 * (n + 1) := by
  set t := 1 - s with ht
  have hre' : 1 ≤ t.re := by simp [ht]; linarith
  have hs0 : s ≠ 0 := by rintro rfl; rw [riemannZeta_zero] at hz; norm_num at hz
  have ht1 : t ≠ 1 := by intro h; apply hs0; rw [ht] at h; linear_combination -h
  have htn : ∀ n : ℕ, t ≠ -n := by
    intro n h; have := congrArg Complex.re h; simp at this; linarith [n.cast_nonneg (α := ℝ)]
  -- `0 = ζ(s) = 2(2π)^{−t} Γ(t) cos(πt/2) ζ(t)` with `Re t ≥ 1`: only the cosine can vanish
  have hfe := riemannZeta_one_sub htn ht1
  rw [show 1 - t = s by rw [ht]; ring, hz] at hfe
  have h2π : (2 * (Real.pi : ℂ)) ^ (-t) ≠ 0 := by
    rw [Complex.cpow_ne_zero_iff_of_exponent_ne_zero]
    · exact mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
    · intro h; have := congrArg Complex.re h; simp at this; linarith
  have hcos : Complex.cos (Real.pi * t / 2) = 0 := by
    rcases mul_eq_zero.mp hfe.symm with h | h
    · rcases mul_eq_zero.mp h with h | h
      · rcases mul_eq_zero.mp h with h | h
        · rcases mul_eq_zero.mp h with h | h
          · norm_num at h
          · exact absurd h h2π
        · exact absurd h (Complex.Gamma_ne_zero htn)
      · exact h
    · exact absurd h (riemannZeta_ne_zero_of_one_le_re hre')
  obtain ⟨k, hk⟩ := Complex.cos_eq_zero_iff.mp hcos
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have htk : t = 2 * k + 1 := by
    apply mul_left_cancel₀ hπ
    linear_combination 2 * hk
  have hsk : s = -2 * k := by rw [ht] at htk; linear_combination -htk
  have hk0 : 0 < k := by
    rcases lt_trichotomy k 0 with h | h | h
    · have := congrArg Complex.re hsk
      simp at this
      have : (k : ℝ) < 0 := by exact_mod_cast h
      linarith
    · exact absurd (by rw [hsk, h]; simp) hs0
    · exact h
  refine ⟨(k - 1).toNat, ?_⟩
  have hn : ((k - 1).toNat : ℤ) = k - 1 := Int.toNat_of_nonneg (by omega)
  have hc : (((k - 1).toNat : ℕ) : ℂ) = (k : ℂ) - 1 := by
    have := congrArg (fun z : ℤ => (z : ℂ)) hn
    push_cast at this
    exact_mod_cast this
  rw [hsk, hc]; ring

/-- **Lemma A ⇒ RH**, in Mathlib's form. -/
theorem riemannHypothesis_of_lemmaA (T : Tower E) (c : ℝ)
    (h : ∀ η : Character, FiniteFourier.IsPrimitiveOnIdeals η.residue → LemmaA T η c) :
    RiemannHypothesis := by
  intro s hs htriv _
  have hzf := zeta_ne_zero_of_lemmaA T c h
  have hpos : 0 < s.re := by
    by_contra hn
    exact htriv (trivial_of_zero_of_re_nonpos hs (not_lt.mp hn))
  have hlt : s.re < 1 := by
    by_contra hn
    exact hzf s (by linarith [not_lt.mp hn]) hs
  have hnear := Bridge.DeBruijnLadder.near_line_of_zero_free hzf ⟨hs, hpos, hlt⟩
  have := abs_le.mp hnear
  linarith [this.1, this.2]

end Bridge.HilbertPolya

end

end OAI

#print axioms OAI.Bridge.HilbertPolya.coefficient_bound
#print axioms OAI.Bridge.HilbertPolya.signal_isBigO_of_lemmaA
#print axioms OAI.Bridge.HilbertPolya.zeta_ne_zero_of_lemmaA
#print axioms OAI.Bridge.HilbertPolya.riemannHypothesis_of_lemmaA
