import Mathlib
import BrandtBridge.BrandtTower
import BrandtBridge.LevelFull
import BrandtBridge.BrandtProbe
import BrandtBridge.StripLevel
import BrandtBridge.ForwardZeros

/-!
# A Brandt row is a strip level; the Brandt forward levels decide `T.L` (clean port, work package C6)

Port of `openai-math/lean/OAI/Bridge/BrandtProbe/StripRow.lean` (O2.3, O5.5). A `RowFamily B T.toTarget` with a
`DualRow` at a prime level, for a `StripTarget T`, gives at its principal row a `StripLevel T`: the spectral level
data (`exists_level_full`), Deuring's window (`RowFamily.window`), the dual with its window vanishing and growth
bound (`DualRow`), and the Fricke identity. Then `strip_tendsto` and the Hurwitz statements of `ForwardZeros.lean`
apply.

Differences from the original, forced by the abstraction:
* `StripTarget.a_zero : T.a 0 = 0` is **derived** (no extra hypothesis): `Σ a(n) e^{−πnτ} = f(τ)/6` tends to `a 0`
  as `τ → ∞` by dominated convergence, and to `0` because the pair is strong (`f₀ = 0`, `f(x) = O(x⁻¹)`).
  It replaces OpenAI's `normFiberCoeff_zero`.
* The principal row's photon-freeness is not in `RowFamily` (the clean `photon_free` is for `r ≠ principal` only),
  so `exists_stripLevel_principal` takes the extra hypothesis `hP : B.ip (photon B.H) (F.rowVec F.principal) = 0`,
  and `brandt_rows_zeroFree_iff` takes it for every level (`hP : ∀ k, …`).
* `hη : η.residue ≠ 1` is `T.strong`, already in the target.
* `brandt_rows_zeroFree_iff` takes `hL2 : T.L 2 ≠ 0` (see `ForwardZeros.lean`).
-/

namespace BrandtBridge

noncomputable section
open Filter Topology Complex Real Matrix

namespace Bridge.CMStrip

/-- **`a 0 = 0`.** The coefficient at `0` of a strong target vanishes (derived from `theta_eq` and `f₀ = 0`). -/
lemma StripTarget.a_zero (T : StripTarget) : T.a 0 = 0 := by
  have hsum1 := T.theta_eq 1 one_pos
  have hs1 : Summable (fun n : ℕ => T.a n * ((Real.exp (-π * n * 1) : ℝ) : ℂ)) := hsum1.summable
  have hs1' : Summable (fun n : ℕ => ‖T.a n * ((Real.exp (-π * n * 1) : ℝ) : ℂ)‖) := hs1.norm
  have hlim : Tendsto (fun τ : ℝ => ∑' n : ℕ, T.a n * ((Real.exp (-π * n * τ) : ℝ) : ℂ)) atTop
      (𝓝 (∑' n : ℕ, (if n = 0 then T.a 0 else 0))) := by
    refine tendsto_tsum_of_dominated_convergence hs1' (fun n => ?_) ?_
    · rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp
      · have hn' : (0 : ℝ) < n := by exact_mod_cast hn
        have h1 : Tendsto (fun τ : ℝ => Real.exp (-π * n * τ)) atTop (𝓝 0) := by
          apply Real.tendsto_exp_atBot.comp
          have : 0 < π * n := by positivity
          have h2 : Tendsto (fun τ : ℝ => (-(π * n)) * τ) atTop atBot :=
            tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos this)
          refine h2.congr (fun τ => ?_)
          ring
        have h3 := (Complex.continuous_ofReal.tendsto 0).comp h1
        have h4 := h3.const_mul (T.a n)
        simpa [Function.comp_def, Nat.pos_iff_ne_zero.mp hn] using h4
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with τ hτ n
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
      apply Real.exp_le_exp.mpr
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      have : 0 ≤ π * n := by positivity
      nlinarith
  have hf : Tendsto T.pair.f atTop (𝓝 0) := by
    have h := T.pair.hf_top (-1)
    rw [T.strong.hf₀] at h
    have h2 : Tendsto (fun x : ℝ => x ^ (-1 : ℝ)) atTop (𝓝 0) := by
      simpa using tendsto_rpow_neg_atTop (one_pos : (0 : ℝ) < 1)
    have := h.trans_tendsto h2
    simpa using this
  have hlim2 : Tendsto (fun τ : ℝ => ∑' n : ℕ, T.a n * ((Real.exp (-π * n * τ) : ℝ) : ℂ)) atTop (𝓝 0) := by
    have h6 : Tendsto (fun τ : ℝ => (6 : ℂ)⁻¹ * T.pair.f τ) atTop (𝓝 0) := by
      simpa using hf.const_mul ((6 : ℂ)⁻¹)
    refine h6.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with τ hτ
    exact (T.theta_eq τ hτ).tsum_eq.symm
  have := tendsto_nhds_unique hlim hlim2
  simpa using this

end Bridge.CMStrip

namespace Bridge.BrandtProbe
open Bridge.BrandtTower Bridge.CMStrip

variable {p : ℕ} {B : BrandtTower p} {T : StripTarget}

/-- **O2.3** The principal row of a row family for a strip target is a `StripLevel T`, with the row's coefficients
at every index and the row's dual. Extra hypothesis versus OpenAI: `hP`, the principal row is photon-free. -/
theorem exists_stripLevel_principal (F : RowFamily B T.toTarget) (Dl : DualRow F) (hH : 0 < B.H)
    (hP : B.ip (photon B.H) (F.rowVec F.principal) = 0)
    (hmass : F.cuspMass F.principal = 6) (hc : F.c = 6) (hN : 0 < F.N) :
    ∃ L : StripLevel T, L.c = 6 ∧ L.N = F.N ∧ L.q = Dl.q ∧ L.D = Dl.D F.principal ∧
      ∀ n, L.coeff n = F.coeff F.principal n := by
  classical
  have hcusp : B.cusp (F.rowVec F.principal) = F.rowVec F.principal := by
    simp [BrandtTower.cusp, BrandtTower.photonCoeff, hP]
  have hmass' : (B.ip (F.rowVec F.principal) (F.rowVec F.principal)).re = 6 := by
    have h := hmass
    unfold RowFamily.cuspMass RowFamily.cuspRow at h
    rwa [hcusp] at h
  obtain ⟨L₀, h0, hL⟩ := B.exists_level_full hH (F.rowVec F.principal) hP hmass'
  have hcoef : ∀ n, L₀.coeff n = F.coeff F.principal n := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [h0]
      have h := F.window F.principal 0 hN
      rw [F.principal_target] at h
      simp only [RowFamily.coeff]
      rw [h]
      have : T.toTarget.a 0 = 0 := T.a_zero
      rw [this, mul_zero]
    · rw [hL n hn]
      rfl
  have hwin : ∀ n, n < F.N → L₀.coeff n = (6 : ℂ) * T.a n := by
    intro n hn
    rw [hcoef n]
    have h := F.window F.principal n hn
    rw [F.principal_target, hc] at h
    exact h
  have e : L₀.coeff = fun n => B.ip (F.rowVec F.principal) (B.T n *ᵥ F.rowVec F.principal) := funext hcoef
  refine ⟨{ toLevelOf := { toLevel := L₀, c := 6, c_ne := by norm_num, N := F.N, cm_window := hwin },
            D := Dl.D F.principal, q := Dl.q, q_pos := Dl.q_pos,
            dual_window := Dl.dual_window _, dual_bound := Dl.dual_bound _, fricke := ?_ },
          rfl, rfl, rfl, rfl, hcoef⟩
  intro y hy
  have h := Dl.fricke F.principal y hy
  show Theta.theta L₀.coeff Dl.q (1 / y) = -((y : ℂ) ^ 2) * Theta.theta (Dl.D F.principal) Dl.q y
  rw [e]
  exact h

/-- **O5.5** Over a family of Brandt levels (one row family and dual per level, `q_k → ∞`,
`N_k/(√q_k log q_k) → ∞`), `T.L` is zero-free on `Re s > θ` iff the forward Brandt levels are eventually zero-free on
every compact of `Re s > θ`; the levels are the strip levels of O2.3, with the rows' coefficients. Extra hypotheses
versus OpenAI: `hP` (principal rows photon-free) and `hL2 : T.L 2 ≠ 0`. -/
theorem brandt_rows_zeroFree_iff (hL2 : T.L 2 ≠ 0) {pk : ℕ → ℕ} (Bk : ∀ k, BrandtTower (pk k))
    (Fk : ∀ k, RowFamily (Bk k) T.toTarget) (Dk : ∀ k, DualRow (Fk k)) (hH : ∀ k, 0 < (Bk k).H)
    (hP : ∀ k, (Bk k).ip (photon (Bk k).H) ((Fk k).rowVec (Fk k).principal) = 0)
    (hmass : ∀ k, (Fk k).cuspMass (Fk k).principal = 6) (hc : ∀ k, (Fk k).c = 6) (hN : ∀ k, 0 < (Fk k).N)
    (hq : Tendsto (fun k => (Dk k).q) atTop atTop)
    (hNlog : Tendsto (fun k => ((Fk k).N : ℝ) / (Real.sqrt (Dk k).q * Real.log (Dk k).q)) atTop atTop)
    {θ : ℝ} (hθ : 1 / 2 ≤ θ) :
    ∃ levels : ℕ → StripLevel T,
      (∀ k, (levels k).c = 6 ∧ (levels k).N = (Fk k).N ∧ (levels k).q = (Dk k).q ∧
        ∀ n, (levels k).coeff n = (Fk k).coeff (Fk k).principal n) ∧
      ((∀ s : ℂ, θ < s.re → T.L s ≠ 0) ↔
        ∀ K ⊆ {s : ℂ | θ < s.re}, IsCompact K → ∀ᶠ k in atTop, ∀ z ∈ K, (levels k).F z ≠ 0) := by
  classical
  have hex := fun k => exists_stripLevel_principal (Fk k) (Dk k) (hH k) (hP k) (hmass k) (hc k) (hN k)
  choose levels hlev using hex
  refine ⟨levels, fun k => ⟨(hlev k).1, (hlev k).2.1, (hlev k).2.2.1, (hlev k).2.2.2.2⟩, ?_⟩
  have hc' : ∀ k, (levels k).c = 6 := fun k => (hlev k).1
  have hq' : Tendsto (fun k => (levels k).q) atTop atTop := by
    simpa only [fun k => (hlev k).2.2.1] using hq
  have hNlog' : Tendsto (fun k => ((levels k).N : ℝ) / (Real.sqrt (levels k).q * Real.log (levels k).q))
      atTop atTop := by
    simpa only [fun k => (hlev k).2.2.1, fun k => (hlev k).2.1] using hNlog
  exact CMStrip.strip_zeroFree_iff_at hL2 levels hc' hq' hNlog' hθ

end Bridge.BrandtProbe

end

end BrandtBridge

#print axioms BrandtBridge.Bridge.CMStrip.StripTarget.a_zero
#print axioms BrandtBridge.Bridge.BrandtProbe.exists_stripLevel_principal
#print axioms BrandtBridge.Bridge.BrandtProbe.brandt_rows_zeroFree_iff
