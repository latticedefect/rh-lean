-- VENDORED from intake/raw/plans_2026-11-03/attack_curves/Rankin.lean@28098772 (whole file; commit 28098772, Rankin closure and weil_rh_of_hodge (RH for curves from a Hodge hypothesis)): the module laid out at Gate A as Plans.Nov03.Rankin, minus the
-- declarations frozen in [], namespaces {'RH.Plans.RHCurves': 'RH.RHCurves', 'RH.Plans.Horn': 'RH.Horn', 'RH.Plans.HornWick': 'RH.HornWick', 'RH.Plans.SheetSwap': 'RH.SheetSwap', 'RH.Plans.StepanovChase': 'RH.StepanovChase', 'RH.Plans.Screw': 'RH.Screw', 'RH.Plans.Companion': 'RH.Companion', 'RH.Plans.TriangleFamily': 'RH.TriangleFamily', 'RH.Plans.TriangleGeometric': 'RH.TriangleGeometric'} applied, node theorems renamed `_vendored`.
-- Generator: scripts/pipeline/vendor.py unit41. Do not edit; regenerate.
import Mathlib
import Definitions.Def_RH_WeilCS
import Vendor.Nov02.CastelnuovoSeveri

/-!
# Rankin's trick (the Deligne closure step), finite rank, in Lean (attack_curves, 2026-11-03)

If the power sums `Σ α_i^n` of finitely many complex numbers grow at most like `C M^n`, every `|α_i| ≤ M`.
This is the step that turns "trace of every power of Frobenius is `O(q^{n/2})`" into "every eigenvalue has
modulus `≤ √q`" (Deligne's tensor-power trick, here without the tensor power: the sharp constant comes from
the pole of the generating function being real-positive-blowing-up).  Pure Mathlib, standard axioms.
-/

namespace RH.AttackCurves

lemma re_div_one_sub_gt_vendored {w : ℂ} (hw : ‖w‖ < 1) : -(1/2:ℝ) < (w / (1 - w)).re := by
  have hn : w.re ^ 2 + w.im ^ 2 < 1 := by
    have : ‖w‖ ^ 2 < 1 := by nlinarith [norm_nonneg w]
    rw [Complex.sq_norm, Complex.normSq_apply] at this
    nlinarith
  have hpos : 0 < Complex.normSq (1 - w) := by
    rw [Complex.normSq_apply]; simp
    nlinarith [sq_nonneg (1 - w.re), sq_nonneg w.im]
  rw [Complex.div_re, ← add_div, lt_div_iff₀ hpos]
  rw [Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im]
  nlinarith

/-- Rankin's trick, finite rank: power sums bounded by `C M^n` force every `‖α i‖ ≤ M`. -/
theorem rankin_closure {ι : Type*} [Fintype ι] (α : ι → ℂ) (M C : ℝ) (hM : 0 < M)
    (h : ∀ n : ℕ, 1 ≤ n → ‖∑ i, α i ^ n‖ ≤ C * M ^ n) : ∀ i, ‖α i‖ ≤ M := by
  classical
  by_contra hcon
  push Not at hcon
  obtain ⟨i₁, hi₁⟩ := hcon
  obtain ⟨i₀, -, hmax⟩ :=
    Finset.exists_max_image Finset.univ (fun i => ‖α i‖) ⟨i₁, Finset.mem_univ _⟩
  set R := ‖α i₀‖ with hR
  have hRM : M < R := lt_of_lt_of_le hi₁ (hmax i₁ (Finset.mem_univ _))
  have hRpos : 0 < R := hM.trans hRM
  have hα0 : α i₀ ≠ 0 := by
    intro h0; rw [h0] at hR; simp at hR; linarith
  have hC : 0 ≤ C := by
    have h2 : 0 ≤ C * M := by simpa using le_trans (norm_nonneg _) (h 1 le_rfl)
    exact nonneg_of_mul_nonneg_left h2 hM
  have hq : M / R < 1 := (div_lt_one hRpos).2 hRM
  have hq0 : 0 ≤ M / R := by positivity
  set K : ℝ := C * ((M / R) * (1 - M / R)⁻¹) with hK
  have key : ∀ t : ℝ, 0 < t → t < 1 → t / (1 - t) - (Fintype.card ι : ℝ) / 2 ≤ K := by
    intro t ht0 ht1
    set z : ℂ := (t : ℂ) / α i₀ with hz
    have hzn : ‖z‖ = t / R := by
      rw [hz, norm_div, Complex.norm_real, Real.norm_of_nonneg ht0.le]
    have hw : ∀ i, ‖α i * z‖ < 1 := by
      intro i
      rw [norm_mul, hzn]
      calc ‖α i‖ * (t / R) ≤ R * (t / R) := by gcongr; exact hmax i (Finset.mem_univ _)
        _ = t := by field_simp
        _ < 1 := ht1
    have hs : HasSum (fun n : ℕ => ∑ i, (α i * z) * (α i * z) ^ n)
        (∑ i, (α i * z) * (1 - α i * z)⁻¹) :=
      hasSum_sum (fun i _ => (hasSum_geometric_of_norm_lt_one (hw i)).mul_left (α i * z))
    have hg : HasSum (fun n : ℕ => C * (M / R) * (M / R) ^ n) (C * (M / R) * (1 - M / R)⁻¹) :=
      (hasSum_geometric_of_lt_one hq0 hq).mul_left (C * (M / R))
    have hb : ∀ n : ℕ, ‖∑ i, (α i * z) * (α i * z) ^ n‖ ≤ C * (M / R) * (M / R) ^ n := by
      intro n
      have e : ∑ i, (α i * z) * (α i * z) ^ n = (∑ i, α i ^ (n+1)) * z ^ (n+1) := by
        rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro i _; ring
      rw [e, norm_mul, norm_pow, hzn]
      have hp : (M / R) ^ (n+1) = M ^ (n+1) * (1 / R) ^ (n+1) := by
        rw [div_eq_mul_one_div, mul_pow]
      calc ‖∑ i, α i ^ (n+1)‖ * (t / R) ^ (n+1) ≤ (C * M ^ (n+1)) * (t / R) ^ (n+1) := by
            gcongr; exact h (n+1) (by omega)
        _ ≤ (C * M ^ (n+1)) * (1 / R) ^ (n+1) := by
            gcongr
        _ = C * (M / R) ^ (n+1) := by rw [hp]; ring
        _ = C * (M / R) * (M / R) ^ n := by rw [pow_succ']; ring
    have hnorm := hs.norm_le_of_bounded hg hb
    have hre : (∑ i, (α i * z) * (1 - α i * z)⁻¹).re ≥
        t / (1 - t) - (Fintype.card ι : ℝ) / 2 := by
      rw [Complex.re_sum]
      have hi0 : α i₀ * z = (t : ℂ) := by
        rw [hz]; field_simp
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
      have h1 : ((α i₀ * z) * (1 - α i₀ * z)⁻¹).re = t / (1 - t) := by
        rw [hi0, ← div_eq_mul_inv, ← Complex.ofReal_one, ← Complex.ofReal_sub,
          ← Complex.ofReal_div]
        exact Complex.ofReal_re _
      have h2 : ∀ i ∈ Finset.univ.erase i₀, -(1/2:ℝ) ≤ ((α i * z) * (1 - α i * z)⁻¹).re := by
        intro i _
        have := re_div_one_sub_gt_vendored (hw i)
        rw [div_eq_mul_inv] at this
        exact this.le
      have h3 := Finset.sum_le_sum h2
      simp only [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i₀),
        Finset.card_univ, nsmul_eq_mul] at h3
      have hcard : ((Fintype.card ι - 1 : ℕ) : ℝ) ≤ Fintype.card ι := by
        exact_mod_cast Nat.sub_le _ _
      rw [h1]
      nlinarith
    calc t / (1 - t) - (Fintype.card ι : ℝ) / 2 ≤ _ := hre
      _ ≤ ‖∑ i, (α i * z) * (1 - α i * z)⁻¹‖ := Complex.re_le_norm _
      _ ≤ C * (M / R) * (1 - M / R)⁻¹ := hnorm
      _ = K := by rw [hK]; ring
  set N : ℝ := K + (Fintype.card ι : ℝ) / 2 + 1 with hN
  have hN1 : 1 ≤ N := by
    have : 0 ≤ K := by rw [hK]; positivity
    have : (0:ℝ) ≤ (Fintype.card ι : ℝ) / 2 := by positivity
    linarith
  have := key ((N + 1) / (N + 2)) (by positivity) (by rw [div_lt_one (by positivity)]; linarith)
  have e : (N + 1) / (N + 2) / (1 - (N + 1) / (N + 2)) = N + 1 := by
    field_simp; ring
  rw [e] at this
  linarith


/-- Ihara closure from trace growth: Frobenius eigenvalues `α i` closed under `α ↦ q/α`
(the functional equation) with all power sums `≤ C q^{n/2}` all lie on the circle `|α| = √q`. -/
theorem ihara_closure_of_trace_bound_vendored {ι : Type*} [Fintype ι] (α : ι → ℂ) (σ : ι → ι) (q C : ℝ)
    (hq : 0 < q) (hσ : ∀ i, α (σ i) * α i = q)
    (h : ∀ n : ℕ, 1 ≤ n → ‖∑ i, α i ^ n‖ ≤ C * (Real.sqrt q) ^ n) :
    ∀ i, ‖α i‖ = Real.sqrt q := by
  have hs : 0 < Real.sqrt q := Real.sqrt_pos.2 hq
  have hle := rankin_closure α (Real.sqrt q) C hs h
  intro i
  apply le_antisymm (hle i)
  have h1 := hle (σ i)
  have h2 : ‖α (σ i)‖ * ‖α i‖ = q := by
    rw [← norm_mul, hσ i]; simp [abs_of_pos hq]
  have h3 : Real.sqrt q * Real.sqrt q = q := Real.mul_self_sqrt hq.le
  by_contra hlt
  push Not at hlt
  nlinarith [mul_le_mul_of_nonneg_right h1 (norm_nonneg (α i)), mul_lt_mul_of_pos_left hlt hs]

/-- **Weil's theorem for a curve from the Hodge index on `X × X`, the Lefschetz trace formula and
Rankin's trick.**  `B` is the intersection form (symmetric bilinear), `f₁ f₂` the fibre classes, `Δ` the diagonal,
`Γ n` the graph of `Frob^n`; `α` the `2g` eigenvalues of Frobenius on `H¹`, closed under `α ↦ q/α`.
Hypotheses: the intersection numbers of `X × X`, the Lefschetz formula `Γ_n · Δ = q^n + 1 - Σ α_i^n` for every
`n ≥ 1`, and the Hodge index theorem. Conclusion: `|α_i| = √q` (the Riemann hypothesis for the curve). -/
theorem weil_rh_of_hodge_vendored {V : Type*} [AddCommGroup V] [Module ℝ V]
    {B : LinearMap.BilinForm ℝ V} (hsym : ∀ x y, B x y = B y x)
    {f₁ f₂ Δ : V} (Γ : ℕ → V) {g : ℝ} (hg : 0 < g) {q : ℝ} (hq : 0 < q)
    {ι : Type*} [Fintype ι] (α : ι → ℂ) (σ : ι → ι) (hσ : ∀ i, α (σ i) * α i = q)
    (h11 : B f₁ f₁ = 0) (h22 : B f₂ f₂ = 0) (h12 : B f₁ f₂ = 1)
    (hΔ1 : B Δ f₁ = 1) (hΔ2 : B Δ f₂ = 1) (hΔΔ : B Δ Δ = 2 - 2 * g)
    (hΓ1 : ∀ n, B (Γ n) f₁ = 1) (hΓ2 : ∀ n, B (Γ n) f₂ = q ^ n)
    (hΓΓ : ∀ n, B (Γ n) (Γ n) = q ^ n * (2 - 2 * g))
    (hLef : ∀ n : ℕ, 1 ≤ n → ((B (Γ n) Δ : ℝ) : ℂ) = (q : ℂ) ^ n + 1 - ∑ i, α i ^ n)
    (hH : RH.WeilCS.HodgeHyp B (f₁ + f₂)) :
    ∀ i, ‖α i‖ = Real.sqrt q := by
  apply ihara_closure_of_trace_bound_vendored α σ q (2 * g) hq hσ
  intro n hn
  have hb := RH.WeilCS.weil_bound_vendored hsym (Γ := Γ n) hg h11 h22 h12 hΔ1 hΔ2 hΔΔ (hΓ1 n)
    (q := q ^ n) (hΓ2 n) (hΓΓ n) rfl hH
  have hsum : (∑ i, α i ^ n) = (((q ^ n + 1 - B (Γ n) Δ : ℝ)) : ℂ) := by
    have := hLef n hn
    push_cast
    linear_combination this
  rw [hsum, Complex.norm_real, Real.norm_eq_abs]
  have hsq : (Real.sqrt q ^ n) ^ 2 = q ^ n := by
    rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt hq.le]
  have hpos : 0 ≤ 2 * g * Real.sqrt q ^ n := by positivity
  have h2 : (q ^ n + 1 - B (Γ n) Δ) ^ 2 ≤ (2 * g * Real.sqrt q ^ n) ^ 2 := by
    calc (q ^ n + 1 - B (Γ n) Δ) ^ 2 = (B (Γ n) Δ - q ^ n - 1) ^ 2 := by ring
      _ ≤ 4 * g ^ 2 * q ^ n := hb
      _ = (2 * g * Real.sqrt q ^ n) ^ 2 := by rw [mul_pow, hsq]; ring
  have := abs_le_of_sq_le_sq' h2 hpos
  rw [abs_le]
  constructor <;> nlinarith [this.1, this.2]

/-- Converse (finite rank): if all `|α i| = √q`, every power sum is `≤ (#modes) q^{n/2}`.  So for finite rank
"all Weil bounds `|Σ α_i^n| ≤ C q^{n/2}`" and "RH for the curve" are the same statement. -/
theorem trace_bound_of_closed_vendored {ι : Type*} [Fintype ι] (α : ι → ℂ) (q : ℝ)
    (hα : ∀ i, ‖α i‖ = Real.sqrt q) (n : ℕ) :
    ‖∑ i, α i ^ n‖ ≤ (Fintype.card ι : ℝ) * (Real.sqrt q) ^ n := by
  calc ‖∑ i, α i ^ n‖ ≤ ∑ i, ‖α i ^ n‖ := norm_sum_le _ _
    _ = ∑ _i : ι, (Real.sqrt q) ^ n := by simp [norm_pow, hα]
    _ = _ := by simp

/-- The finite-rank equivalence: closure of the whole Frobenius spectrum iff the trace bound for all powers. -/
theorem closed_iff_trace_bound_vendored {ι : Type*} [Fintype ι] (α : ι → ℂ) (σ : ι → ι) (q : ℝ)
    (hq : 0 < q) (hσ : ∀ i, α (σ i) * α i = q) :
    (∀ i, ‖α i‖ = Real.sqrt q) ↔
      ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → ‖∑ i, α i ^ n‖ ≤ C * (Real.sqrt q) ^ n :=
  ⟨fun h => ⟨_, fun n _ => trace_bound_of_closed_vendored α q h n⟩,
    fun ⟨C, h⟩ => ihara_closure_of_trace_bound_vendored α σ q C hq hσ h⟩

/-- Why trace bounds on compactly supported windows are blind to `Re ρ`: the autocorrelation
`A_g(t) = ∫ g(w) g(w+t) dw` vanishes for `|t| > 2a`, so the pairing `⟨g, Tr F_p^k g⟩ = 2 p^{k/2} A_g(k log p)` is
identically `0` for large `k`, whatever the zeros are. -/
theorem autocorr_vanishes_vendored {g : ℝ → ℝ} {a : ℝ} (hg : ∀ w, a < |w| → g w = 0) {t : ℝ}
    (ht : 2 * a < |t|) : ∫ w, g w * g (w + t) = 0 := by
  have : (fun w => g w * g (w + t)) = fun _ => 0 := by
    funext w
    by_cases hw : a < |w|
    · simp [hg w hw]
    · push Not at hw
      have h1 : a < |w + t| := by
        have := abs_sub_abs_le_abs_sub t (-w)
        rw [abs_neg, sub_neg_eq_add, add_comm] at this
        linarith
      simp [hg (w + t) h1]
  rw [this]; simp

/-- Bounded power sums do not force closure once the rank exceeds the range of `n`: the `K` points `R ω^j`
(`ω` a primitive `K`-th root of unity) have `Σ_j (R ω^j)^n = 0` for `0 < n < K`, while `|R ω^j| = R` is arbitrary.
(The finite theorem `rankin_closure` needs the bound for ALL `n`; windows only see `n ≲ a / log p`.) -/
theorem power_sum_vanishes_roots_of_unity_vendored {K : ℕ} (hK : 2 ≤ K) {n : ℕ} (hn0 : 0 < n) (hnK : n < K) (R : ℂ) :
    ∑ j ∈ Finset.range K, (R * Complex.exp (2 * Real.pi * Complex.I / K) ^ j) ^ n = 0 := by
  have hprim := Complex.isPrimitiveRoot_exp K (by omega)
  have hne : (Complex.exp (2 * Real.pi * Complex.I / K)) ^ n ≠ 1 :=
    hprim.pow_ne_one_of_pos_of_lt hn0.ne' hnK
  have : ∑ j ∈ Finset.range K, (R * Complex.exp (2 * Real.pi * Complex.I / K) ^ j) ^ n
      = R ^ n * ∑ j ∈ Finset.range K, ((Complex.exp (2 * Real.pi * Complex.I / K)) ^ n) ^ j := by
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _
    rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm j n]
  rw [this, geom_sum_eq hne, ← pow_mul, mul_comm n K, pow_mul, hprim.pow_eq_one]
  simp

end RH.AttackCurves
