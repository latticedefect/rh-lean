import Mathlib
import BrandtBridge.WeilWindow
import BrandtBridge.DualConductor

/-!
# The prime side of the level's own explicit formula (track L3, 2026-10-24)

Port of `openai-math/lean/OAI/Bridge/BrandtProbe/LevelLogDeriv.lean` to the Mathlib-only tree (2026-10-25).
OpenAI's `StripLevel η` is the clean `StripLevel T` (`T : StripTarget`), `etaCoeff η` is `etaCoeff T`. OpenAI's
`CMWindow.Level.coeff_one` (`S(1) = 6`, absent from the clean `Level.lean`) is ported here as
`Bridge.CMWindow.Level.coeff_one`.

For a `StripLevel T` with coefficients `a = L.coeff` (as the arithmetic function `levelArith`, `a 1 = 6 ≠ 0`, so the
Dirichlet inverse `a' = levelInv` exists and nothing is hypothesised about `a 1`):

* **Right half-plane** (`logDeriv_F_eq_vonMangoldt`, `_of_gt`, `_levelInv`): `F'/F (s) = −Σ Λ_a(n) n^{−s}` with
  `Λ_a = vonMangoldtOf a a' = (a · log) ⋆ a'`, for `Re s > 5/2` when the inverse's series is summable at `s`
  (hypothesis `hsum'`), and unconditionally for `Re s > 9/2` (`LSeriesSummable_levelInverse`: from
  `inverse_window_bound_of_le`, `C = m = 6`, `‖a' n‖ ≤ C' n^{7/2}`). Pieces: `LSeries_mul_inverse`
  (`LSeries a · LSeries a' = 1`), `logDeriv_LSeries_eq_neg_vonMangoldtOf` (generic), `logDeriv_F_eq_logDeriv_LSeries`
  (the constant `c⁻¹` cancels).
* **On the window** (`logDeriv_F_eq_vonMangoldt_window`, `logDeriv_F_add_eta_eq`): by `vonMangoldtOf_window` the
  coefficients `Λ_a(n)` for `n < N` are `Λ_η(n)`, `L(η)`'s own von Mangoldt coefficients. Exact form:
  `F'/F = −Σ_{n<N} Λ_η(n) n^{−s} − Σ_{n≥N} Λ_a(n) n^{−s}`; equivalently `F'/F + LSeries Λ_η = −LSeries (Λ_a − Λ_η)`
  (the difference carries a **minus** sign), with `Λ_a − Λ_η = 0` below `N`.
* **Left half-plane / dual side.** The conductor term and the Gamma factors of `F'/F` on `Re s < −1/2` are
  `FreeItems.logDeriv_F_conductor` (not duplicated). The dual analogue of the von Mangoldt identity is **not**
  available as a Dirichlet series: `D` is not supported on multiples of its first nonzero index `N₀`, so
  `1 + R(w) = Σ_{n ≥ N₀} (D n/D N₀) (n/N₀)^{−w}` lives on the frequencies `log (n/N₀)` (positive rationals), where
  `ArithmeticFunction` has no Dirichlet convolution/inverse. What is proved (`logDeriv_LSeries_dual`) is the
  structural part: `1 + R` is differentiable on `Re w > 5/2` and
  `(LSeries D)'/(LSeries D) = −log N₀ + (1+R)'/(1+R)` where `LSeries D ≠ 0`.

These are the prime sides of the level's own explicit formula (L3): the right half-plane gives the level's von
Mangoldt series (`= Λ_η` on the window), the left half-plane the conductor term and the dual remainder. The residue
theorem joining them over a rectangle to the sum over the level's zeros (the `LevelZeroSum` of `VisibleZeros.lean`) is
not in Mathlib and is not attempted here.
-/

namespace BrandtBridge

noncomputable section
open Filter Topology Complex

namespace Bridge.CMWindow.Level

/-- `S(1) = Σ_f w_f λ_f(1) = Σ_f w_f = 6` (port of OpenAI's `CMWindow.Level.coeff_one`). -/
theorem coeff_one (L : Level) : L.coeff 1 = 6 := by
  unfold coeff
  simp only [L.lam_one, Complex.ofReal_one, mul_one]
  exact_mod_cast L.mass

end Bridge.CMWindow.Level

namespace Bridge.CMStrip
open Bridge.WeilWindow Bridge.CMWindow Theta

/-- The L-series of the unit arithmetic function is `1`. -/
lemma LSeries_arith_one (s : ℂ) : LSeries ⇑(1 : ArithmeticFunction ℂ) s = 1 := by
  have : (⇑(1 : ArithmeticFunction ℂ) : ℕ → ℂ) = LSeries.delta := by
    funext n
    simp [LSeries.delta, ArithmeticFunction.one_apply]
  rw [this, LSeries_delta]; rfl

lemma coe_vonMangoldtOf (a a' : ArithmeticFunction ℂ) :
    (⇑(vonMangoldtOf a a') : ℕ → ℂ) = LSeries.convolution (LSeries.logMul ⇑a) ⇑a' := by
  have h : (⇑(vonMangoldtOf a a') : ℕ → ℂ) = LSeries.convolution ⇑(ArithmeticFunction.pmul a logC) ⇑a' :=
    (ArithmeticFunction.coe_mul _ _).symm
  rw [h]
  congr 1
  funext n
  have hl : logC n = Complex.log n := by
    show ((Real.log n : ℝ) : ℂ) = _
    rw [Complex.natCast_log]
  rw [ArithmeticFunction.pmul_apply, hl, LSeries.logMul, mul_comm]

/-- **`LSeries a · LSeries a' = 1`** where both converge, for a Dirichlet inverse pair. -/
theorem LSeries_mul_inverse {a a' : ArithmeticFunction ℂ} (ha : a * a' = 1) {s : ℂ}
    (h : LSeriesSummable ⇑a s) (h' : LSeriesSummable ⇑a' s) :
    LSeries ⇑a s * LSeries ⇑a' s = 1 := by
  rw [← ArithmeticFunction.LSeries_mul' h h', ha]
  exact LSeries_arith_one s

/-- **The log-derivative of a Dirichlet series is minus the series of its von Mangoldt coefficients**
`Λ_a = (a · log) ⋆ a'` (generic form). -/
theorem logDeriv_LSeries_eq_neg_vonMangoldtOf {a a' : ArithmeticFunction ℂ} (ha : a * a' = 1)
    {s : ℂ} (hs : LSeries.abscissaOfAbsConv ⇑a < s.re) (hsum' : LSeriesSummable ⇑a' s) :
    logDeriv (LSeries ⇑a) s = -LSeries ⇑(vonMangoldtOf a a') s := by
  have hsa : LSeriesSummable ⇑a s := LSeriesSummable_of_abscissaOfAbsConv_lt_re hs
  have hprod := LSeries_mul_inverse ha hsa hsum'
  have hne : LSeries ⇑a s ≠ 0 := left_ne_zero_of_mul_eq_one hprod
  have hinv : LSeries ⇑a' s = (LSeries ⇑a s)⁻¹ := eq_inv_of_mul_eq_one_right hprod
  rw [logDeriv_apply, LSeries_deriv hs, coe_vonMangoldtOf,
    LSeries_convolution' (LSeriesSummable_logMul_of_lt_re hs) hsum', hinv]
  field_simp

variable {T : StripTarget}

namespace StripLevel

variable (L : StripLevel T)

/-- The level's coefficients as an arithmetic function (`coeff 0 = 0` by the `n^{3/2}` bound). -/
def levelArith : ArithmeticFunction ℂ := ⟨L.coeff, ThetaAux.a_zero L.norm_coeff_le⟩

@[simp] lemma levelArith_apply (n : ℕ) : L.levelArith n = L.coeff n := rfl

/-- `a 1 = 6`, so the Dirichlet inverse exists (derived, not assumed). -/
lemma levelArith_one : L.levelArith 1 = 6 := L.coeff_one

lemma levelArith_one_ne : L.levelArith 1 ≠ 0 := by rw [levelArith_one]; norm_num

/-- The level's Dirichlet inverse `a'` (it exists because `a 1 = 6 ≠ 0`). -/
def levelInv : ArithmeticFunction ℂ :=
  @ArithmeticFunction.dirichletInverse ℂ _ L.levelArith (invertibleOfNonzero L.levelArith_one_ne)

theorem levelArith_mul_levelInv : L.levelArith * L.levelInv = 1 :=
  @ArithmeticFunction.self_mul_dirichletInverse ℂ _ L.levelArith (invertibleOfNonzero L.levelArith_one_ne)

/-- The level's Dirichlet series converges absolutely on `Re s > 5/2`. -/
lemma abscissa_levelArith_lt {s : ℂ} (hs : 5 / 2 < s.re) :
    LSeries.abscissaOfAbsConv ⇑L.levelArith < s.re := by
  have hy : (5 / 2 : ℝ) < ((((5 / 2 : ℝ) + s.re) / 2 : ℝ) : ℂ).re := by
    rw [Complex.ofReal_re]; linarith
  have hsum : LSeriesSummable ⇑L.levelArith ((((5 / 2 : ℝ) + s.re) / 2 : ℝ) : ℂ) := by
    refine LSeriesSummable_of_le_const_mul_rpow (x := 5 / 2) hy ⟨6, fun n _ => ?_⟩
    have : (5 / 2 : ℝ) - 1 = 3 / 2 := by norm_num
    rw [this]; exact L.norm_coeff_le n
  refine lt_of_le_of_lt hsum.abscissaOfAbsConv_le ?_
  rw [Complex.ofReal_re]
  exact_mod_cast (by linarith : ((5 / 2 : ℝ) + s.re) / 2 < s.re)

end StripLevel

/-- **The Dirichlet inverse of the level has a polynomial bound** (`C ≤ m`: `6 ≤ 6`), hence converges absolutely on
`Re s > 9/2`. Any `a'` with `a * a' = 1` qualifies. -/
theorem LSeriesSummable_levelInverse (L : StripLevel T) {a' : ArithmeticFunction ℂ}
    (ha : L.levelArith * a' = 1) {s : ℂ} (hs : 9 / 2 < s.re) : LSeriesSummable ⇑a' s := by
  obtain ⟨C', hC', hb⟩ := BrandtBridge.Bridge.BrandtProbe.Window.inverse_window_bound_of_le (a := L.levelArith)
    ha (C := 6) (k := 3 / 2) (by norm_num) (fun n => L.norm_coeff_le n) (m := 6) (by norm_num)
    (by rw [StripLevel.levelArith_one]; norm_num) le_rfl
  refine LSeriesSummable_of_le_const_mul_rpow (x := 9 / 2) hs ⟨C', fun n _ => ?_⟩
  have : (9 / 2 : ℝ) - 1 = 3 / 2 + 2 := by norm_num
  rw [this]; exact hb n

/-- `F` and `LSeries coeff` have the same logarithmic derivative on `Re s > 5/2` (the constant `c⁻¹` cancels). -/
theorem logDeriv_F_eq_logDeriv_LSeries (L : StripLevel T) {s : ℂ} (hs : 5 / 2 < s.re) :
    logDeriv L.F s = logDeriv (LSeries ⇑L.levelArith) s := by
  have hev : L.F =ᶠ[𝓝 s] fun z => L.c⁻¹ * LSeries ⇑L.levelArith z := by
    have hopen : IsOpen {z : ℂ | 5 / 2 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [hopen.mem_nhds hs] with z hz
    exact L.F_eq_LSeries hz
  have hd : HasDerivAt (LSeries ⇑L.levelArith) (-LSeries (LSeries.logMul ⇑L.levelArith) s) s :=
    LSeries_hasDerivAt (L.abscissa_levelArith_lt hs)
  have hF : HasDerivAt L.F (L.c⁻¹ * -LSeries (LSeries.logMul ⇑L.levelArith) s) s :=
    (hd.const_mul L.c⁻¹).congr_of_eventuallyEq hev
  have hc := L.c_ne
  rw [logDeriv_apply, logDeriv_apply, hF.deriv, hd.deriv, hev.eq_of_nhds, mul_div_mul_left _ _ (inv_ne_zero hc)]

lemma arith_sub_apply {f g : ArithmeticFunction ℂ} (n : ℕ) : (f - g) n = f n - g n := by
  rw [sub_eq_add_neg, ArithmeticFunction.add_apply, ArithmeticFunction.neg_apply, sub_eq_add_neg]

/-- Splitting an L-series at a window: the first `N` terms are those of `W` (equal to `V` there), the rest is the
L-series of the tail. -/
lemma LSeries_split_window {V W : ℕ → ℂ} {s : ℂ} {N : ℕ} (hV : LSeriesSummable V s)
    (hVW : ∀ n, n < N → V n = W n) :
    LSeries V s = ∑ n ∈ Finset.range N, LSeries.term W s n +
      LSeries (fun n => if N ≤ n then V n else 0) s := by
  have hterm : ∀ n, LSeries.term V s n =
      (if n < N then LSeries.term W s n else 0) +
        LSeries.term (fun n => if N ≤ n then V n else 0) s n := by
    intro n
    by_cases hn : n < N
    · have hn' : ¬ N ≤ n := not_le.mpr hn
      simp [LSeries.term, hn, hn', hVW n hn]
    · have hn' : N ≤ n := not_lt.mp hn
      simp [LSeries.term, hn, hn']
  have hfin : Summable (fun n => if n < N then LSeries.term W s n else 0) := by
    refine summable_of_ne_finset_zero (s := Finset.range N) fun n hn => ?_
    simp [Finset.mem_range] at hn
    simp [not_lt.mpr hn]
  have htail : Summable (LSeries.term (fun n => if N ≤ n then V n else 0) s) := by
    have hV' : Summable (LSeries.term V s) := hV
    refine (hV'.sub hfin).congr fun n => ?_
    show LSeries.term V s n - _ = _
    rw [hterm n]; ring
  have hfinsum : ∑' n : ℕ, (if n < N then LSeries.term W s n else 0) =
      ∑ n ∈ Finset.range N, LSeries.term W s n := by
    rw [tsum_eq_sum (s := Finset.range N) (fun n hn => by
      simp [Finset.mem_range] at hn; simp [not_lt.mpr hn])]
    exact Finset.sum_congr rfl fun n hn => by simp [Finset.mem_range.mp hn]
  unfold LSeries
  rw [tsum_congr hterm, hfin.tsum_add htail, hfinsum]

/-- **Item 1 (right half-plane, summable inverse).** For `Re s > 5/2`, with `a' ` a Dirichlet inverse of the level's
coefficients and its series summable at `s`: `F'/F = −Σ Λ_a(n) n^{−s}`, `Λ_a = (a · log) ⋆ a'`. -/
theorem logDeriv_F_eq_vonMangoldt (L : StripLevel T) {a' : ArithmeticFunction ℂ}
    (ha : L.levelArith * a' = 1) {s : ℂ} (hs : 5 / 2 < s.re) (hsum' : LSeriesSummable ⇑a' s) :
    logDeriv L.F s = -LSeries ⇑(vonMangoldtOf L.levelArith a') s := by
  rw [logDeriv_F_eq_logDeriv_LSeries L hs]
  exact logDeriv_LSeries_eq_neg_vonMangoldtOf ha (L.abscissa_levelArith_lt hs) hsum'

/-- **Item 1, unconditional form.** For `Re s > 9/2` the inverse's own polynomial bound
(`LSeriesSummable_levelInverse`) supplies the summability. -/
theorem logDeriv_F_eq_vonMangoldt_of_gt (L : StripLevel T) {a' : ArithmeticFunction ℂ}
    (ha : L.levelArith * a' = 1) {s : ℂ} (hs : 9 / 2 < s.re) :
    logDeriv L.F s = -LSeries ⇑(vonMangoldtOf L.levelArith a') s :=
  logDeriv_F_eq_vonMangoldt L ha (by linarith) (LSeriesSummable_levelInverse L ha hs)

/-- **Item 1 with the canonical inverse `levelInv`** (which exists since `a 1 = 6`): no hypothesis but `Re s > 9/2`. -/
theorem logDeriv_F_eq_vonMangoldt_levelInv (L : StripLevel T) {s : ℂ} (hs : 9 / 2 < s.re) :
    logDeriv L.F s = -LSeries ⇑(vonMangoldtOf L.levelArith L.levelInv) s :=
  logDeriv_F_eq_vonMangoldt_of_gt L L.levelArith_mul_levelInv hs

/-- The von Mangoldt series converges where `a` and `a'` do (as a convolution with `a · log`). -/
theorem LSeriesSummable_vonMangoldtOf {a a' : ArithmeticFunction ℂ}
    {s : ℂ} (hs : LSeries.abscissaOfAbsConv ⇑a < s.re) (hsum' : LSeriesSummable ⇑a' s) :
    LSeriesSummable ⇑(vonMangoldtOf a a') s := by
  rw [coe_vonMangoldtOf]
  exact (LSeriesSummable_logMul_of_lt_re hs).convolution hsum'

/-- The level's `cm_window` as the hypothesis of `vonMangoldtOf_window`. -/
lemma StripLevel.levelArith_window (L : StripLevel T) :
    ∀ n, n < L.N → L.levelArith n = L.c * etaCoeff T n := fun n hn => L.cm_window n hn

/-- **On the window the level's von Mangoldt coefficients are `L(η)`'s**, and the difference vanishes below `N`. -/
theorem vonMangoldt_level_sub_eta_window (L : StripLevel T) {a' e' : ArithmeticFunction ℂ}
    (ha : L.levelArith * a' = 1) (he : etaCoeff T * e' = 1) :
    ∀ n, n < L.N → (vonMangoldtOf L.levelArith a' - vonMangoldtOf (etaCoeff T) e') n = 0 := by
  intro n hn
  rw [arith_sub_apply,
    vonMangoldtOf_window L.c_ne ha he L.levelArith_window n hn, sub_self]

/-- **Item 2 (window form, no summability of `Λ_η` needed).** For `Re s > 5/2`:
`F'/F (s) = −Σ_{n<N} Λ_η(n) n^{−s} − Σ_{n≥N} Λ_a(n) n^{−s}`, where `Λ_η` is the von Mangoldt function of `L(η)`
(the Brandt row's prime comb) and `Λ_a` that of the level. -/
theorem logDeriv_F_eq_vonMangoldt_window (L : StripLevel T) {a' e' : ArithmeticFunction ℂ}
    (ha : L.levelArith * a' = 1) (he : etaCoeff T * e' = 1) {s : ℂ} (hs : 5 / 2 < s.re)
    (hsum' : LSeriesSummable ⇑a' s) :
    logDeriv L.F s =
      -(∑ n ∈ Finset.range L.N, LSeries.term ⇑(vonMangoldtOf (etaCoeff T) e') s n)
        - LSeries (fun n => if L.N ≤ n then vonMangoldtOf L.levelArith a' n else 0) s := by
  rw [logDeriv_F_eq_vonMangoldt L ha hs hsum']
  have hsumV := LSeriesSummable_vonMangoldtOf (L.abscissa_levelArith_lt hs) hsum'
  have hwin := vonMangoldt_level_sub_eta_window L ha he
  have hVW : ∀ n, n < L.N → (⇑(vonMangoldtOf L.levelArith a') : ℕ → ℂ) n =
      (⇑(vonMangoldtOf (etaCoeff T) e') : ℕ → ℂ) n := fun n hn => by
    have := hwin n hn
    rw [arith_sub_apply, sub_eq_zero] at this
    exact this
  rw [LSeries_split_window hsumV hVW]
  ring

/-- **Item 2, difference form.** With `Λ_η`'s series summable at `s`:
`F'/F (s) + Σ Λ_η(n) n^{−s} = −Σ (Λ_a − Λ_η)(n) n^{−s}`, the right side supported on `n ≥ N`
(`vonMangoldt_level_sub_eta_window`). (The sign: the difference enters with a minus.) -/
theorem logDeriv_F_add_eta_eq (L : StripLevel T) {a' e' : ArithmeticFunction ℂ}
    (ha : L.levelArith * a' = 1) {s : ℂ} (hs : 5 / 2 < s.re)
    (hsum' : LSeriesSummable ⇑a' s)
    (hsumη : LSeriesSummable ⇑(vonMangoldtOf (etaCoeff T) e') s) :
    logDeriv L.F s + LSeries ⇑(vonMangoldtOf (etaCoeff T) e') s =
      -LSeries ⇑(vonMangoldtOf L.levelArith a' - vonMangoldtOf (etaCoeff T) e') s := by
  have hsumV := LSeriesSummable_vonMangoldtOf (L.abscissa_levelArith_lt hs) hsum'
  have hsub : LSeries ⇑(vonMangoldtOf L.levelArith a' - vonMangoldtOf (etaCoeff T) e') s =
      LSeries ⇑(vonMangoldtOf L.levelArith a') s - LSeries ⇑(vonMangoldtOf (etaCoeff T) e') s := by
    have : (⇑(vonMangoldtOf L.levelArith a' - vonMangoldtOf (etaCoeff T) e') : ℕ → ℂ) =
        ⇑(vonMangoldtOf L.levelArith a') - ⇑(vonMangoldtOf (etaCoeff T) e') := by
      funext n; simp [arith_sub_apply]
    rw [this]
    exact LSeries_sub hsumV hsumη
  rw [logDeriv_F_eq_vonMangoldt L ha hs hsum', hsub]
  ring

/-! ### The dual side

The dual coefficients `D` vanish below the window, but they are **not** supported on multiples of `N₀` (the first
nonzero index), so `D̃(m) := D(N₀ m)/D(N₀)` does not recover `LSeries D`: `LSeries D w = D N₀ · N₀^{−w} · (1 + R w)`
with `R w = Σ_{n>N₀} (D n/D N₀) (n/N₀)^{−w}` (`LSeries_dual_factor`) is a series in the *frequencies* `log (n/N₀)`,
`n/N₀ ∈ ℚ`, not a Dirichlet series in an integer variable. The Dirichlet inverse (`Λ = (a·log) ⋆ a'`) therefore has no
meaning for `1 + R`: the quotient `(n/N₀)` lives in a multiplicative semigroup of positive rationals, and the prime
comb of the dual side would need a Dirichlet convolution on that semigroup, which `ArithmeticFunction ℂ` does not
model. So no `vonMangoldtOf D D'` identity is stated. What is true and proved below is the structural part: the
logarithmic derivative of the dual series is `−log N₀ + (1+R)'/(1+R)`, with `1 + R` differentiable. -/

lemma abscissa_dual_lt (L : StripLevel T) {w : ℂ} (hw : 5 / 2 < w.re) :
    LSeries.abscissaOfAbsConv L.D < w.re := by
  have hy : (5 / 2 : ℝ) < ((((5 / 2 : ℝ) + w.re) / 2 : ℝ) : ℂ).re := by
    rw [Complex.ofReal_re]; linarith
  have hsum : LSeriesSummable L.D ((((5 / 2 : ℝ) + w.re) / 2 : ℝ) : ℂ) := by
    refine LSeriesSummable_of_le_const_mul_rpow (x := 5 / 2) hy ⟨6, fun n _ => ?_⟩
    have : (5 / 2 : ℝ) - 1 = 3 / 2 := by norm_num
    rw [this]; exact L.dual_bound n
  refine lt_of_le_of_lt hsum.abscissaOfAbsConv_le ?_
  rw [Complex.ofReal_re]
  exact_mod_cast (by linarith : ((5 / 2 : ℝ) + w.re) / 2 < w.re)

/-- **Item 3 (what is provable).** On `Re w > 5/2`, where `LSeries D w ≠ 0`, `1 + R` is differentiable at `w` and
`(LSeries D)'/(LSeries D) = −log N₀ + (1 + R)'/(1 + R)`. -/
theorem logDeriv_LSeries_dual (L : StripLevel T) (N₀ : ℕ) (hN₀ : L.D N₀ ≠ 0)
    (hbelow : ∀ n < N₀, L.D n = 0) {w : ℂ} (hw : 5 / 2 < w.re) (hne : LSeries L.D w ≠ 0) :
    DifferentiableAt ℂ (fun z => 1 + R L N₀ z) w ∧
      logDeriv (LSeries L.D) w = -(Real.log N₀ : ℂ) + logDeriv (fun z => 1 + R L N₀ z) w := by
  have hN0 : N₀ ≠ 0 := fun h => hN₀ (h ▸ D_zero L)
  have hNc : (N₀ : ℂ) ≠ 0 := by exact_mod_cast hN0
  have hopen : IsOpen {z : ℂ | 5 / 2 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hev : LSeries L.D =ᶠ[𝓝 w] fun z => (L.D N₀ * (N₀ : ℂ) ^ (-z)) * (1 + R L N₀ z) := by
    filter_upwards [hopen.mem_nhds hw] with z hz
    exact LSeries_dual_factor L N₀ hN₀ hbelow hz
  have hK : HasDerivAt (fun z : ℂ => L.D N₀ * (N₀ : ℂ) ^ (-z))
      (L.D N₀ * ((N₀ : ℂ) ^ (-w) * (Complex.log N₀ * (-1)))) w :=
    (((hasDerivAt_id w).neg.const_cpow (Or.inl hNc)).const_mul (L.D N₀)).congr_deriv
      (by show _ = _; simp only [Pi.neg_apply, id]; ring)
  have hKne : L.D N₀ * (N₀ : ℂ) ^ (-w) ≠ 0 :=
    mul_ne_zero hN₀ (Complex.cpow_ne_zero_iff_of_exponent_ne_zero
      (neg_ne_zero.mpr (fun h => by simp [h] at hw; linarith)) |>.mpr hNc)
  have hgd : DifferentiableAt ℂ (LSeries L.D) w :=
    (LSeries_hasDerivAt (abscissa_dual_lt L hw)).differentiableAt
  have hKne' : ∀ z : ℂ, 5 / 2 < z.re → L.D N₀ * (N₀ : ℂ) ^ (-z) ≠ 0 := fun z hz =>
    mul_ne_zero hN₀ (Complex.cpow_ne_zero_iff_of_exponent_ne_zero
      (neg_ne_zero.mpr (fun h => by simp [h] at hz; linarith)) |>.mpr hNc)
  have hR : (fun z => 1 + R L N₀ z) =ᶠ[𝓝 w] fun z => LSeries L.D z / (L.D N₀ * (N₀ : ℂ) ^ (-z)) := by
    filter_upwards [hopen.mem_nhds hw] with z hz
    rw [LSeries_dual_factor L N₀ hN₀ hbelow hz]
    have hcz : (N₀ : ℂ) ^ (-z) ≠ 0 := right_ne_zero_of_mul (hKne' z hz)
    field_simp
  have hRd : DifferentiableAt ℂ (fun z => 1 + R L N₀ z) w :=
    (hgd.div hK.differentiableAt hKne).congr_of_eventuallyEq hR
  refine ⟨hRd, ?_⟩
  have hRne : 1 + R L N₀ w ≠ 0 := by
    intro h
    apply hne
    rw [LSeries_dual_factor L N₀ hN₀ hbelow hw, h, mul_zero]
  have hlogK : logDeriv (fun z : ℂ => L.D N₀ * (N₀ : ℂ) ^ (-z)) w = -(Real.log N₀ : ℂ) := by
    have hcw : (N₀ : ℂ) ^ (-w) ≠ 0 := right_ne_zero_of_mul hKne
    rw [logDeriv_apply, hK.deriv, Complex.natCast_log]
    field_simp
  have hKd := hK.differentiableAt
  have h1 : logDeriv (LSeries L.D) w =
      logDeriv (fun z => (L.D N₀ * (N₀ : ℂ) ^ (-z)) * (1 + R L N₀ z)) w := by
    rw [logDeriv_apply, logDeriv_apply, hev.deriv_eq, hev.eq_of_nhds]
  have h2 := logDeriv_mul (f := fun z : ℂ => L.D N₀ * (N₀ : ℂ) ^ (-z)) (g := fun z => 1 + R L N₀ z) w
    hKne hRne hKd hRd
  rw [h1]
  exact h2.trans (by rw [hlogK])

end Bridge.CMStrip
end
end BrandtBridge

#print axioms BrandtBridge.Bridge.CMWindow.Level.coeff_one
#print axioms BrandtBridge.Bridge.CMStrip.LSeries_mul_inverse
#print axioms BrandtBridge.Bridge.CMStrip.logDeriv_LSeries_eq_neg_vonMangoldtOf
#print axioms BrandtBridge.Bridge.CMStrip.LSeriesSummable_levelInverse
#print axioms BrandtBridge.Bridge.CMStrip.logDeriv_F_eq_logDeriv_LSeries
#print axioms BrandtBridge.Bridge.CMStrip.logDeriv_F_eq_vonMangoldt
#print axioms BrandtBridge.Bridge.CMStrip.logDeriv_F_eq_vonMangoldt_of_gt
#print axioms BrandtBridge.Bridge.CMStrip.logDeriv_F_eq_vonMangoldt_levelInv
#print axioms BrandtBridge.Bridge.CMStrip.LSeriesSummable_vonMangoldtOf
#print axioms BrandtBridge.Bridge.CMStrip.vonMangoldt_level_sub_eta_window
#print axioms BrandtBridge.Bridge.CMStrip.logDeriv_F_eq_vonMangoldt_window
#print axioms BrandtBridge.Bridge.CMStrip.logDeriv_F_add_eta_eq
#print axioms BrandtBridge.Bridge.CMStrip.logDeriv_LSeries_dual
