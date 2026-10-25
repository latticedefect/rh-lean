import Mathlib
import BrandtBridge.Window
import BrandtBridge.StripRow
import BrandtBridge.WeilParity

/-!
# The Weil form of `L(η)` on a window, with the Brandt level as its prime side (ported 2026-10-25)

Port of `openai-math/lean/OAI/Bridge/BrandtProbe/WeilWindow.lean` to the Mathlib-only tree. OpenAI's `Character η` is
replaced by the clean `StripTarget T` (coefficients `T.a`, L-function `T.L`, `T.a 0 = 0` derived in `StripRow`), and
`normFiberCoeff_zero` by `StripTarget.a_zero`.

Tom, 2026-10-24: the Grassmann/charpoly piece and the archimedean piece are the two sides of one finite-level Weil form.
`WeilParity.weil` is the Weil distribution of ζ (pole terms, von Mangoldt comb, archimedean weight `Re ψ(¼ + ir/2)`).
For a target with Dirichlet coefficients `a` (here `L(η)`, η nonprincipal) the same form has **no pole term**, a prime comb
built from the von Mangoldt coefficients of `a`, `Λ_a = (a·log) ⋆ a⁻¹` (the log-derivative: the fermionic/Möbius inverse
`a⁻¹` is the Grassmann side), and the archimedean weight of the target's Γ-factor. For a test function supported in
`|u| < log N` the comb involves only `n < N`, and Dirichlet inversion is local (`Window.inverse_window`), so **the prime
side on the window is determined by the Brandt row's coefficients** (`RowFamily.window`). The archimedean side is the
target's Γ-factor alone.

Items: `vonMangoldtOf`, `vonMangoldtOf_window`, `primeTermOf`, `primeTermOf_window`, `archTermOf`, `weilOf`, `etaCoeff`,
`WeilCriterionOf` (Weil 1952, named, not formalized), `WindowPositive`, `rowCoeff`, `brandt_primeTerm_window`,
`L_ne_zero_of_windows`.

**Status of the whole:** positivity on all windows is Weil's criterion, i.e. the zero statement itself; this is a
*decomposition* of the open input, not a mechanism. Recorded as such.
-/

namespace BrandtBridge

noncomputable section
open scoped BigOperators
open Complex Filter Topology ArithmeticFunction

namespace Bridge.WeilWindow
open Bridge.WeilParity Bridge.BrandtProbe Bridge.BrandtTower Bridge.CMStrip

/-- `log n` as a complex arithmetic function. -/
def logC : ArithmeticFunction ℂ := ⟨fun n => ((Real.log n : ℝ) : ℂ), by simp⟩

/-- The von Mangoldt coefficients of `a`, given a Dirichlet inverse `a'` of `a`: `Λ_a = (a · log) ⋆ a'`. -/
def vonMangoldtOf (a a' : ArithmeticFunction ℂ) : ArithmeticFunction ℂ := (ArithmeticFunction.pmul a logC) * a'

/-- **Locality of the von Mangoldt coefficients.** If `a = c · b` below `N` (with `a ⋆ a' = 1`, `b ⋆ b' = 1`, `c ≠ 0`),
then `Λ_a = Λ_b` below `N`: the scalar cancels between `a · log` and `a'`. -/
theorem vonMangoldtOf_window {a b a' b' : ArithmeticFunction ℂ} {c : ℂ} (hc : c ≠ 0)
    (ha : a * a' = 1) (hb : b * b' = 1) {N : ℕ} (hw : ∀ n, n < N → a n = c * b n) :
    ∀ n, n < N → vonMangoldtOf a a' n = vonMangoldtOf b b' n := by
  intro n hn
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · simp
  · unfold vonMangoldtOf
    rw [ArithmeticFunction.mul_apply, ArithmeticFunction.mul_apply]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [Nat.mem_divisorsAntidiagonal] at hx
    obtain ⟨hx1, -⟩ := hx
    have hx1pos : 0 < x.1 := Nat.pos_of_ne_zero fun h => by simp [h] at hx1; omega
    have hx2pos : 0 < x.2 := Nat.pos_of_ne_zero fun h => by simp [h] at hx1; omega
    have hle1 : x.1 ≤ n := by nlinarith
    have hle2 : x.2 ≤ n := by nlinarith
    rw [ArithmeticFunction.pmul_apply, ArithmeticFunction.pmul_apply,
      hw x.1 (by omega), BrandtProbe.Window.inverse_window hc ha hb hw x.2 (by omega)]
    field_simp

/-- The prime comb of the target against a real test function. -/
def primeTermOf (a a' : ArithmeticFunction ℂ) (g : ℝ → ℝ) : ℂ :=
  ∑' n : ℕ, vonMangoldtOf a a' n / (Real.sqrt n : ℂ) * ((g (Real.log n) + g (-Real.log n) : ℝ) : ℂ)

/-- **The prime comb on a window is local.** For `g` supported in `|u| < log N`, only `n < N` contribute. -/
theorem primeTermOf_window {a b a' b' : ArithmeticFunction ℂ} {c : ℂ} (hc : c ≠ 0)
    (ha : a * a' = 1) (hb : b * b' = 1) {N : ℕ} (hN : 0 < N) (hw : ∀ n, n < N → a n = c * b n)
    (g : ℝ → ℝ) (hg : ∀ u, Real.log N ≤ |u| → g u = 0) :
    primeTermOf a a' g = primeTermOf b b' g := by
  unfold primeTermOf
  refine tsum_congr fun n => ?_
  by_cases hn : n < N
  · rw [vonMangoldtOf_window hc ha hb hw n hn]
  · have hNn : (N : ℝ) ≤ n := by exact_mod_cast not_lt.mp hn
    have hN1 : (0 : ℝ) < N := by exact_mod_cast hN
    have hlog : Real.log N ≤ Real.log n := Real.log_le_log hN1 hNn
    have hn0 : (0 : ℝ) ≤ Real.log n := le_trans (Real.log_nonneg (by exact_mod_cast hN)) hlog
    have h1 : g (Real.log n) = 0 := hg _ (by rwa [abs_of_nonneg hn0])
    have h2 : g (-Real.log n) = 0 := hg _ (by rwa [abs_neg, abs_of_nonneg hn0])
    simp [h1, h2]

/-- The archimedean term with weight `k`: `(1/2π) ∫ (cosine transform of g)(r) k(r) dr`. -/
def archTermOf (k : ℝ → ℝ) (g : ℝ → ℝ) : ℝ := (1 / (2 * Real.pi)) * ∫ r, cosTransform g r * k r

/-- **The pole-free Weil form** of a target with coefficients `a`, inverse `a'`, archimedean weight `k`. -/
def weilOf (a a' : ArithmeticFunction ℂ) (k : ℝ → ℝ) (g : ℝ → ℝ) : ℂ :=
  -primeTermOf a a' g + (archTermOf k g : ℂ)

/-- The coefficients of the target as an arithmetic function (`T.a 0 = 0` is `StripTarget.a_zero`). -/
def etaCoeff (T : StripTarget) : ArithmeticFunction ℂ := ⟨fun n => T.a n, T.a_zero⟩

/-- **Weil's criterion for the target, named** (Weil 1952 for Hecke L-functions; classical, not formalized): if the
pole-free Weil form of the target with its archimedean weight `k` is nonnegative on every convolution square of a test
function, the target is zero-free on `Re s > ½`. -/
def WeilCriterionOf (T : StripTarget) (a' : ArithmeticFunction ℂ) (k : ℝ → ℝ) : Prop :=
  (∀ g : ℝ → ℝ, IsTest g → 0 ≤ (weilOf (etaCoeff T) a' k (conv g g)).re ∧ (weilOf (etaCoeff T) a' k (conv g g)).im = 0) →
    ∀ s : ℂ, 1 / 2 < s.re → T.L s ≠ 0

/-- Positivity on the window: `g` supported in `|u| < (log N)/2`, so that `conv g g` is supported in `|u| < log N` and
the comb of `weilOf _ _ _ (conv g g)` sees only `n < N`, where a Brandt row with window `N` is exact. -/
def WindowPositive (a a' : ArithmeticFunction ℂ) (k : ℝ → ℝ) (N : ℕ) : Prop :=
  ∀ g : ℝ → ℝ, IsTest g → (∀ u, Real.log N / 2 ≤ |u| → g u = 0) →
    0 ≤ (weilOf a a' k (conv g g)).re ∧ (weilOf a a' k (conv g g)).im = 0

variable {p : ℕ} {B : BrandtTower p} {T : StripTarget}

/-- The principal row's coefficients as an arithmetic function (`coeff 0 = 0` by the window at `0`). -/
def rowCoeff (F : RowFamily B T.toTarget) (hN : 0 < F.N) : ArithmeticFunction ℂ :=
  ⟨fun n => F.coeff F.principal n, by
    have h := F.window F.principal 0 hN
    rw [F.principal_target] at h
    have h0 : T.toTarget.a 0 = 0 := T.a_zero
    rw [h0, mul_zero] at h
    exact h⟩

/-- **The Brandt level supplies the prime side exactly on its window.** For `g` supported in `|u| < log N`, the prime
comb of the target equals the one computed from the principal row (with `c = 6`), through `primeTermOf_window`. -/
theorem brandt_primeTerm_window (F : RowFamily B T.toTarget) (hN : 0 < F.N) (hc : F.c = 6)
    {a' r' : ArithmeticFunction ℂ} (ha : etaCoeff T * a' = 1) (hr : rowCoeff F hN * r' = 1)
    (g : ℝ → ℝ) (hg : ∀ u, Real.log F.N ≤ |u| → g u = 0) :
    primeTermOf (etaCoeff T) a' g = primeTermOf (rowCoeff F hN) r' g := by
  have hw : ∀ n, n < F.N → rowCoeff F hN n = (6 : ℂ) * etaCoeff T n := by
    intro n hn
    have h := F.window F.principal n hn
    rw [F.principal_target, hc] at h
    exact h
  exact (primeTermOf_window (c := (6 : ℂ)) (by norm_num) hr ha hN hw g hg).symm

/-- **Window positivity at every level, through the named criterion, gives the zero-free half-plane.** -/
theorem L_ne_zero_of_windows (T : StripTarget) (a' : ArithmeticFunction ℂ) (k : ℝ → ℝ)
    (hW : WeilCriterionOf T a' k) (hpos : ∀ N : ℕ, WindowPositive (etaCoeff T) a' k N)
    (s : ℂ) (hs : 1 / 2 < s.re) : T.L s ≠ 0 := by
  refine hW (fun g hg => ?_) s hs
  obtain ⟨R, hR⟩ := hg.2.isCompact.isBounded.subset_closedBall (0 : ℝ) |> fun h => h
  have hsupp : ∀ u, R < |u| → g u = 0 := by
    intro u hu
    by_contra hne
    have : u ∈ Function.support g := hne
    have := hR (subset_tsupport _ this)
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at this
    linarith
  set N : ℕ := ⌈Real.exp (2 * R)⌉₊ + 1 with hNdef
  have hNpos : 0 < N := Nat.succ_pos _
  have hexp : Real.exp (2 * R) < N := by
    have := Nat.le_ceil (Real.exp (2 * R))
    rw [hNdef]; push_cast; linarith
  have hlogN : 2 * R < Real.log N := by
    rw [← Real.log_exp (2 * R)]
    exact Real.log_lt_log (Real.exp_pos _) hexp
  exact hpos N g hg (fun u hu => hsupp u (by linarith))

#print axioms vonMangoldtOf_window
#print axioms primeTermOf_window
#print axioms brandt_primeTerm_window
#print axioms L_ne_zero_of_windows

end Bridge.WeilWindow

end

end BrandtBridge
