import BrandtBridge.BrandtTower
import BrandtBridge.Target
import BrandtBridge.Theta

/-!
# A Brandt-level probe against an abstract target (clean port, work package C2)

Port of `openai-math/lean/OAI/Bridge/BrandtProbe.lean`, `BrandtProbe/Contract.lean` (O1.3, O1.4) and
`BrandtProbe/Dual.lean` (O4.1, O4.2), with OpenAI's `Character`, `signal`, `HeckeZeroSupremum.beta` replaced by the
abstract `Target`.

* `RowFamily B T`: finitely many rows `r`, each a vector `rowVec r` on the Brandt cells and its own target `rowChar r`
  (its coefficient sequence `.a`), one of them the principal row, whose target is `T`.
  - `window`: Deuring's window, row by row: `⟪P_r, T n P_r⟫ = c · (rowChar r).a n` for `n < N`;
  - `orth`: orthogonality of the rows;
  - `photon_free`: every nonprincipal row sees no photon, `⟪𝟙, P_r⟫ = 0` (abstract form of "nonprincipal").
* Proved: `rows_pairing_bound`, `row_pairing_bound_nonprincipal`, `rows_short_sum_trivial`, `rows_short_sum_of_sieve`,
  `rows_pairing_total`, `row_coeff_bound`, `row_mellin_eq_completed`.
* Named inputs: `RowSieve` (spectral large sieve, a hypothesis predicate), `DualRow` (Fricke dual structure),
  `ProbeClauses` (the two clauses of the contract against the target).
* Not ported: `brandt_low_bound`, `brandt_high_bound` (they were `sorry` in OpenAI's tree, awaiting the Sage exponents).
-/

namespace BrandtBridge

noncomputable section
open scoped BigOperators
open Complex Matrix Filter Asymptotics

namespace Bridge.BrandtProbe
open Bridge.BrandtTower

variable {p : ℕ}

/-- **The row family at a Brandt level**: class-group twists of the CM vector, one row per character; each row has
its own target (`rowChar r`), and the principal row's target is `T`. -/
structure RowFamily (B : BrandtTower p) (T : Target) where
  R : Type
  [fin : Fintype R]
  rowChar : R → Target
  rowVec : R → Fin B.H → ℂ
  principal : R
  principal_target : rowChar principal = T
  c : ℂ
  c_ne : c ≠ 0
  N : ℕ
  /-- Deuring's window, row by row (input; measured exactly). -/
  window : ∀ r n, n < N →
    B.ip (rowVec r) (B.T n *ᵥ rowVec r) = c * (rowChar r).a n
  /-- Orthogonality of the rows (input; exact). -/
  orth : ∀ r r', r ≠ r' → B.ip (rowVec r) (rowVec r') = 0
  /-- A nonprincipal row sees no photon (input; Gross, measured 2026-10-18). -/
  photon_free : ∀ r, r ≠ principal → B.ip (photon B.H) (rowVec r) = 0

attribute [instance] RowFamily.fin

variable {B : BrandtTower p} {T : Target} (F : RowFamily B T)

/-- The cusp part of a row. -/
def RowFamily.cuspRow (r : F.R) : Fin B.H → ℂ := B.cusp (F.rowVec r)

/-- The cusp mass of a row, `⟪P_r^c, P_r^c⟫`, a nonnegative real. -/
def RowFamily.cuspMass (r : F.R) : ℝ := (B.ip (F.cuspRow r) (F.cuspRow r)).re

lemma RowFamily.cuspMass_nonneg (r : F.R) : 0 ≤ F.cuspMass r := B.ip_self_re_nonneg _

/-- **Every row's pairing is photon term plus `d(n)√n` times its cusp mass.** -/
theorem rows_pairing_bound (hH : 0 < B.H) (n : ℕ) (hn0 : 0 < n) (hn : Nat.Coprime n p) :
    ∑ r, ‖B.ip (F.rowVec r) (B.T n *ᵥ F.rowVec r)‖ ≤
      ∑ r, (sigma n * ‖B.ip (photon B.H) (F.rowVec r)‖ ^ 2 / B.mass
        + (n.divisors.card : ℝ) * Real.sqrt n * F.cuspMass r) :=
  Finset.sum_le_sum fun r _ => B.pairing_bound hH n hn0 hn (F.rowVec r)

/-- For a nonprincipal row the photon term is zero: the pairing is pure cusp. -/
theorem row_pairing_bound_nonprincipal (hH : 0 < B.H) (n : ℕ) (hn0 : 0 < n) (hn : Nat.Coprime n p) (r : F.R)
    (hr : r ≠ F.principal) :
    ‖B.ip (F.rowVec r) (B.T n *ᵥ F.rowVec r)‖ ≤ (n.divisors.card : ℝ) * Real.sqrt n * F.cuspMass r := by
  have h := B.pairing_bound hH n hn0 hn (F.rowVec r)
  rw [F.photon_free r hr, norm_zero, zero_pow two_ne_zero, mul_zero, zero_div, zero_add] at h
  exact h

/-- The short forward sum of a row against coefficients `a`, up to `K`. -/
def RowFamily.shortSum (r : F.R) (a : ℕ → ℂ) (K : ℕ) : ℂ :=
  ∑ n ∈ Finset.Ico 1 K, a n * B.ip (F.cuspRow r) (B.T n *ᵥ F.cuspRow r)

/-- **The trivial bound** on the short sums (Deligne pointwise, no cancellation): what a sieve has to beat. -/
theorem rows_short_sum_trivial (hH : 0 < B.H) (K : ℕ) (hp : ∀ n, 0 < n → n < K → Nat.Coprime n p) (a : ℕ → ℂ) :
    ∑ r, ‖F.shortSum r a K‖ ≤
      (∑ n ∈ Finset.Ico 1 K, ‖a n‖ * (n.divisors.card : ℝ) * Real.sqrt n) * ∑ r, F.cuspMass r := by
  have hrow : ∀ r, ‖F.shortSum r a K‖ ≤
      (∑ n ∈ Finset.Ico 1 K, ‖a n‖ * (n.divisors.card : ℝ) * Real.sqrt n) * F.cuspMass r := by
    intro r
    unfold RowFamily.shortSum
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun n hn => ?_
    rw [norm_mul]
    have hn' := Finset.mem_Ico.1 hn
    have hc := B.cusp_bound_all n hn'.1 (hp n hn'.1 hn'.2) (F.cuspRow r) (B.ip_photon_cusp hH _)
    calc ‖a n‖ * ‖B.ip (F.cuspRow r) (B.T n *ᵥ F.cuspRow r)‖
        ≤ ‖a n‖ * ((n.divisors.card : ℝ) * Real.sqrt n * F.cuspMass r) :=
          mul_le_mul_of_nonneg_left hc (norm_nonneg _)
      _ = ‖a n‖ * (n.divisors.card : ℝ) * Real.sqrt n * F.cuspMass r := by ring
  calc ∑ r, ‖F.shortSum r a K‖
      ≤ ∑ r, (∑ n ∈ Finset.Ico 1 K, ‖a n‖ * (n.divisors.card : ℝ) * Real.sqrt n) * F.cuspMass r :=
        Finset.sum_le_sum fun r _ => hrow r
    _ = _ := by rw [← Finset.mul_sum]

/-! ### Named inputs -/

/-- **The spectral large sieve, in row form (named input).** Deshouillers–Iwaniec for holomorphic weight-2 forms of
level `p`: for every coefficient vector `a` supported below `K`,
`Σ_r |Σ_{1≤n<K} a_n ⟪P_r^c, T n P_r^c⟫|² ≤ C (p + K)^{1+ε} (Σ_{n<K} |a_n|²) (Σ_r cuspMass_r²)`.
A theorem in the literature; not in Mathlib; the Brandt normalization (Eichler weights, `Σ_f w_f = ‖P‖²`) still has to be
matched to the harmonic weights of the sieve. The quantity this bounds is the `(iii)` of LIVE_PROOF §7.1. -/
def RowSieve (F : RowFamily B T) (C ε : ℝ) : Prop :=
  ∀ (K : ℕ) (a : ℕ → ℂ),
    ∑ r, ‖F.shortSum r a K‖ ^ 2 ≤
      C * ((p : ℝ) + K) ^ (1 + ε) * (∑ n ∈ Finset.Ico 1 K, ‖a n‖ ^ 2) * ∑ r, F.cuspMass r ^ 2

/-- **The level's Fricke dual, per row (named input).** `D r n = ⟪P_r, T n W P_r⟫` with `W` the level involution
(Frobenius on supersingular `j`); it vanishes on the window and satisfies the theta functional equation (exact in
Sage at `ε = −1` to 1e−16). This is the duality identity that is to play OpenAI's Poisson step: the completed function
is `∫_1^∞ θ_S t^{s−1} − ∫_1^∞ θ_D t^{1−s}`, two sums of length `≈ √p` inside a window `≈ p/|D|`. -/
structure DualRow (F : RowFamily B T) where
  D : F.R → ℕ → ℂ
  q : ℝ
  q_pos : 0 < q
  dual_window : ∀ r n, n < F.N → D r n = 0
  /-- The dual coefficients have the weight-2 growth bound (as `CMStrip.StripLevel.dual_bound`). -/
  dual_bound : ∀ r n, ‖D r n‖ ≤ 6 * (n : ℝ) ^ ((3 : ℝ) / 2)
  fricke : ∀ r (y : ℝ), 0 < y →
    Theta.theta (fun n => B.ip (F.rowVec r) (B.T n *ᵥ F.rowVec r)) q (1 / y) =
      -((y : ℂ) ^ 2) * Theta.theta (D r) q y

/-- **The two clauses of the contract against the target `T` (shape only).** The probe `J` is a parameter; the low
clause is a `β`-free polynomial bound, the high clause bounds the error to the target's signal through the target's
zero supremum `T.beta`. -/
structure ProbeClauses (θ c ω σ : ℝ) (T : Target) (J : ℝ → ℂ) : Prop where
  low : J =O[atTop] (fun x : ℝ => x ^ (θ + c + ω))
  high : (fun x => J x - T.signal c x) =O[atTop] (fun x : ℝ => x ^ (T.beta + c - σ))

/-! ### Work package O1 (O1.3, O1.4) -/

/-- **O1.3** The sieve bounds the sum of the short sums (Cauchy–Schwarz over the rows). -/
theorem rows_short_sum_of_sieve (F : RowFamily B T) {C ε : ℝ} (hs : RowSieve F C ε) (K : ℕ) (a : ℕ → ℂ) :
    ∑ r, ‖F.shortSum r a K‖ ≤
      Real.sqrt ((Fintype.card F.R : ℝ) *
        (C * ((p : ℝ) + K) ^ (1 + ε) * (∑ n ∈ Finset.Ico 1 K, ‖a n‖ ^ 2) * ∑ r, F.cuspMass r ^ 2)) := by
  have hnn : 0 ≤ ∑ r, ‖F.shortSum r a K‖ ^ 2 := Finset.sum_nonneg fun r _ => sq_nonneg _
  have hcs : (∑ r, ‖F.shortSum r a K‖) ^ 2 ≤ (Fintype.card F.R : ℝ) * ∑ r, ‖F.shortSum r a K‖ ^ 2 := by
    have := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset F.R) (fun _ => (1 : ℝ)) (fun r => ‖F.shortSum r a K‖)
    simpa [mul_comm] using this
  have h0 : 0 ≤ ∑ r, ‖F.shortSum r a K‖ := Finset.sum_nonneg fun r _ => norm_nonneg _
  apply Real.le_sqrt_of_sq_le
  calc (∑ r, ‖F.shortSum r a K‖) ^ 2 ≤ (Fintype.card F.R : ℝ) * ∑ r, ‖F.shortSum r a K‖ ^ 2 := hcs
    _ ≤ _ := mul_le_mul_of_nonneg_left (hs K a) (Nat.cast_nonneg _)

/-- **O1.4** Summed over the rows, the photon enters only through the principal row. -/
theorem rows_pairing_total (F : RowFamily B T) (hH : 0 < B.H) (n : ℕ) (hn0 : 0 < n) (hn : Nat.Coprime n p) :
    ∑ r, B.ip (F.rowVec r) (B.T n *ᵥ F.rowVec r) =
      ((sigma n * ‖B.ip (photon B.H) (F.rowVec F.principal)‖ ^ 2 / B.mass : ℝ) : ℂ) +
        ∑ r, B.ip (F.cuspRow r) (B.T n *ᵥ F.cuspRow r) := by
  have h1 : ∀ r, B.ip (F.rowVec r) (B.T n *ᵥ F.rowVec r) =
      ((sigma n * ‖B.ip (photon B.H) (F.rowVec r)‖ ^ 2 / B.mass : ℝ) : ℂ) +
        B.ip (F.cuspRow r) (B.T n *ᵥ F.cuspRow r) := fun r => B.ip_mulVec_split hH n hn (F.rowVec r)
  rw [Finset.sum_congr rfl (fun r _ => h1 r), Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_eq_single F.principal]
  · intro r _ hr
    rw [F.photon_free r hr]
    simp
  · intro h; exact absurd (Finset.mem_univ _) h

/-! ### Work package O4 (O4.1, O4.2) -/

/-- The row's coefficient sequence. -/
def RowFamily.coeff (F : RowFamily B T) (r : F.R) (n : ℕ) : ℂ := B.ip (F.rowVec r) (B.T n *ᵥ F.rowVec r)

/-- **O4.1** The coefficient bound of a nonprincipal row with cusp mass `≤ 6`, for `n ≥ 1` coprime to `p`. -/
theorem row_coeff_bound (F : RowFamily B T) (hH : 0 < B.H) (r : F.R) (hr : r ≠ F.principal)
    (hmass : F.cuspMass r ≤ 6) (n : ℕ) (hn0 : 0 < n) (hn : Nat.Coprime n p) :
    ‖F.coeff r n‖ ≤ 6 * (n : ℝ) ^ ((3 : ℝ) / 2) := by
  have h : ‖B.ip (F.rowVec r) (B.T n *ᵥ F.rowVec r)‖ ≤ (n.divisors.card : ℝ) * Real.sqrt n * F.cuspMass r :=
    row_pairing_bound_nonprincipal (F := F) hH n hn0 hn r hr
  have hd : (n.divisors.card : ℝ) ≤ n := by exact_mod_cast Nat.card_divisors_le_self n
  have hsq : 0 ≤ Real.sqrt n := Real.sqrt_nonneg _
  have hpow : (n : ℝ) * Real.sqrt n = (n : ℝ) ^ ((3 : ℝ) / 2) := by
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
    rw [Real.sqrt_eq_rpow, show ((3 : ℝ) / 2) = 1 + 1 / 2 by norm_num, Real.rpow_add hn', Real.rpow_one]
  have hm : F.cuspMass r ≤ 6 := hmass
  have h1 : (n.divisors.card : ℝ) * Real.sqrt n * F.cuspMass r ≤ (n : ℝ) * Real.sqrt n * 6 := by
    have h2 : (n.divisors.card : ℝ) * Real.sqrt n ≤ (n : ℝ) * Real.sqrt n := mul_le_mul_of_nonneg_right hd hsq
    have h3 : 0 ≤ (n.divisors.card : ℝ) * Real.sqrt n := by positivity
    exact mul_le_mul h2 hm (F.cuspMass_nonneg r) (by positivity)
  calc ‖F.coeff r n‖ ≤ _ := h
    _ ≤ (n : ℝ) * Real.sqrt n * 6 := h1
    _ = 6 * (n : ℝ) ^ ((3 : ℝ) / 2) := by rw [← hpow]; ring

/-- **O4.2** The row's theta has Mellin transform `completed S_r D_r q s` (the split Mellin integral), given the
`n^{3/2}` bounds on the row and on its dual. -/
theorem row_mellin_eq_completed (F : RowFamily B T) (Dl : DualRow F) (r : F.R)
    (hS : ∀ n : ℕ, ‖F.coeff r n‖ ≤ 6 * (n : ℝ) ^ ((3 : ℝ) / 2))
    (hD : ∀ n : ℕ, ‖Dl.D r n‖ ≤ 6 * (n : ℝ) ^ ((3 : ℝ) / 2)) (s : ℂ) :
    MellinConvergent (Theta.theta (F.coeff r) Dl.q) s ∧
      mellin (Theta.theta (F.coeff r) Dl.q) s = Theta.completed (F.coeff r) (Dl.D r) Dl.q s :=
  Theta.ThetaAux.mellin_theta_split Dl.q_pos hS hD (fun y hy => Dl.fricke r y hy) s

end Bridge.BrandtProbe

end

end BrandtBridge

#print axioms BrandtBridge.Bridge.BrandtProbe.rows_pairing_bound
#print axioms BrandtBridge.Bridge.BrandtProbe.row_pairing_bound_nonprincipal
#print axioms BrandtBridge.Bridge.BrandtProbe.rows_short_sum_trivial
#print axioms BrandtBridge.Bridge.BrandtProbe.rows_short_sum_of_sieve
#print axioms BrandtBridge.Bridge.BrandtProbe.rows_pairing_total
#print axioms BrandtBridge.Bridge.BrandtProbe.row_coeff_bound
#print axioms BrandtBridge.Bridge.BrandtProbe.row_mellin_eq_completed
