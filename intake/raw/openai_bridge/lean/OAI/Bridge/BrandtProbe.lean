import OAI.Bridge.BrandtTower
import OAI.Bridge.ForceHalf
import OAI.Bridge.CMStripLevel

/-!
# A Brandt-level probe in OpenAI's shape: the row family, the sieve, the dual (2026-10-24)

The skeleton of the probe described in `LIVE_PROOF.md` §7.3, with every unproved step a named input stated correctly.
OpenAI's contract (`ForceHalf.PrimitiveContractAt θ c ω σ`) wants a probe `J` with a β-free low bound and a β-controlled
high bound to the signal `1/L(χ)`. OpenAI fills it with a short dual object summed over a row family of characters whose
L-functions are in the same Hecke family, with a large sieve as the low bound. Here the level is a `BrandtTower`
(`Bridge/BrandtTower.lean`) and the rows are the class-group twists of the CM vector.

* `RowFamily B η`: finitely many rows `r`, each a vector `rowVec r` on the Brandt cells and a Hecke character
  `rowChar r` in OpenAI's `Character` family (ring class characters are such), one of them the target `η`.
  Fields (all measured exactly in the thesis's Sage, `TWISTED_CM_RESULTS.md`, `STRIP_RESULTS.md`, `defect_picture/`):
  - `window`: Deuring's window, row by row: `⟪P_r, T n P_r⟫ = c · a_{η_r}(n)` for `n < N`;
  - `orth`: character orthogonality of the rows;
  - `photon_free`: a nonprincipal row sees no photon, `⟪𝟙, P_r⟫ = 0` (Gross: `⟪e_D, f⟫² ∝ L(f,1) L(f⊗χ_D,1)`,
    so the root-number `−1` orbits, and the photon for nonprincipal η, drop out; measured for all 149 `|D| ≤ 2000` inert
    at 167 and 197 on 2026-10-18).
* Proved (standard axioms): `rows_pairing_bound`, every row's pairing is photon term + `d(n)√n` × cusp mass
  (`BrandtTower.pairing_bound`; still carries `cusp_bound_all`), and `rows_short_sum_trivial`, the trivial bound on the
  short forward sums over the family, which is what a sieve has to beat.
* Named inputs:
  - `RowSieve`: the spectral large sieve over the Brandt eigenbasis in row form, `Σ_r |Σ_{1≤n<K} a_n ⟪P_r^c, T n P_r^c⟫|² ≤
    C (p + K)^{1+ε} Σ|a_n|² · Σ_r ⟪P_r^c, P_r^c⟫²` (Deshouillers–Iwaniec for weight-2 forms of level `p`; a theorem, not
    in Mathlib, not yet matched variable by variable to the Brandt normalization).
  - `DualRow`: the level's Fricke dual per row (`CMStrip.StripLevel.fricke`), the duality identity that is to play
    OpenAI's Poisson step.
  - `brandt_low_bound`, `brandt_high_bound`: the two clauses of the contract for the probe built from the dual short
    sums; stated with the exponents as parameters, so that the Sage test of §7.5 step 1 fills in the numbers.

Nothing here reaches `β ≤ θ`; the contract is reached only when both clauses are supplied. No new "RH from X" spine.
-/

namespace OAI

noncomputable section
open scoped BigOperators
open Complex Matrix Filter Asymptotics

namespace Bridge.BrandtProbe
open Bridge.BrandtTower SevenEighths SevenEighths.HeckeFamily SevenEighths.HeckeSignal

variable {p : ℕ}

/-- **The row family at a Brandt level**: class-group twists of the CM vector, one row per character. -/
structure RowFamily (B : BrandtTower p) (η : Character) where
  R : Type
  [fin : Fintype R]
  rowChar : R → Character
  rowVec : R → Fin B.H → ℂ
  principal : R
  principal_char : rowChar principal = η
  c : ℂ
  c_ne : c ≠ 0
  N : ℕ
  /-- Deuring's window, row by row (input; measured exactly). -/
  window : ∀ r n, n < N →
    B.ip (rowVec r) (B.T n *ᵥ rowVec r) =
      c * ShortDraftHeckeBridge.normFiberCoeff (idealCoeff (rowChar r)) n
  /-- Character orthogonality of the rows (input; exact). -/
  orth : ∀ r r', r ≠ r' → B.ip (rowVec r) (rowVec r') = 0
  /-- A nonprincipal row sees no photon (input; Gross, measured 2026-10-18). -/
  photon_free : ∀ r, (rowChar r).residue ≠ 1 → B.ip (photon B.H) (rowVec r) = 0

attribute [instance] RowFamily.fin

variable {B : BrandtTower p} {η : Character} (F : RowFamily B η)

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
    (hr : (F.rowChar r).residue ≠ 1) :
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
def RowSieve (F : RowFamily B η) (C ε : ℝ) : Prop :=
  ∀ (K : ℕ) (a : ℕ → ℂ),
    ∑ r, ‖F.shortSum r a K‖ ^ 2 ≤
      C * ((p : ℝ) + K) ^ (1 + ε) * (∑ n ∈ Finset.Ico 1 K, ‖a n‖ ^ 2) * ∑ r, F.cuspMass r ^ 2

/-- **The level's Fricke dual, per row (named input).** `D r n = ⟪P_r, T n W P_r⟫` with `W` the level involution
(Frobenius on supersingular `j`); it vanishes on the window and satisfies the theta functional equation
(`CMStrip.StripLevel.fricke`, exact in Sage at `ε = −1` to 1e−16). This is the duality identity that is to play OpenAI's
Poisson step: the completed function is `∫_1^∞ θ_S t^{s−1} − ∫_1^∞ θ_D t^{1−s}`, two sums of length `≈ √p` inside a
window `≈ p/|D|`. -/
structure DualRow (F : RowFamily B η) where
  D : F.R → ℕ → ℂ
  q : ℝ
  q_pos : 0 < q
  dual_window : ∀ r n, n < F.N → D r n = 0
  /-- The dual coefficients have the weight-2 growth bound (as `CMStrip.StripLevel.dual_bound`). -/
  dual_bound : ∀ r n, ‖D r n‖ ≤ 6 * (n : ℝ) ^ ((3 : ℝ) / 2)
  fricke : ∀ r (y : ℝ), 0 < y →
    Bridge.CMStrip.theta (fun n => B.ip (F.rowVec r) (B.T n *ᵥ F.rowVec r)) q (1 / y) =
      -((y : ℂ) ^ 2) * Bridge.CMStrip.theta (D r) q y

/-- **The probe built from the dual side (shape only).** The exponent bookkeeping of LIVE_PROOF §7.5 step 1 decides
`J`; until the Sage test is in, the probe is a parameter `J` together with the two clauses it must satisfy. -/
structure ProbeClauses (θ c ω σ : ℝ) (χ : Character) (H : ℂ → ℂ) (J : ℝ → ℂ) : Prop where
  low : J =O[atTop] (fun x : ℝ => x ^ (θ + c + ω))
  high : (fun x => J x - signal χ H c x) =O[atTop] (fun x : ℝ => x ^ (HeckeZeroSupremum.beta + c - σ))

/-- **The low clause from the sieve (named input).** A `RowFamily` with `RowSieve` and a `DualRow`, at a level chosen
as a function of the scale `x` so that `N(x) ≥ x^{1+δ}`, gives a probe whose low bound is `x^{θ(p, D) + c + ω}` with
`θ(p, D)` set by the sieve exponent and the dual length `√p` against the window `p/|D|`. The exponent is the number to
compute (LIVE_PROOF §7.5 step 1); stated here as the existence of some `θ ≤ 41999/48000`. -/
theorem brandt_low_bound (hH : 0 < B.H) {C ε : ℝ} (hs : RowSieve F C ε) (Dl : DualRow F) (c : ℝ) :
    ∃ (θ : ℝ) (J : ℝ → ℂ), θ ≤ 41999/48000 ∧ ∀ ω, 0 < ω → J =O[atTop] (fun x : ℝ => x ^ (θ + c + ω)) := by
  sorry

/-- **The high clause from the window (named input).** On the window the rows' Möbius-inverted coefficients are those of
`1/L(η_r)`; beyond it the dual carries the difference. The error to the signal is to be bounded through `β` as in
OpenAI's `fixed_high_bound`, with `H = 1` and `χ = η` (`HalfFill.idealCoeff_mask_self`). -/
theorem brandt_high_bound (hH : 0 < B.H) (Dl : DualRow F) (c : ℝ) (J : ℝ → ℂ) :
    ∃ σ : ℝ, 0 < σ ∧
      (fun x => J x - signal η (fun _ => (1 : ℂ)) c x) =O[atTop]
        (fun x : ℝ => x ^ (HeckeZeroSupremum.beta + c - σ)) := by
  sorry

end Bridge.BrandtProbe

end

end OAI

#print axioms OAI.Bridge.BrandtProbe.rows_pairing_bound
#print axioms OAI.Bridge.BrandtProbe.row_pairing_bound_nonprincipal
#print axioms OAI.Bridge.BrandtProbe.rows_short_sum_trivial
