import OAI.Thesis.ClassicalRH.Confluence.StabilityTheorem
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Data.Real.StarOrdered

/-!
# `CloseTarget` — the assembled close as a formal target: RH from a perfect square

The final formal shape of `stability_lemma_close.md` (2026-07-02) and the wall's
final name ("RH closes when W(g) ≥ 0 becomes W(g) = ‖Tg‖² — positivity by
CONSTRUCTION; squares are not negative"). This module connects the session's
pieces to the perfect-square mechanism and states the target once:

* `rh_of_norm_identity` — **RH from a norm-square representation of the Weil
  form**: any `T` with `W_x(g) = ‖T x g‖²` on windows yields Re s = ½ for every
  nontrivial zero. Composes the kernel-checked `stability_of_norm_identity`
  ("squares are not negative") with `vacuum_stability_implies_rh` (one cite
  axiom, Weil 1952). This is the assembled close's target quantified once.
* `NormIdentityExists` / `rh_of_norm_identity_exists` — the scalar form of the
  same target as a single `Prop`: the close's residue (P) in formal shape.
* `psd_of_one_line_payment` — **the payment lemma (Faces II+IV of the close, in
  finite dimensions)**: if a Hermitian form's negative set is confined to ONE
  line (the one-relation law — RV Thm 2's shadow, measured `n_neg(A−P) = 1` at
  every window and L-function, receipts 92/95/96/112/119) and the rank-one pole
  payment covers that line, the paid form is positive semidefinite. The converse
  companion to `RankOneCriterion.rank_one_criterion` (which proved PSD ⟹
  F ≤ 0); with it, "one ghost + the mirror pays ⟹ PSD" is kernel-checked
  linear algebra.

Perfect-square cross-links: the pole leg is the exact zero mode of
`−d²/dw² + ¼` (`ZeroEnergyBridge.zero_energy_pole_leg`); the pole term is the
`+(√2·M₀)²` square (`StabilityTheorem.pole_term_is_even_sector`/C3); the λ₁
weld's lines are in `BalanceLimit`; the membership clause (M) — the certified
minimizers' limit lies in the BRS class H₁ with vanishing data, after which
BRS Corollary 1.1 (cite, `Refs/notes/bondarenko_radchenko_seip_2020.md`) kills
the residue — awaits the H₁ development and is deliberately NOT decorated here
(no axiom, no placeholder `Prop`): the open mathematics stays visibly open, as
with `StabilityHypothesis`.

Statements are fixed by the ledger; fillers may not alter them.
-/

namespace ClassicalRH.Confluence.CloseTarget

open ClassicalRH.Confluence.StabilityTheorem
open Matrix

/-- **RH from a perfect square.** If some map `T` into a seminormed group
represents the truncated Weil form as `W_x(g) = ‖T x g‖²` on every window, then
every nontrivial zero of ζ has real part ½. "Squares are not negative" composed
with Weil's criterion; the one project axiom in the chain is
`weil_criterion_windows` (cite — Weil 1952). -/
theorem rh_of_norm_identity {H : Type*} [SeminormedAddGroup H]
    (T : ℝ → (ℝ → ℝ) → H)
    (h : ∀ x : ℝ, 1 < x → ∀ g : ℝ → ℝ, IsWindow x g →
      weilForm x g = ‖T x g‖ ^ 2) :
    ∀ s : ℂ, Transport.IsNontrivialZero s → s.re = 1 / 2 :=
  vacuum_stability_implies_rh (stability_of_norm_identity T h)

/-- The close's residue (P), quantified once (scalar form): there is a
pointwise square representation of the Weil form on windows. -/
def NormIdentityExists : Prop :=
  ∀ x : ℝ, 1 < x → ∀ g : ℝ → ℝ, IsWindow x g → ∃ r : ℝ, weilForm x g = r ^ 2

/-- **The target, as one implication:** the residue (P) implies RH. -/
theorem rh_of_norm_identity_exists (h : NormIdentityExists) :
    ∀ s : ℂ, Transport.IsNontrivialZero s → s.re = 1 / 2 :=
  vacuum_stability_implies_rh (stability_of_sq_representation h)

/-- **The payment lemma (one ghost + the mirror pays ⟹ PSD).** Let `A` be a
real symmetric matrix whose negative set is confined to the line `ℝ·d`
(the one-relation law), let `c ≥ 0`, and suppose the rank-one payment covers
the line: `dᵀAd + c(d·d)² ≥ 0`. Then `A + c·(d dᵀ)` is positive semidefinite.
(Every vector is either on the line — where the payment hypothesis gives
nonnegativity — or off it, where `wᵀAw ≥ 0` already and the rank-one term adds
`c(d·w)² ≥ 0`.) -/
theorem psd_of_one_line_payment {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) {d : Fin n → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hline : ∀ w : Fin n → ℝ, w ⬝ᵥ (A *ᵥ w) < 0 → ∃ t : ℝ, w = t • d)
    (hpay : 0 ≤ d ⬝ᵥ (A *ᵥ d) + c * (d ⬝ᵥ d) ^ 2) :
    (A + c • Matrix.vecMulVec d d).PosSemidef := by
  have hstard : star d = d := rfl
  have hvv : (Matrix.vecMulVec d d).PosSemidef := by
    have h := Matrix.posSemidef_vecMulVec_self_star d
    rwa [hstard] at h
  have hcvv : (c • Matrix.vecMulVec d d).PosSemidef := hvv.smul hc
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (hA.add hcvv.isHermitian) fun x => ?_
  have hstarx : star x = x := rfl
  rw [hstarx, Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, Matrix.vecMulVec_mulVec]
  have hrw : x ⬝ᵥ (c • (MulOpposite.op (d ⬝ᵥ x) • d)) = c * (d ⬝ᵥ x) ^ 2 := by
    simp [dotProduct_smul, smul_eq_mul, dotProduct_comm x d, sq]
  rw [hrw]
  by_cases hxpos : 0 ≤ x ⬝ᵥ (A *ᵥ x)
  · have hsq : 0 ≤ c * (d ⬝ᵥ x) ^ 2 := mul_nonneg hc (sq_nonneg _)
    linarith
  · push_neg at hxpos
    obtain ⟨t, ht⟩ := hline x hxpos
    subst ht
    have h1 : (t • d) ⬝ᵥ (A *ᵥ (t • d)) = t ^ 2 * (d ⬝ᵥ (A *ᵥ d)) := by
      rw [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
      ring
    have h2 : c * (d ⬝ᵥ (t • d)) ^ 2 = t ^ 2 * (c * (d ⬝ᵥ d) ^ 2) := by
      rw [dotProduct_smul, smul_eq_mul]
      ring
    rw [h1, h2, ← mul_add]
    exact mul_nonneg (sq_nonneg t) hpay

end ClassicalRH.Confluence.CloseTarget
