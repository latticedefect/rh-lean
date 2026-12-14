import Vendor.Whole.Dec13.BoostRotation.BoostRotation
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Analysis.SpecialFunctions.Arcosh
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Trapping on the tree: the bound state of a point defect, threshold `V > 2 sinh η`

Tom, 2026-12-14: "Yes, build them" (the trapping threshold of the thesis, put in the tree on the rapidity of
`RH.BoostRotation`).

On the `(q + 1)`-regular tree take the adjacency `A` plus a defect `V` at the root, `H = A + V δ₀`. A radial function
`ψ`, constant on each sphere `S_r` of radius `r`, satisfies

* `(Hψ)₀ = (q + 1) ψ₁ + V ψ₀` (`RootEq`);
* `(Hψ)_r = ψ_{r−1} + q ψ_{r+1}` for `r ≥ 1` (`BulkEq`),

and its `ℓ²` norm on the tree is `Σ_r |S_r| ψ_r²` with `|S₀| = 1`, `|S_r| = (q + 1) q^{r−1}` (`sphere`, `Normalisable`).
With the rapidity `η = ½ log q` of `RH.BoostRotation` (`√q = e^η`, `exp_rapidity`) everything is a boost:

* **bulk solutions**: at `E = 2√q cosh ξ` the sequences `(e^{∓ξ}/√q)^r` solve the bulk equation (`bulk_decaying`,
  `bulk_growing`), and for `ξ ≠ 0` every solution is a combination of the two (`bulk_eq_combination`);
* **the root equation**: the decaying one solves the root equation exactly when `V = 2 sinh(η + ξ)` (`root_decaying_iff`;
  the identity `e^η(e^ξ + e^{−ξ}) − (e^{2η} + 1)e^{−η−ξ} = 2 sinh(η + ξ)` is `root_identity`);
* **normalisable**: `Σ|S_r|ψ_r² < ∞` for the decaying one exactly when `ξ > 0` (`normalisable_decaying_iff`); the
  growing one never, for `ξ ≥ 0` (`not_normalisable_growing`);
* **the bound-state theorem**: a normalisable radial eigenfunction with `E > 2√q` exists iff `V > 2 sinh η`
  (`bound_state_iff`); its energy is `E = 2√q cosh ξ`, `ξ = arsinh(V/2) − η` (`bound_state_energy`,
  `= e^s + q e^{−s}` with `s = arsinh(V/2)`, `energy_eq_exp`), and it is unique up to scale, `ψ_r = ψ₀ (e^{−ξ}/√q)^r`
  (`bound_state_above`). Below the band, by the bipartite flip `ψ_r ↦ (−1)^r ψ_r` (`isBoundState_flip`), one with
  `E < −2√q` exists iff `V < −2 sinh η` (`bound_state_below_iff`, `bound_state_energy_below`). Inside the band,
  `|E| ≤ 2√q`, no nonzero normalisable radial solution of the bulk equation exists at all (`no_bound_state_in_band`).
  Together: every radial bound state is one of these two (`bound_state_classification`); for `q ≥ 1` and `V > 0` one
  exists iff `V > 2 sinh η` (`bound_state_pos_iff`); it is nonzero on every sphere (`bound_state_support`).
* **threshold values**: `2 sinh η = (q − 1)/√q` (`threshold_eq`): `1/√2` at `q = 2`, `2/√3 ≈ 1.155` at `q = 3`, `0` at
  `q = 1`, where every `V > 0` binds (`binds_at_one`). It equals `1/√q` only at `q = 2` (`threshold_eq_inv_sqrt_iff`).
  At `V = 2 sinh 2η = (q² − 1)/q` the bound state sits at the vacuum `E = q + 1` with `ψ_r = q^{−r}`
  (`two_sinh_two_rapidity`, `vacuum_bound_state`, `vacuum_energy`): `V = 3/2`, `E = 3` at `q = 2`
  (`vacuum_bound_state_two`), `3 − 2√2 = (√2 − 1)²` above the band edge (`binding_two`, the gap floor of
  `RH.BoostRotation.gap_ge`).
* **the Green function** (Koster–Slater): with `m = e^{−ξ}/√q` the branch self-energy, `G = 1/(E − (q + 1)m)
  = 1/(2 sinh(η + ξ))` (`rootGreen`, `rootGreen_eq`) is the root value of the unique normalisable radial solution of
  `(E − A)g = δ₀` (`green_solves`, `green_unique`, `q ≥ 1`); a bound state at `E` exists iff `V G(E) = 1`
  (`bound_state_iff_green`); at the band edge `G(2√q) = √q/(q − 1)` (`rootGreen_zero`, the limit
  `tendsto_rootGreen`), and the threshold is `1/G(2√q)` (`threshold_eq_inv_green`).

**What is proved and what is cited.** Everything about the radial sequences is proved here, for real `q > 0`. The
reduction of the tree to its radial sector is the standard one and is cited, not proved: `δ₀` is radial and the radial
subspace of `ℓ²(tree)` is invariant under `A`, so its orthogonal complement is invariant under `A` and annihilated by the
rank-one term `V δ₀⟨δ₀, ·⟩`; there `H = A`, whose spectrum on the whole tree is `[−2√q, 2√q]` (Kesten 1959; Cartier 1973).
So every eigenvalue of `H` outside the band has a radial eigenfunction, and the theorems here are the whole story outside
the band. The map `ψ_r ↦ √|S_r| ψ_r` carries the radial equations to those of the symmetric Jacobi matrix (`V` at the
root, `√(q + 1)` then `√q` off the diagonal) used in the numerical checks, and normalisable to square-summable
(`jacobi_eqs`, `normalisable_iff_jacobi`).

Sources: `thesis_final` Ch 15 §15.7.3 (`15_self_energy_synthesis/chapter.md` l.803–819, the threshold `V_c(q) = (q − 1)/√q`
at l.808, "the framework's Kerr-cell trapping threshold") and Ch 4 §4.6.3 (`04_substrate/chapter.md` l.10943–10962, the
one-site defect on the infinite tree, stated at the lower band edge, which is this module's `bound_state_below_iff` by the
flip). The older notes `fresh_start` 37 (l.98–102) and 51 (l.175–177) give `1/√q = 1/√2`, right at `q = 2` only.
Mathlib only besides `RH.BoostRotation`; pin rh-lean's (Lean v4.33.1, Mathlib `0df444a`).
-/

set_option autoImplicit false

namespace RH.TreeTrapping

open Real Filter Topology RH.BoostRotation

/-! ## The radial sector -/

/-- `|S_r|`, the number of vertices at distance `r` from the root of the `(q + 1)`-regular tree:
`|S₀| = 1`, `|S_{r+1}| = (q + 1) q^r`. -/
noncomputable def sphere (q : ℝ) : ℕ → ℝ
  | 0 => 1
  | r + 1 => (q + 1) * q ^ r

/-- **The root equation** `(Hψ)₀ = Eψ₀` for `H = A + V δ₀` on radial `ψ`: `(q + 1)ψ₁ + Vψ₀ = Eψ₀`. -/
def RootEq (q V E : ℝ) (ψ : ℕ → ℝ) : Prop := (q + 1) * ψ 1 + V * ψ 0 = E * ψ 0

/-- **The bulk equation** `(Hψ)_r = Eψ_r` at every `r ≥ 1` (written at `r + 1`): `ψ_r + qψ_{r+2} = Eψ_{r+1}`. -/
def BulkEq (q E : ℝ) (ψ : ℕ → ℝ) : Prop := ∀ r : ℕ, ψ r + q * ψ (r + 2) = E * ψ (r + 1)

/-- **Normalisable on the tree**: `Σ_r |S_r| ψ_r² < ∞`. -/
def Normalisable (q : ℝ) (ψ : ℕ → ℝ) : Prop := Summable fun r => sphere q r * ψ r ^ 2

/-- **A radial bound state** of `A + V δ₀` at energy `E`: a nonzero normalisable radial eigenfunction. -/
def IsBoundState (q V E : ℝ) (ψ : ℕ → ℝ) : Prop :=
  ψ ≠ 0 ∧ RootEq q V E ψ ∧ BulkEq q E ψ ∧ Normalisable q ψ

/-! ## The symmetric (Jacobi) form, used in the numerical checks -/

/-- `u_r = √|S_r| ψ_r`: the radial function as a vector of `ℓ²(ℕ)`. -/
noncomputable def jacobi (q : ℝ) (ψ : ℕ → ℝ) (r : ℕ) : ℝ := √(sphere q r) * ψ r

theorem sphere_nonneg {q : ℝ} (hq : 0 ≤ q) (r : ℕ) : 0 ≤ sphere q r := by
  cases r with
  | zero => simp [sphere]
  | succ r => simp only [sphere]; positivity

theorem sqrt_sphere_succ_succ {q : ℝ} (hq : 0 < q) (r : ℕ) :
    √(sphere q (r + 2)) = √q * √(sphere q (r + 1)) := by
  rw [← sqrt_mul hq.le]
  congr 1
  simp only [sphere]
  ring

/-- Normalisable on the tree is square-summable in the Jacobi form. -/
theorem normalisable_iff_jacobi {q : ℝ} (hq : 0 ≤ q) (ψ : ℕ → ℝ) :
    Normalisable q ψ ↔ Summable fun r => jacobi q ψ r ^ 2 := by
  unfold Normalisable jacobi
  simp_rw [mul_pow, sq_sqrt (sphere_nonneg hq _)]

/-- **The Jacobi form**: on `u_r = √|S_r| ψ_r`, the radial equations of `A + V δ₀` are those of the symmetric
tridiagonal matrix with `V` at the root, `√(q + 1)` on the first off-diagonal entry and `√q` on the rest. -/
theorem jacobi_eqs {q V E : ℝ} (hq : 0 < q) {ψ : ℕ → ℝ} (hr : RootEq q V E ψ) (hb : BulkEq q E ψ) :
    V * jacobi q ψ 0 + √(q + 1) * jacobi q ψ 1 = E * jacobi q ψ 0 ∧
      √(q + 1) * jacobi q ψ 0 + √q * jacobi q ψ 2 = E * jacobi q ψ 1 ∧
      ∀ r, √q * jacobi q ψ (r + 1) + √q * jacobi q ψ (r + 3) = E * jacobi q ψ (r + 2) := by
  have hsq : √q * √q = q := mul_self_sqrt hq.le
  have hsq1 : √(q + 1) * √(q + 1) = q + 1 := mul_self_sqrt (by linarith)
  have s0 : √(sphere q 0) = 1 := by simp [sphere]
  have s1 : √(sphere q 1) = √(q + 1) := by simp [sphere]
  have s2 : √(sphere q 2) = √q * √(q + 1) := by rw [sqrt_sphere_succ_succ hq 0, s1]
  unfold jacobi
  refine ⟨?_, ?_, fun r => ?_⟩
  · rw [s0, s1]
    unfold RootEq at hr
    linear_combination hr + ψ 1 * hsq1
  · rw [s0, s1, s2]
    linear_combination √(q + 1) * hb 0 + (√(q + 1) * ψ 2) * hsq
  · have h2 : √(sphere q (r + 2)) = √q * √(sphere q (r + 1)) := sqrt_sphere_succ_succ hq r
    have h3 : √(sphere q (r + 3)) = √q * √(sphere q (r + 2)) := sqrt_sphere_succ_succ hq (r + 1)
    rw [h3, h2]
    linear_combination (√q * √(sphere q (r + 1))) * hb (r + 1) +
      (√q * √(sphere q (r + 1)) * ψ (r + 3)) * hsq

/-! ## Bulk solutions -/

/-- A geometric sequence `cρ^r` solves the bulk equation when `qρ² − Eρ + 1 = 0`. -/
theorem bulk_geometric {q E ρ : ℝ} (h : q * ρ ^ 2 - E * ρ + 1 = 0) (c : ℝ) :
    BulkEq q E (fun r => c * ρ ^ r) := by
  intro r
  linear_combination (c * ρ ^ r) * h

theorem bulkEq_add {q E : ℝ} {ψ φ : ℕ → ℝ} (hψ : BulkEq q E ψ) (hφ : BulkEq q E φ) :
    BulkEq q E (fun r => ψ r + φ r) := by
  intro r
  linear_combination hψ r + hφ r

/-- `e^ξ/√q` is a root of `qρ² − Eρ + 1` at `E = 2√q cosh ξ`. -/
theorem grow_char {q : ℝ} (hq : 0 < q) (ξ : ℝ) :
    q * (exp ξ / √q) ^ 2 - 2 * √q * cosh ξ * (exp ξ / √q) + 1 = 0 := by
  have hs : 0 < √q := sqrt_pos.2 hq
  have hss : √q ^ 2 = q := sq_sqrt hq.le
  have hxy : exp ξ * exp (-ξ) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
  have h1 : q * (exp ξ / √q) ^ 2 = exp ξ ^ 2 := by rw [div_pow, hss]; field_simp
  have h2 : 2 * √q * cosh ξ * (exp ξ / √q) = (exp ξ + exp (-ξ)) * exp ξ := by
    rw [cosh_eq]; field_simp
  rw [h1, h2]
  linear_combination -hxy

/-- `e^{−ξ}/√q` is the other root. -/
theorem decay_char {q : ℝ} (hq : 0 < q) (ξ : ℝ) :
    q * (exp (-ξ) / √q) ^ 2 - 2 * √q * cosh ξ * (exp (-ξ) / √q) + 1 = 0 := by
  have := grow_char hq (-ξ)
  rwa [cosh_neg] at this

/-- **Bulk solutions, growing**: `(e^ξ/√q)^r` solves `Eψ_r = ψ_{r−1} + qψ_{r+1}` at `E = 2√q cosh ξ`. -/
theorem bulk_growing {q : ℝ} (hq : 0 < q) (ξ c : ℝ) :
    BulkEq q (2 * √q * cosh ξ) (fun r => c * (exp ξ / √q) ^ r) :=
  bulk_geometric (grow_char hq ξ) c

/-- **Bulk solutions, decaying**: `(e^{−ξ}/√q)^r` solves the bulk equation at `E = 2√q cosh ξ`. -/
theorem bulk_decaying {q : ℝ} (hq : 0 < q) (ξ c : ℝ) :
    BulkEq q (2 * √q * cosh ξ) (fun r => c * (exp (-ξ) / √q) ^ r) :=
  bulk_geometric (decay_char hq ξ) c

/-- The bulk equation determines `ψ` from `ψ₀` and `ψ₁`. -/
theorem bulk_ext {q E : ℝ} (hq : q ≠ 0) {ψ φ : ℕ → ℝ} (hψ : BulkEq q E ψ) (hφ : BulkEq q E φ)
    (h0 : ψ 0 = φ 0) (h1 : ψ 1 = φ 1) : ψ = φ := by
  funext r
  induction r using Nat.strong_induction_on with
  | _ r ih =>
    match r, ih with
    | 0, _ => exact h0
    | 1, _ => exact h1
    | r + 2, ih =>
      have i1 := ih r (by omega)
      have i2 := ih (r + 1) (by omega)
      have : q * ψ (r + 2) = q * φ (r + 2) := by
        linear_combination hψ r - hφ r - i1 + E * i2
      exact mul_left_cancel₀ hq this

/-- **Every bulk solution is a combination of the two geometric ones** when `E = 2√q cosh ξ`, `ξ ≠ 0` (distinct
roots; `|E| > 2√q`). -/
theorem bulk_eq_combination {q ξ : ℝ} (hq : 0 < q) (hξ : ξ ≠ 0) {ψ : ℕ → ℝ}
    (h : BulkEq q (2 * √q * cosh ξ) ψ) :
    ∃ a b : ℝ, ∀ r, ψ r = a * (exp ξ / √q) ^ r + b * (exp (-ξ) / √q) ^ r := by
  have hs : 0 < √q := sqrt_pos.2 hq
  have hgd : exp ξ / √q - exp (-ξ) / √q ≠ 0 := by
    rw [← sub_div]
    refine div_ne_zero (sub_ne_zero.2 fun he => hξ ?_) hs.ne'
    have := exp_injective he
    linarith
  refine ⟨(ψ 1 - exp (-ξ) / √q * ψ 0) / (exp ξ / √q - exp (-ξ) / √q),
    (exp ξ / √q * ψ 0 - ψ 1) / (exp ξ / √q - exp (-ξ) / √q), fun r => ?_⟩
  have key := bulk_ext hq.ne' h
    (bulkEq_add (bulk_growing hq ξ ((ψ 1 - exp (-ξ) / √q * ψ 0) / (exp ξ / √q - exp (-ξ) / √q)))
      (bulk_decaying hq ξ ((exp ξ / √q * ψ 0 - ψ 1) / (exp ξ / √q - exp (-ξ) / √q)))) ?_ ?_
  · exact congrFun key r
  · simp only [pow_zero, mul_one]
    rw [← add_div, eq_div_iff hgd]
    ring
  · simp only [pow_one]
    rw [div_mul_eq_mul_div _ (exp ξ / √q - exp (-ξ) / √q), div_mul_eq_mul_div _ (exp ξ / √q - exp (-ξ) / √q),
      ← add_div, eq_div_iff hgd]
    ring

/-! ## The root equation -/

/-- **The root identity**: `e^η(e^ξ + e^{−ξ}) − (e^{2η} + 1)e^{−η−ξ} = 2 sinh(η + ξ)`. -/
theorem root_identity (η ξ : ℝ) :
    exp η * (exp ξ + exp (-ξ)) - (exp (2 * η) + 1) * exp (-η - ξ) = 2 * sinh (η + ξ) := by
  rw [sinh_eq]
  have e1 : exp (2 * η) * exp (-η - ξ) = exp (η - ξ) := by rw [← exp_add]; congr 1; ring
  have e2 : exp η * exp ξ = exp (η + ξ) := by rw [← exp_add]
  have e3 : exp η * exp (-ξ) = exp (η - ξ) := by rw [← exp_add, sub_eq_add_neg]
  have e4 : exp (-η - ξ) = exp (-(η + ξ)) := by rw [show -η - ξ = -(η + ξ) by ring]
  linear_combination e2 + e3 - e1 - e4

/-- The root equation's value on the decaying solution: `E − (q + 1)ψ₁/ψ₀ = 2 sinh(η + ξ)` at `E = 2√q cosh ξ`,
`ψ₁/ψ₀ = e^{−ξ}/√q`. -/
theorem root_value {q : ℝ} (hq : 0 < q) (ξ : ℝ) :
    2 * √q * cosh ξ - (q + 1) * (exp (-ξ) / √q) = 2 * sinh (rapidity q + ξ) := by
  have hs := exp_rapidity hq
  have h := root_identity (rapidity q) ξ
  have hq2 : exp (2 * rapidity q) = q := by
    rw [show 2 * rapidity q = rapidity q + rapidity q by ring, exp_add, hs, mul_self_sqrt hq.le]
  have he : exp (-rapidity q - ξ) = exp (-ξ) / √q := by
    rw [show -rapidity q - ξ = -ξ - rapidity q by ring, exp_sub, hs]
  rw [hs, hq2, he] at h
  rw [← h, cosh_eq]
  ring

/-- **The root equation on the decaying solution** holds exactly when `V = 2 sinh(η + ξ)`. -/
theorem root_decaying_iff {q V ξ c : ℝ} (hq : 0 < q) (hc : c ≠ 0) :
    RootEq q V (2 * √q * cosh ξ) (fun r => c * (exp (-ξ) / √q) ^ r) ↔ V = 2 * sinh (rapidity q + ξ) := by
  unfold RootEq
  simp only [pow_zero, pow_one, mul_one]
  rw [← root_value hq ξ]
  constructor
  · intro h
    have h' : c * (V - (2 * √q * cosh ξ - (q + 1) * (exp (-ξ) / √q))) = 0 := by linear_combination h
    have := (mul_eq_zero.1 h').resolve_left hc
    linarith
  · intro h
    rw [h]
    ring

/-! ## Normalisability -/

/-- A geometric sequence is normalisable on the tree exactly when `qρ² < 1`. -/
theorem normalisable_geometric_iff {q ρ c : ℝ} (hq : 0 < q) (hc : c ≠ 0) :
    Normalisable q (fun r => c * ρ ^ r) ↔ q * ρ ^ 2 < 1 := by
  unfold Normalisable
  rw [← summable_nat_add_iff 1]
  have key : (fun r : ℕ => sphere q (r + 1) * (c * ρ ^ (r + 1)) ^ 2) =
      fun r : ℕ => ((q + 1) * c ^ 2 * ρ ^ 2) * (q * ρ ^ 2) ^ r := by
    funext r
    simp only [sphere]
    ring
  rw [key]
  by_cases hρ : ρ = 0
  · subst hρ
    simp
  · have hK : (q + 1) * c ^ 2 * ρ ^ 2 ≠ 0 := by
      have : 0 < q + 1 := by linarith
      positivity
    rw [summable_mul_left_iff hK, summable_geometric_iff_norm_lt_one, Real.norm_eq_abs,
      abs_of_nonneg (by positivity)]

/-- **The decaying solution is normalisable exactly when `ξ > 0`.** -/
theorem normalisable_decaying_iff {q ξ c : ℝ} (hq : 0 < q) (hc : c ≠ 0) :
    Normalisable q (fun r => c * (exp (-ξ) / √q) ^ r) ↔ 0 < ξ := by
  rw [normalisable_geometric_iff hq hc]
  have h : q * (exp (-ξ) / √q) ^ 2 = exp (-ξ) ^ 2 := by
    rw [div_pow, sq_sqrt hq.le]
    field_simp
  rw [h, pow_lt_one_iff_of_nonneg (exp_pos _).le two_ne_zero, Real.exp_lt_one_iff, neg_lt_zero]

/-- **The growing solution is never normalisable** for `ξ ≥ 0`. -/
theorem not_normalisable_growing {q ξ c : ℝ} (hq : 0 < q) (hξ : 0 ≤ ξ) (hc : c ≠ 0) :
    ¬ Normalisable q (fun r => c * (exp ξ / √q) ^ r) := by
  rw [normalisable_geometric_iff hq hc, not_lt]
  have h : q * (exp ξ / √q) ^ 2 = exp ξ ^ 2 := by
    rw [div_pow, sq_sqrt hq.le]
    field_simp
  rw [h]
  exact one_le_pow₀ (one_le_exp hξ)

/-- On a normalisable `ψ`, the weighted values `√q^r ψ_r` tend to zero. -/
theorem tendsto_weighted {q : ℝ} (hq : 0 < q) {ψ : ℕ → ℝ} (h : Normalisable q ψ) :
    Tendsto (fun r => √q ^ r * ψ r) atTop (𝓝 0) := by
  have h1 : Tendsto (fun r => sphere q r * ψ r ^ 2) atTop (𝓝 0) := h.tendsto_atTop_zero
  have h2 : Tendsto (fun r => sphere q (r + 1) * ψ (r + 1) ^ 2) atTop (𝓝 0) :=
    (tendsto_add_atTop_iff_nat (f := fun r => sphere q r * ψ r ^ 2) 1).2 h1
  have h3 : Tendsto (fun r => (√q ^ (r + 1) * ψ (r + 1)) ^ 2) atTop (𝓝 0) := by
    have := h2.const_mul (q / (q + 1))
    rw [mul_zero] at this
    refine this.congr fun r => ?_
    have hs : (√q ^ (r + 1)) ^ 2 = q ^ (r + 1) := by
      rw [← pow_mul, mul_comm, pow_mul, sq_sqrt hq.le]
    have hq1 : q + 1 ≠ 0 := by linarith
    simp only [sphere]
    rw [mul_pow, hs]
    field_simp
    ring
  have h4 : Tendsto (fun r => (√q ^ r * ψ r) ^ 2) atTop (𝓝 0) :=
    (tendsto_add_atTop_iff_nat (f := fun r => (√q ^ r * ψ r) ^ 2) 1).1 h3
  rw [tendsto_zero_iff_abs_tendsto_zero]
  have h5 := h4.sqrt
  simp only [sqrt_sq_eq_abs, sqrt_zero] at h5
  exact h5

/-- **A normalisable bulk solution above the band is the decaying one**: at `E = 2√q cosh ξ`, `ξ > 0`,
`ψ_r = ψ₀ (e^{−ξ}/√q)^r`. -/
theorem normalisable_bulk_decaying {q ξ : ℝ} (hq : 0 < q) (hξ : 0 < ξ) {ψ : ℕ → ℝ}
    (hbulk : BulkEq q (2 * √q * cosh ξ) ψ) (hnorm : Normalisable q ψ) :
    ∀ r, ψ r = ψ 0 * (exp (-ξ) / √q) ^ r := by
  have hs : 0 < √q := sqrt_pos.2 hq
  obtain ⟨a, b, hab⟩ := bulk_eq_combination hq hξ.ne' hbulk
  have hw := tendsto_weighted hq hnorm
  have hw' : ∀ r : ℕ, √q ^ r * ψ r = a * exp ξ ^ r + b * exp (-ξ) ^ r := by
    intro r
    have hsr : √q ^ r ≠ 0 := pow_ne_zero _ hs.ne'
    rw [hab r, div_pow, div_pow]
    field_simp
  have hdec : Tendsto (fun r : ℕ => b * exp (-ξ) ^ r) atTop (𝓝 0) := by
    have := tendsto_pow_atTop_nhds_zero_of_lt_one (exp_pos (-ξ)).le (Real.exp_lt_one_iff.2 (by linarith))
    simpa using this.const_mul b
  have hgrow : Tendsto (fun r : ℕ => a * exp ξ ^ r) atTop (𝓝 0) := by
    have := hw.sub hdec
    rw [sub_zero] at this
    refine this.congr fun r => ?_
    rw [hw' r]
    ring
  have ha : a = 0 := by
    have hle : ∀ r : ℕ, |a| ≤ |a * exp ξ ^ r| := by
      intro r
      rw [abs_mul]
      have : 1 ≤ |exp ξ ^ r| := by
        rw [abs_of_pos (pow_pos (exp_pos _) _)]
        exact one_le_pow₀ (one_le_exp hξ.le)
      nlinarith [abs_nonneg a]
    have h0 : Tendsto (fun r : ℕ => |a * exp ξ ^ r|) atTop (𝓝 0) := by
      simpa using hgrow.abs
    exact abs_nonpos_iff.1 (ge_of_tendsto' h0 hle)
  intro r
  rw [hab r, hab 0, ha]
  simp

/-! ## The bound-state theorem -/

/-- **The decaying solution is a bound state** at `E = 2√q cosh ξ`, `V = 2 sinh(η + ξ)`, for `ξ > 0`. -/
theorem isBoundState_decaying {q ξ c : ℝ} (hq : 0 < q) (hξ : 0 < ξ) (hc : c ≠ 0) :
    IsBoundState q (2 * sinh (rapidity q + ξ)) (2 * √q * cosh ξ) (fun r => c * (exp (-ξ) / √q) ^ r) := by
  refine ⟨?_, (root_decaying_iff hq hc).2 rfl, bulk_decaying hq ξ c, (normalisable_decaying_iff hq hc).2 hξ⟩
  intro h
  have := congrFun h 0
  simp at this
  exact hc this

/-- **The converse, above the band**: a radial bound state with `E > 2√q` has `E = 2√q cosh ξ` for some `ξ > 0`,
`V = 2 sinh(η + ξ)`, and is the decaying solution, `ψ_r = ψ₀ (e^{−ξ}/√q)^r` (unique up to scale). -/
theorem bound_state_above {q V E : ℝ} {ψ : ℕ → ℝ} (hq : 0 < q) (hb : IsBoundState q V E ψ)
    (hE : 2 * √q < E) :
    ∃ ξ, 0 < ξ ∧ E = 2 * √q * cosh ξ ∧ V = 2 * sinh (rapidity q + ξ) ∧
      ∀ r, ψ r = ψ 0 * (exp (-ξ) / √q) ^ r := by
  obtain ⟨hne, hroot, hbulk, hnorm⟩ := hb
  have hs : 0 < √q := sqrt_pos.2 hq
  have hx : 1 < E / (2 * √q) := by rw [lt_div_iff₀ (by positivity)]; linarith
  refine ⟨arcosh (E / (2 * √q)), arcosh_pos hx, ?_⟩
  set ξ := arcosh (E / (2 * √q)) with hξdef
  have hξ : 0 < ξ := arcosh_pos hx
  have hE' : E = 2 * √q * cosh ξ := by
    rw [hξdef, cosh_arcosh hx.le]
    field_simp
  rw [hE'] at hbulk hroot
  have hψ := normalisable_bulk_decaying hq hξ hbulk hnorm
  have h0 : ψ 0 ≠ 0 := by
    intro h0
    apply hne
    funext r
    rw [hψ r, h0, zero_mul]
    rfl
  refine ⟨hE', ?_, hψ⟩
  rw [← root_value hq ξ]
  unfold RootEq at hroot
  rw [hψ 1, pow_one] at hroot
  have h' : ψ 0 * (V - (2 * √q * cosh ξ - (q + 1) * (exp (-ξ) / √q))) = 0 := by
    linear_combination hroot
  have := (mul_eq_zero.1 h').resolve_left h0
  linarith

/-- **The bound-state theorem in the radial sector**: a normalisable radial eigenfunction of `A + V δ₀` with `E > 2√q`
exists iff `V > 2 sinh η`. -/
theorem bound_state_iff {q V : ℝ} (hq : 0 < q) :
    (∃ E ψ, 2 * √q < E ∧ IsBoundState q V E ψ) ↔ 2 * sinh (rapidity q) < V := by
  constructor
  · rintro ⟨E, ψ, hE, hb⟩
    obtain ⟨ξ, hξ, -, hV, -⟩ := bound_state_above hq hb hE
    rw [hV]
    have := sinh_lt_sinh.2 (show rapidity q < rapidity q + ξ by linarith)
    linarith
  · intro hV
    have hlt : rapidity q < arsinh (V / 2) := by
      rw [← arsinh_sinh (rapidity q), arsinh_lt_arsinh]
      linarith
    have hξ : 0 < arsinh (V / 2) - rapidity q := by linarith
    have hs : 0 < √q := sqrt_pos.2 hq
    refine ⟨2 * √q * cosh (arsinh (V / 2) - rapidity q),
      fun r => 1 * (exp (-(arsinh (V / 2) - rapidity q)) / √q) ^ r, ?_, ?_⟩
    · have := one_lt_cosh.2 hξ.ne'
      nlinarith
    · have h := isBoundState_decaying hq hξ one_ne_zero
      rwa [add_sub_cancel, sinh_arsinh, mul_div_cancel₀ _ two_ne_zero] at h

/-- **The energy of the bound state**: `E = 2√q cosh ξ` with `ξ = arsinh(V/2) − η`. -/
theorem bound_state_energy {q V E : ℝ} {ψ : ℕ → ℝ} (hq : 0 < q) (hb : IsBoundState q V E ψ)
    (hE : 2 * √q < E) : E = 2 * √q * cosh (arsinh (V / 2) - rapidity q) := by
  obtain ⟨ξ, -, hE', hV, -⟩ := bound_state_above hq hb hE
  have : arsinh (V / 2) - rapidity q = ξ := by
    rw [hV, mul_div_cancel_left₀ _ two_ne_zero, arsinh_sinh]
    ring
  rw [this, hE']

/-- The energy in closed form: `2√q cosh(s − η) = e^s + q e^{−s}`; with `s = arsinh(V/2)`, `e^s = V/2 + √(1 + V²/4)`. -/
theorem energy_eq_exp {q : ℝ} (hq : 0 < q) (s : ℝ) :
    2 * √q * cosh (s - rapidity q) = exp s + q * exp (-s) := by
  have hs : 0 < √q := sqrt_pos.2 hq
  have hss : √q * √q = q := mul_self_sqrt hq.le
  rw [cosh_eq, exp_sub, exp_rapidity hq, show -(s - rapidity q) = -s + rapidity q by ring, exp_add,
    exp_rapidity hq]
  field_simp
  linear_combination (exp (-s)) * hss

/-! ## Below the band: the bipartite flip -/

/-- The bipartite flip `ψ_r ↦ (−1)^r ψ_r`. -/
def flip (ψ : ℕ → ℝ) : ℕ → ℝ := fun r => (-1) ^ r * ψ r

theorem flip_flip (ψ : ℕ → ℝ) : flip (flip ψ) = ψ := by
  funext r
  simp only [flip]
  rw [← mul_assoc, ← mul_pow]
  norm_num

/-- **The flip carries a bound state at `(V, E)` to one at `(−V, −E)`.** -/
theorem isBoundState_flip {q V E : ℝ} {ψ : ℕ → ℝ} (hb : IsBoundState q V E ψ) :
    IsBoundState q (-V) (-E) (flip ψ) := by
  obtain ⟨hne, hroot, hbulk, hnorm⟩ := hb
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h
    apply hne
    rw [← flip_flip ψ, h]
    funext r
    simp [flip]
  · unfold RootEq at hroot ⊢
    simp only [flip, pow_zero, pow_one, one_mul]
    linear_combination -hroot
  · intro r
    simp only [flip]
    linear_combination (-1) ^ r * hbulk r
  · unfold Normalisable at hnorm ⊢
    refine hnorm.congr fun r => ?_
    simp only [flip]
    rw [mul_pow, ← pow_mul, mul_comm r 2, pow_mul]
    norm_num

/-- **Below the band**: a radial bound state with `E < −2√q` exists iff `V < −2 sinh η`. -/
theorem bound_state_below_iff {q V : ℝ} (hq : 0 < q) :
    (∃ E ψ, E < -(2 * √q) ∧ IsBoundState q V E ψ) ↔ V < -(2 * sinh (rapidity q)) := by
  constructor
  · rintro ⟨E, ψ, hE, hb⟩
    have := (bound_state_iff hq).1 ⟨-E, flip ψ, by linarith, isBoundState_flip hb⟩
    linarith
  · intro hV
    obtain ⟨E, ψ, hE, hb⟩ := (bound_state_iff (V := -V) hq).2 (by linarith)
    refine ⟨-E, flip ψ, by linarith, ?_⟩
    have := isBoundState_flip hb
    rwa [neg_neg] at this

/-- The energy below the band: `E = −2√q cosh(arsinh(−V/2) − η)`. -/
theorem bound_state_energy_below {q V E : ℝ} {ψ : ℕ → ℝ} (hq : 0 < q) (hb : IsBoundState q V E ψ)
    (hE : E < -(2 * √q)) : E = -(2 * √q * cosh (arsinh (-V / 2) - rapidity q)) := by
  have := bound_state_energy hq (isBoundState_flip hb) (by linarith)
  linarith

/-! ## Inside the band there is nothing -/

/-- **No radial bound state in the band**: for `|E| ≤ 2√q`, a normalisable radial solution of the bulk equation is
zero (whatever `V`). The proof: `w_r = √q^r ψ_r` obeys `w_{r+2} = c w_{r+1} − w_r`, `c = E/√q`, which keeps
`w_r² − c w_r w_{r+1} + w_{r+1}²` fixed; normalisability sends it to `0`, and for `c² ≤ 4` that forces `w_r² ≤ w_{r+1}²`,
an increasing sequence tending to `0`. -/
theorem no_bound_state_in_band {q E : ℝ} (hq : 0 < q) (hE : |E| ≤ 2 * √q) {ψ : ℕ → ℝ}
    (hbulk : BulkEq q E ψ) (hnorm : Normalisable q ψ) : ψ = 0 := by
  have hs : 0 < √q := sqrt_pos.2 hq
  have hsq : √q * √q = q := mul_self_sqrt hq.le
  have hw := tendsto_weighted hq hnorm
  have hc2 : (E / √q) ^ 2 ≤ 4 := by
    rw [div_pow, div_le_iff₀ (by positivity)]
    have h1 : E ^ 2 = |E| ^ 2 := (sq_abs E).symm
    have h2 : 0 ≤ |E| := abs_nonneg E
    nlinarith
  have hrec : ∀ r : ℕ, √q ^ (r + 2) * ψ (r + 2) =
      E / √q * (√q ^ (r + 1) * ψ (r + 1)) - √q ^ r * ψ r := by
    intro r
    have e1 : E / √q * √q ^ (r + 1) = E * √q ^ r := by
      rw [pow_succ]
      field_simp
    rw [← mul_assoc, e1]
    linear_combination (√q ^ r) * hbulk r + (√q ^ r * ψ (r + 2)) * hsq
  set c := E / √q with hc
  set w : ℕ → ℝ := fun r => √q ^ r * ψ r with hwdef
  have hrec' : ∀ r, w (r + 2) = c * w (r + 1) - w r := hrec
  -- the invariant
  have hinv : ∀ r, w (r + 1) ^ 2 - c * w (r + 1) * w (r + 2) + w (r + 2) ^ 2 =
      w r ^ 2 - c * w r * w (r + 1) + w (r + 1) ^ 2 := by
    intro r
    rw [hrec' r]
    ring
  have hconst : ∀ r, w r ^ 2 - c * w r * w (r + 1) + w (r + 1) ^ 2 =
      w 0 ^ 2 - c * w 0 * w 1 + w 1 ^ 2 := by
    intro r
    induction r with
    | zero => rfl
    | succ n ih => rw [hinv n, ih]
  have hw1 : Tendsto (fun r => w (r + 1)) atTop (𝓝 0) :=
    (tendsto_add_atTop_iff_nat (f := w) 1).2 hw
  have hQ : Tendsto (fun r => w r ^ 2 - c * w r * w (r + 1) + w (r + 1) ^ 2) atTop (𝓝 0) := by
    have := ((hw.pow 2).sub ((hw.const_mul c).mul hw1)).add (hw1.pow 2)
    simpa using this
  have hQ0 : w 0 ^ 2 - c * w 0 * w 1 + w 1 ^ 2 = 0 := by
    have : Tendsto (fun _ : ℕ => w 0 ^ 2 - c * w 0 * w 1 + w 1 ^ 2) atTop (𝓝 0) :=
      hQ.congr fun r => hconst r
    exact tendsto_const_nhds_iff.1 this
  have hmono : ∀ r, w r ^ 2 ≤ w (r + 1) ^ 2 := by
    intro r
    have h0 := hconst r
    rw [hQ0] at h0
    have hA : 0 ≤ (4 - c ^ 2) * w (r + 1) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
    have hB : (2 * w r - c * w (r + 1)) ^ 2 = 0 := by
      nlinarith [sq_nonneg (2 * w r - c * w (r + 1))]
    have hB' : 2 * w r = c * w (r + 1) := by
      have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 hB
      linarith
    have : 4 * w r ^ 2 = c ^ 2 * w (r + 1) ^ 2 := by
      have : (2 * w r) ^ 2 = (c * w (r + 1)) ^ 2 := by rw [hB']
      linear_combination this
    nlinarith [sq_nonneg (w (r + 1))]
  have hmono' : Monotone fun r => w r ^ 2 := monotone_nat_of_le_succ hmono
  have hsq0 : Tendsto (fun r => w r ^ 2) atTop (𝓝 0) := by simpa using hw.pow 2
  funext r
  have hle := hmono'.ge_of_tendsto hsq0 r
  have hwr : w r = 0 := by
    have := sq_nonneg (w r)
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 (le_antisymm hle this)
  have hsr : √q ^ r ≠ 0 := pow_ne_zero _ hs.ne'
  exact (mul_eq_zero.1 hwr).resolve_left hsr

/-- **Every radial bound state is one of the two**: above the band, with `V > 2 sinh η` and `E = 2√q cosh(arsinh(V/2) − η)`,
or below it, with `V < −2 sinh η` and `E = −2√q cosh(arsinh(−V/2) − η)`. -/
theorem bound_state_classification {q V E : ℝ} {ψ : ℕ → ℝ} (hq : 0 < q) (hb : IsBoundState q V E ψ) :
    (2 * √q < E ∧ 2 * sinh (rapidity q) < V ∧ E = 2 * √q * cosh (arsinh (V / 2) - rapidity q)) ∨
      (E < -(2 * √q) ∧ V < -(2 * sinh (rapidity q)) ∧
        E = -(2 * √q * cosh (arsinh (-V / 2) - rapidity q))) := by
  by_cases h1 : 2 * √q < E
  · exact Or.inl ⟨h1, (bound_state_iff hq).1 ⟨E, ψ, h1, hb⟩, bound_state_energy hq hb h1⟩
  · by_cases h2 : E < -(2 * √q)
    · exact Or.inr ⟨h2, (bound_state_below_iff hq).1 ⟨E, ψ, h2, hb⟩, bound_state_energy_below hq hb h2⟩
    · exfalso
      have hE : |E| ≤ 2 * √q := abs_le.2 ⟨by linarith, by linarith⟩
      exact hb.1 (no_bound_state_in_band hq hE hb.2.2.1 hb.2.2.2)

theorem sinh_rapidity_nonneg {q : ℝ} (hq : 1 ≤ q) : 0 ≤ sinh (rapidity q) := by
  rw [sinh_nonneg_iff]
  unfold rapidity
  have := Real.log_nonneg hq
  linarith

/-- **The bound-state theorem for an attractive defect on a tree** (`q ≥ 1`, `V > 0`): the radial sector of
`A + V δ₀` has an eigenvalue iff `V > 2 sinh η`; it is then `E = 2√q cosh(arsinh(V/2) − η) > 2√q`. -/
theorem bound_state_pos_iff {q V : ℝ} (hq : 1 ≤ q) (hV : 0 < V) :
    (∃ E ψ, IsBoundState q V E ψ) ↔ 2 * sinh (rapidity q) < V := by
  have hq0 : 0 < q := by linarith
  constructor
  · rintro ⟨E, ψ, hb⟩
    rcases bound_state_classification hq0 hb with h | h
    · exact h.2.1
    · have := sinh_rapidity_nonneg hq
      linarith [h.2.1]
  · intro h
    obtain ⟨E, ψ, -, hb⟩ := (bound_state_iff hq0).2 h
    exact ⟨E, ψ, hb⟩

/-- **The bound state is nonzero on every sphere**: it has a tail on the whole tree, not a finite support. -/
theorem bound_state_support {q V E : ℝ} {ψ : ℕ → ℝ} (hq : 0 < q) (hb : IsBoundState q V E ψ) :
    ∀ r, ψ r ≠ 0 := by
  have hs : 0 < √q := sqrt_pos.2 hq
  have above : ∀ {V' E' : ℝ} {φ : ℕ → ℝ}, IsBoundState q V' E' φ → 2 * √q < E' → ∀ r, φ r ≠ 0 := by
    intro V' E' φ hb' hE' r
    obtain ⟨ξ, -, -, -, hφ⟩ := bound_state_above hq hb' hE'
    have h0 : φ 0 ≠ 0 := by
      intro h0
      apply hb'.1
      funext r
      rw [hφ r, h0, zero_mul]
      rfl
    rw [hφ r]
    exact mul_ne_zero h0 (pow_ne_zero _ (div_ne_zero (exp_pos _).ne' hs.ne'))
  rcases bound_state_classification hq hb with h | h
  · exact above hb h.1
  · intro r hr
    apply above (isBoundState_flip hb) (by linarith [h.1]) r
    simp [flip, hr]

/-! ## The threshold -/

/-- **The threshold**: `2 sinh η = (q − 1)/√q`. -/
theorem threshold_eq {q : ℝ} (hq : 0 < q) : 2 * sinh (rapidity q) = (q - 1) / √q := by
  have hs : 0 < √q := sqrt_pos.2 hq
  rw [sinh_rapidity hq]
  field_simp

/-- At `q = 2`: `1/√2 ≈ 0.7071`. -/
theorem threshold_two : 2 * sinh (rapidity 2) = 1 / √2 := by
  rw [threshold_eq (by norm_num)]
  norm_num

/-- At `q = 3`: `2/√3 ≈ 1.1547`. -/
theorem threshold_three : 2 * sinh (rapidity 3) = 2 / √3 := by
  rw [threshold_eq (by norm_num)]
  norm_num

/-- At `q = 1` (the line): `0`. -/
theorem threshold_one : 2 * sinh (rapidity 1) = 0 := by
  rw [threshold_eq (by norm_num)]
  norm_num

/-- **On the line (`q = 1`) every attractive defect binds.** -/
theorem binds_at_one {V : ℝ} (hV : 0 < V) : ∃ E ψ, 2 < E ∧ IsBoundState 1 V E ψ := by
  obtain ⟨E, ψ, hE, hb⟩ := (bound_state_iff (q := 1) (V := V) one_pos).2 (by rw [threshold_one]; exact hV)
  exact ⟨E, ψ, by simpa using hE, hb⟩

/-- **The old note's `1/√q` is right only at `q = 2`.** -/
theorem threshold_eq_inv_sqrt_iff {q : ℝ} (hq : 0 < q) : 2 * sinh (rapidity q) = 1 / √q ↔ q = 2 := by
  have hs : 0 < √q := sqrt_pos.2 hq
  rw [threshold_eq hq, div_left_inj' hs.ne']
  constructor <;> intro h <;> linarith

/-- `2 sinh 2η = (q² − 1)/q`. -/
theorem two_sinh_two_rapidity {q : ℝ} (hq : 0 < q) : 2 * sinh (2 * rapidity q) = (q ^ 2 - 1) / q := by
  have hs : 0 < √q := sqrt_pos.2 hq
  have hss : √q ^ 2 = q := sq_sqrt hq.le
  rw [sinh_two_mul, sinh_rapidity hq, cosh_rapidity hq]
  field_simp
  rw [hss]
  ring

/-- **At `V = (q² − 1)/q = 2 sinh 2η` the bound state sits at the vacuum `E = q + 1`**, with `ψ_r = q^{−r}`
(`ξ = η`: the bound state's rapidity is the vacuum's). -/
theorem vacuum_bound_state {q : ℝ} (hq : 1 < q) :
    IsBoundState q ((q ^ 2 - 1) / q) (q + 1) (fun r => q⁻¹ ^ r) := by
  have hq0 : 0 < q := by linarith
  have hb := isBoundState_decaying (c := 1) hq0 (show 0 < rapidity q by
    unfold rapidity; have := Real.log_pos hq; linarith) one_ne_zero
  rw [← two_mul, two_sinh_two_rapidity hq0, ← vacuum_eq hq0, exp_neg_rapidity hq0] at hb
  have hd : (√q)⁻¹ / √q = q⁻¹ := by
    rw [div_eq_mul_inv, ← mul_inv, mul_self_sqrt hq0.le]
  rw [hd] at hb
  simpa only [one_mul] using hb

/-- **The energy is forced**: any radial bound state at `V = (q² − 1)/q` has `E = q + 1`. -/
theorem vacuum_energy {q E : ℝ} {ψ : ℕ → ℝ} (hq : 1 < q) (hb : IsBoundState q ((q ^ 2 - 1) / q) E ψ) :
    E = q + 1 := by
  have hq0 : 0 < q := by linarith
  have hVpos : 0 < (q ^ 2 - 1) / q := by
    apply div_pos _ hq0
    nlinarith
  rcases bound_state_classification hq0 hb with h | h
  · rw [h.2.2, ← two_sinh_two_rapidity hq0, mul_div_cancel_left₀ _ two_ne_zero, arsinh_sinh,
      show 2 * rapidity q - rapidity q = rapidity q by ring, ← vacuum_eq hq0]
  · have := sinh_rapidity_nonneg hq.le
    linarith [h.2.1]

/-- **`q = 2`**: `V = 3/2` puts the bound state at `E = 3`, `ψ_r = 2^{−r}`. -/
theorem vacuum_bound_state_two : IsBoundState 2 (3 / 2) 3 (fun r => (2 : ℝ)⁻¹ ^ r) := by
  have h := vacuum_bound_state (q := 2) (by norm_num)
  norm_num at h ⊢
  exact h

/-- At `q = 2` the vacuum bound state sits `3 − 2√2 = (√2 − 1)²` above the band edge `2√2`. -/
theorem binding_two : (3 : ℝ) - 2 * √2 = (√2 - 1) ^ 2 := by
  have h : √(2 : ℝ) ^ 2 = 2 := sq_sqrt (by norm_num)
  linear_combination -h

/-! ## The Green function at the root -/

/-- **The Green function at the root** at `E = 2√q cosh ξ`: `G = 1/(E − (q + 1)m)`, `m = e^{−ξ}/√q` the self-energy of
one branch. `ξ = 0` is the band edge `E = 2√q`. -/
noncomputable def rootGreen (q ξ : ℝ) : ℝ := 1 / (2 * √q * cosh ξ - (q + 1) * (exp (-ξ) / √q))

theorem rootGreen_eq {q : ℝ} (hq : 0 < q) (ξ : ℝ) : rootGreen q ξ = 1 / (2 * sinh (rapidity q + ξ)) := by
  rw [rootGreen, root_value hq]

/-- **`g_r = G m^r` solves `(E − A)g = δ₀`** in the radial sector and is normalisable (`q ≥ 1`, `ξ > 0`). -/
theorem green_solves {q ξ : ℝ} (hq : 1 ≤ q) (hξ : 0 < ξ) :
    2 * √q * cosh ξ * (rootGreen q ξ * 1) - (q + 1) * (rootGreen q ξ * (exp (-ξ) / √q)) = 1 ∧
      BulkEq q (2 * √q * cosh ξ) (fun r => rootGreen q ξ * (exp (-ξ) / √q) ^ r) ∧
      Normalisable q (fun r => rootGreen q ξ * (exp (-ξ) / √q) ^ r) := by
  have hq0 : 0 < q := by linarith
  have hpos : 0 < sinh (rapidity q + ξ) := by
    rw [sinh_pos_iff]
    have := Real.log_nonneg hq
    unfold rapidity
    linarith
  have hG : rootGreen q ξ ≠ 0 := by
    rw [rootGreen_eq hq0]
    positivity
  refine ⟨?_, bulk_decaying hq0 ξ _, (normalisable_decaying_iff hq0 hG).2 hξ⟩
  have h := root_value hq0 ξ
  have e : 2 * √q * cosh ξ * (rootGreen q ξ * 1) - (q + 1) * (rootGreen q ξ * (exp (-ξ) / √q)) =
      rootGreen q ξ * (2 * √q * cosh ξ - (q + 1) * (exp (-ξ) / √q)) := by ring
  rw [e, h, rootGreen_eq hq0]
  field_simp

/-- **It is the only one** (`q ≥ 1`, `ξ > 0`): a normalisable radial `g` with `(E − A)g = δ₀` is `G m^r`. -/
theorem green_unique {q ξ : ℝ} (hq : 1 ≤ q) (hξ : 0 < ξ) {g : ℕ → ℝ}
    (h0 : 2 * √q * cosh ξ * g 0 - (q + 1) * g 1 = 1) (hb : BulkEq q (2 * √q * cosh ξ) g)
    (hn : Normalisable q g) : g = fun r => rootGreen q ξ * (exp (-ξ) / √q) ^ r := by
  have hq0 : 0 < q := by linarith
  have hg := normalisable_bulk_decaying hq0 hξ hb hn
  have hv := root_value hq0 ξ
  have hpos : 0 < sinh (rapidity q + ξ) := by
    rw [sinh_pos_iff]
    have := Real.log_nonneg hq
    unfold rapidity
    linarith
  have hg0 : g 0 = rootGreen q ξ := by
    rw [hg 1, pow_one] at h0
    rw [rootGreen_eq hq0, eq_div_iff (by positivity)]
    linear_combination h0 - g 0 * hv
  funext r
  rw [hg r, hg0]

/-- **Koster–Slater**: a radial bound state at `E = 2√q cosh ξ` (`ξ > 0`, `q ≥ 1`) exists iff `V G(E) = 1`. -/
theorem bound_state_iff_green {q V ξ : ℝ} (hq : 1 ≤ q) (hξ : 0 < ξ) :
    (∃ ψ, IsBoundState q V (2 * √q * cosh ξ) ψ) ↔ V * rootGreen q ξ = 1 := by
  have hq0 : 0 < q := by linarith
  have hs : 0 < √q := sqrt_pos.2 hq0
  have hpos : 0 < sinh (rapidity q + ξ) := by
    rw [sinh_pos_iff]
    have := Real.log_nonneg hq
    unfold rapidity
    linarith
  rw [rootGreen_eq hq0]
  constructor
  · rintro ⟨ψ, hb⟩
    have hE : 2 * √q < 2 * √q * cosh ξ := by
      have := one_lt_cosh.2 hξ.ne'
      nlinarith
    obtain ⟨ξ', hξ', hE', hV, -⟩ := bound_state_above hq0 hb hE
    have hcosh : cosh ξ = cosh ξ' := by
      have := mul_left_cancel₀ (by positivity : (2 * √q) ≠ 0) hE'
      exact this
    have : ξ = ξ' := by
      rw [← arcosh_cosh hξ.le, ← arcosh_cosh hξ'.le, hcosh]
    rw [hV, ← this]
    field_simp
  · intro h
    have hV : V = 2 * sinh (rapidity q + ξ) := by
      field_simp at h
      linarith
    exact ⟨_, hV ▸ isBoundState_decaying hq0 hξ one_ne_zero⟩

/-- **The Green function at the band edge**: `G(2√q) = √q/(q − 1)`. -/
theorem rootGreen_zero {q : ℝ} (hq : 0 < q) (hq1 : q ≠ 1) : rootGreen q 0 = √q / (q - 1) := by
  have hs : 0 < √q := sqrt_pos.2 hq
  have hsub : q - 1 ≠ 0 := sub_ne_zero.2 hq1
  rw [rootGreen_eq hq, add_zero, threshold_eq hq]
  field_simp

/-- The band-edge value is the limit from above the band: `G(E) → √q/(q − 1)` as `E ↓ 2√q` (`ξ ↓ 0`). -/
theorem tendsto_rootGreen {q : ℝ} (hq : 0 < q) (hq1 : q ≠ 1) :
    Tendsto (rootGreen q) (𝓝[>] 0) (𝓝 (√q / (q - 1))) := by
  have hne : 2 * sinh (rapidity q + 0) ≠ 0 := by
    rw [add_zero, threshold_eq hq]
    have hs : 0 < √q := sqrt_pos.2 hq
    exact div_ne_zero (sub_ne_zero.2 hq1) hs.ne'
  have hc : ContinuousAt (fun ξ => 1 / (2 * sinh (rapidity q + ξ))) 0 :=
    ContinuousAt.div continuousAt_const (by fun_prop) hne
  have heq : rootGreen q = fun ξ => 1 / (2 * sinh (rapidity q + ξ)) := funext (rootGreen_eq hq)
  rw [← rootGreen_zero hq hq1, heq]
  exact tendsto_nhdsWithin_of_tendsto_nhds hc.tendsto

/-- **The threshold is `1/G(2√q)`.** -/
theorem threshold_eq_inv_green {q : ℝ} (hq : 0 < q) : 2 * sinh (rapidity q) = 1 / rootGreen q 0 := by
  rw [rootGreen_eq hq, add_zero, one_div_one_div]

end RH.TreeTrapping
