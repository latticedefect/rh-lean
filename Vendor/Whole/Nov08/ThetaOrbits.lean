-- VENDORED from intake/raw/plans_2026-11-08/jacobian_specZ/ThetaOrbits.lean@c1e6da4b (whole file, sealed as it is; source sha256 67f4ce5196001351d2af4dfc3aa14306225d3ddca6dc8bbbebadd81faf2f60bb): only the import lines are mapped to the
-- build's modules.
-- Generator: scripts/seal_whole.py. Do not edit; regenerate.
import Mathlib
import Definitions.Def_RH_DoorsMisc_RiemannRoch
import Theorems.Thm_RH_RiemannRochAttack_arakelov_rr

/-!
# ThetaOrbits: does `h⁰` extend from the generic fibre to the prime circles?

Tom: "Yes, test it". The question, checks and verdict rule are registered in `NOTES.md` (§ "Test: does h⁰ extend …"),
committed before this file.

The sealed `RH.RiemannRochAttack.arakelov_rr` is Riemann–Roch for the Arakelov divisors `(ℤ, e^{−d}|·|)` of `Spec Z̄`:
`h0Ar d − h0Ar (−d) = d`, with `h0Ar d = log θ(e^{−2d})`. In Connes–Consani's Picard monoid these lattices `cℤ` form the generic
fibre `C_η`. The fibre over a prime `p` is the circle `C_p` of subgroups `cℤ[1/p] ⊂ ℝ`. Here:

* `hasSum_lattice`, `h0_scale`: the theta sum over the lattice `cℤ` is `thetaR (c²)`, and `log thetaR (c²) = h0Ar (−log c)`.
  This is `h⁰(cℤ) = log Σ_{x ∈ cℤ} e^{−πx²}` on the generic fibre.
* (a) `not_summable_zInvScaled`: the theta sum over `cℤ[1/p]` is not summable.
* (b) `mem_zInvScaled_iff_chain`, `chain_mono`, `h0_chain`: `cℤ[1/p]` is the increasing union of the cyclic groups
  `J_k = (c/p^k)ℤ`, and `h⁰(J_k) = h0Ar (−log c + k log p)`.
* (c) `rr_chain`, `dual_lattice`, `dual_zInvScaled`, `tendsto_dual_side`:
  - the dual of `J_k` in `ℝ` is `(p^k/c)ℤ`, and Riemann–Roch along the chain is the sealed `arakelov_rr`;
  - the dual of `cℤ[1/p]` is `{0}`, and the dual side `h⁰(J_k^⊥) → 0 = h⁰({0})`.
* (d) `renormalized_limit`, `zInvScaled_mul_p`, `renormalized_moves`:
  - `h⁰(J_k) − k log p → −log c`;
  - `c` and `pc` give the same subgroup `cℤ[1/p]`, but their limits differ by `log p`.

  So the renormalised `h⁰` is the coordinate of `ℝ/(log p)ℤ`, not a function on `C_p`.
* `increment_tendsto`: `h⁰(J_{k+1}) − h⁰(J_k) → log p`.

Why it is on the proof path: the Riemann–Roch door (`RH.RiemannRochAttack`) has a genuine Riemann–Roch only on the generic
fibre. These statements decide whether it reaches the primes, where the prime comb of the Weil form lives.

Intake (not built). Compile: `lake env lean intake/raw/plans_2026-11-08/jacobian_specZ/ThetaOrbits.lean`.
-/

namespace RH.JacobianSpecZ

open Filter Topology
open RH.RiemannRochAttack RH.Thesis.Polya.HZero

/-! ## The generic fibre: the theta sum over `cℤ` -/

/-- `Σ_{n ∈ ℤ} e^{−π(cn)²} = thetaR (c²)` for `c ≠ 0`. -/
theorem hasSum_lattice {c : ℝ} (hc : c ≠ 0) :
    HasSum (fun n : ℤ => Real.exp (-Real.pi * (c * n) ^ 2)) (thetaR (c ^ 2)) := by
  have ht : 0 < c ^ 2 := by positivity
  set τ : ℂ := Complex.I * ((c ^ 2 : ℝ) : ℂ) with hτ
  have him : 0 < τ.im := by
    simp only [τ, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      one_mul, zero_add]
    exact ht
  have hs : Summable (fun n : ℤ => Complex.exp (Real.pi * Complex.I * (n : ℂ) ^ 2 * τ)) := by
    have := (summable_jacobiTheta₂_term_iff 0 τ).2 him
    simpa [jacobiTheta₂_term] using this
  have h1 : HasSum (fun n : ℤ => Complex.exp (Real.pi * Complex.I * (n : ℂ) ^ 2 * τ)) (jacobiTheta τ) :=
    hs.hasSum
  rw [hτ, jacobiTheta_I_mul_eq _ ht] at h1
  have hterm : ∀ n : ℤ, Complex.exp (Real.pi * Complex.I * (n : ℂ) ^ 2 * (Complex.I * ((c ^ 2 : ℝ) : ℂ)))
      = ((Real.exp (-Real.pi * (c * n) ^ 2) : ℝ) : ℂ) := by
    intro n
    have e : (Real.pi : ℂ) * Complex.I * (n : ℂ) ^ 2 * (Complex.I * ((c ^ 2 : ℝ) : ℂ))
        = ((-Real.pi * (c * n) ^ 2 : ℝ) : ℂ) := by
      have h : (Real.pi : ℂ) * Complex.I * (n : ℂ) ^ 2 * (Complex.I * ((c ^ 2 : ℝ) : ℂ))
          = (Real.pi : ℂ) * (n : ℂ) ^ 2 * ((c ^ 2 : ℝ) : ℂ) * (Complex.I * Complex.I) := by ring
      rw [h, Complex.I_mul_I]
      push_cast; ring
    rw [e, Complex.ofReal_exp]
  simp_rw [hterm] at h1
  have hval : (1 : ℂ) + 2 * ((psi (c ^ 2) : ℝ) : ℂ) = ((thetaR (c ^ 2) : ℝ) : ℂ) := by
    simp only [thetaR]; push_cast; ring
  rw [hval] at h1
  exact Complex.hasSum_ofReal.1 h1

/-- `h⁰(cℤ) = log thetaR (c²) = h0Ar (−log c)` for `c > 0`: the lattice `cℤ` is the Arakelov divisor of degree `−log c`. -/
theorem h0_scale {c : ℝ} (hc : 0 < c) : Real.log (thetaR (c ^ 2)) = h0Ar (-Real.log c) := by
  unfold h0Ar
  congr 2
  rw [show -2 * -Real.log c = Real.log c + Real.log c by ring, Real.exp_add, Real.exp_log hc]
  ring

/-! ## (a) The theta sum over `cℤ[1/p]` diverges -/

/-- `cℤ[1/p] = {c a / p^k}` as a predicate on `ℝ`. -/
def InZInvScaled (c : ℝ) (p : ℕ) (x : ℝ) : Prop := ∃ k : ℕ, ∃ a : ℤ, x = c * a / (p : ℝ) ^ k

/-- **(a)** For `c ≠ 0`, `Σ_{x ∈ cℤ[1/p]} e^{−πx²}` is not summable: the naive `h⁰` is infinite on `C_p`. -/
theorem not_summable_zInvScaled {c : ℝ} (hc : c ≠ 0) {p : ℕ} (hp : p.Prime) :
    ¬ Summable (fun x : {x : ℝ // InZInvScaled c p x} => Real.exp (-Real.pi * (x : ℝ) ^ 2)) := by
  intro hs
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_lt.le
  let i : ℕ → {x : ℝ // InZInvScaled c p x} := fun k => ⟨c / (p : ℝ) ^ k, k, 1, by simp⟩
  have hinj : Function.Injective i := by
    intro k j h
    have h' : c / (p : ℝ) ^ k = c / (p : ℝ) ^ j := congrArg Subtype.val h
    have hk : (p : ℝ) ^ k ≠ 0 := by positivity
    have hj : (p : ℝ) ^ j ≠ 0 := by positivity
    rw [div_eq_div_iff hk hj] at h'
    have h2 : ((p ^ j : ℕ) : ℝ) = ((p ^ k : ℕ) : ℝ) := by
      push_cast; exact mul_left_cancel₀ hc h'
    exact (Nat.pow_right_injective hp.two_le (by exact_mod_cast h2)).symm
  have ht := (hs.comp_injective hinj).tendsto_atTop_zero
  have hlow : ∀ k : ℕ, Real.exp (-Real.pi * c ^ 2)
      ≤ ((fun x : {x : ℝ // InZInvScaled c p x} => Real.exp (-Real.pi * (x : ℝ) ^ 2)) ∘ i) k := by
    intro k
    simp only [Function.comp, i]
    apply Real.exp_le_exp.2
    have hpk : (1 : ℝ) ≤ ((p : ℝ) ^ k) ^ 2 := one_le_pow₀ (one_le_pow₀ hp1)
    have : (c / (p : ℝ) ^ k) ^ 2 ≤ c ^ 2 := by
      rw [div_pow]; exact div_le_self (sq_nonneg c) hpk
    nlinarith [Real.pi_pos]
  have := ge_of_tendsto' ht hlow
  linarith [Real.exp_pos (-Real.pi * c ^ 2)]

/-! ## (b) The chain `J_k = (c/p^k)ℤ` -/

/-- `x ∈ cℤ[1/p]` iff `x ∈ J_k = (c/p^k)ℤ` for some `k`. -/
theorem mem_zInvScaled_iff_chain (c : ℝ) (p : ℕ) (x : ℝ) :
    InZInvScaled c p x ↔ ∃ k : ℕ, ∃ a : ℤ, x = c / (p : ℝ) ^ k * a := by
  unfold InZInvScaled
  constructor <;> rintro ⟨k, a, rfl⟩ <;> exact ⟨k, a, by ring⟩

/-- `J_k ⊆ J_{k+1}`. -/
theorem chain_mono {c : ℝ} {p : ℕ} (hp : p ≠ 0) (k : ℕ) (a : ℤ) :
    ∃ b : ℤ, c / (p : ℝ) ^ k * a = c / (p : ℝ) ^ (k + 1) * b := by
  have hp' : (p : ℝ) ≠ 0 := by exact_mod_cast hp
  refine ⟨a * p, ?_⟩
  push_cast
  field_simp
  ring

/-- **(b)** `h⁰(J_k) = log Σ_{x ∈ J_k} e^{−πx²} = h0Ar (−log c + k log p)`: the level-`k` truncation of the point `cℤ[1/p]`
is the Arakelov divisor of degree `−log c + k log p` on the generic fibre. -/
theorem h0_chain {c : ℝ} (hc : 0 < c) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    HasSum (fun n : ℤ => Real.exp (-Real.pi * (c / (p : ℝ) ^ k * n) ^ 2)) (thetaR ((c / (p : ℝ) ^ k) ^ 2)) ∧
      Real.log (thetaR ((c / (p : ℝ) ^ k) ^ 2)) = h0Ar (-Real.log c + k * Real.log p) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hck : 0 < c / (p : ℝ) ^ k := by positivity
  refine ⟨hasSum_lattice hck.ne', ?_⟩
  rw [h0_scale hck, Real.log_div hc.ne' (by positivity), Real.log_pow]
  ring_nf

/-! ## (c) Riemann–Roch along the chain -/

/-- The dual of the lattice `bℤ` in `ℝ` is `b⁻¹ℤ`: `y·bℤ ⊆ ℤ ↔ y ∈ b⁻¹ℤ`. -/
theorem dual_lattice {b : ℝ} (hb : b ≠ 0) (y : ℝ) :
    (∀ n : ℤ, ∃ m : ℤ, y * (b * n) = m) ↔ ∃ m : ℤ, y = m / b := by
  constructor
  · intro h
    obtain ⟨m, hm⟩ := h 1
    exact ⟨m, by rw [← hm]; push_cast; field_simp⟩
  · rintro ⟨m, rfl⟩ n
    exact ⟨m * n, by push_cast; field_simp⟩

/-- **(c)** Riemann–Roch at level `k`: `h⁰(J_k) − h⁰(J_k^⊥) = deg J_k`. Here `J_k^⊥ = (p^k/c)ℤ`, whose `h⁰` is
`h0Ar (log c − k log p)`; this is the sealed `arakelov_rr` at degree `−log c + k log p`. -/
theorem rr_chain {c : ℝ} (hc : 0 < c) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    Real.log (thetaR (((p : ℝ) ^ k / c) ^ 2)) = h0Ar (Real.log c - k * Real.log p) ∧
      h0Ar (-Real.log c + k * Real.log p) - h0Ar (Real.log c - k * Real.log p) = -Real.log c + k * Real.log p := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hkc : 0 < (p : ℝ) ^ k / c := by positivity
  refine ⟨?_, ?_⟩
  · rw [h0_scale hkc, Real.log_div (by positivity) hc.ne', Real.log_pow]
    ring_nf
  · have := arakelov_rr (-Real.log c + k * Real.log p)
    rwa [show -(-Real.log c + k * Real.log p) = Real.log c - k * Real.log p by ring] at this

/-- **(c)** The dual of `cℤ[1/p]` in `ℝ` is `{0}`. -/
theorem dual_zInvScaled {c : ℝ} (hc : c ≠ 0) {p : ℕ} (hp : p.Prime) {y : ℝ}
    (hy : ∀ x, InZInvScaled c p x → ∃ m : ℤ, y * x = m) : y = 0 := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt |y * c| hp1
  obtain ⟨m, hm⟩ := hy (c * 1 / (p : ℝ) ^ k) ⟨k, 1, by simp⟩
  have hpk : (0 : ℝ) < (p : ℝ) ^ k := by positivity
  have habs : |(m : ℝ)| < 1 := by
    rw [← hm, show y * (c * 1 / (p : ℝ) ^ k) = y * c / (p : ℝ) ^ k by ring, abs_div, abs_of_pos hpk,
      div_lt_one hpk]
    exact hk
  have hm0 : m = 0 := by
    have : |m| < 1 := by exact_mod_cast habs
    exact Int.abs_lt_one_iff.1 this
  rw [hm0, Int.cast_zero, show y * (c * 1 / (p : ℝ) ^ k) = y * c / (p : ℝ) ^ k by ring,
    div_eq_zero_iff] at hm
  rcases hm with h | h
  · exact (mul_eq_zero.1 h).resolve_right hc
  · exact absurd h hpk.ne'

/-- `ψ(t) ≤ e^{−πt}/(1 − e^{−πt})` for `t > 0`. -/
theorem psi_le {t : ℝ} (ht : 0 < t) :
    psi t ≤ Real.exp (-Real.pi * t) / (1 - Real.exp (-Real.pi * t)) := by
  set r := Real.exp (-Real.pi * t) with hr
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r < 1 := by
    rw [hr]; exact (Real.exp_lt_exp.2 (by nlinarith [Real.pi_pos] : -Real.pi * t < 0)).trans_eq Real.exp_zero
  have hle : ∀ n : ℕ, Real.exp (-Real.pi * ((n : ℝ) + 1) ^ 2 * t) ≤ r * r ^ n := by
    intro n
    rw [← pow_succ', hr, ← Real.exp_nat_mul]
    apply Real.exp_le_exp.2
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    push_cast
    nlinarith [mul_nonneg (mul_nonneg Real.pi_pos.le ht.le) (mul_nonneg hn (by linarith : (0 : ℝ) ≤ n + 1))]
  have hg : Summable (fun n : ℕ => r * r ^ n) := (summable_geometric_of_lt_one hr0 hr1).mul_left r
  have hf : Summable (fun n : ℕ => Real.exp (-Real.pi * ((n : ℝ) + 1) ^ 2 * t)) :=
    Summable.of_nonneg_of_le (fun n => (Real.exp_pos _).le) hle hg
  unfold psi
  calc ∑' n : ℕ, Real.exp (-Real.pi * ((n : ℝ) + 1) ^ 2 * t) ≤ ∑' n : ℕ, r * r ^ n :=
        Summable.tsum_le_tsum hle hf hg
    _ = r / (1 - r) := by rw [tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1, div_eq_mul_inv]

/-- `h0Ar (−D) → 0` as `D → ∞`: the `h⁰` of a lattice of huge covolume tends to `0 = h⁰({0})`. -/
theorem tendsto_h0Ar_neg : Tendsto (fun D : ℝ => h0Ar (-D)) atTop (𝓝 0) := by
  -- `ψ(t) → 0` as `t → ∞`
  have hr : Tendsto (fun t : ℝ => Real.exp (-Real.pi * t)) atTop (𝓝 0) := by
    apply Real.tendsto_exp_atBot.comp
    exact tendsto_id.const_mul_atTop_of_neg (by linarith [Real.pi_pos])
  have hq : Tendsto (fun t : ℝ => Real.exp (-Real.pi * t) / (1 - Real.exp (-Real.pi * t))) atTop (𝓝 0) := by
    have := hr.div (tendsto_const_nhds.sub hr) (by norm_num : (1 : ℝ) - 0 ≠ 0)
    rwa [sub_zero, zero_div] at this
  have hpsi : Tendsto psi atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hq ?_ ?_
    · exact Eventually.of_forall fun t => tsum_nonneg fun n => (Real.exp_pos _).le
    · filter_upwards [eventually_gt_atTop 0] with t ht using psi_le ht
  have htheta : Tendsto thetaR atTop (𝓝 1) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).add (hpsi.const_mul 2)
    rw [mul_zero, add_zero] at h
    exact h
  have hlog : Tendsto (fun t => Real.log (thetaR t)) atTop (𝓝 0) := by
    have h := (Real.continuousAt_log one_ne_zero).tendsto.comp htheta
    rw [Real.log_one] at h
    exact h
  have hexp : Tendsto (fun D : ℝ => Real.exp (-2 * -D)) atTop atTop := by
    apply Real.tendsto_exp_atTop.comp
    have : (fun D : ℝ => -2 * -D) = fun D => 2 * D := by ext; ring
    rw [this]
    exact tendsto_id.const_mul_atTop two_pos
  exact hlog.comp hexp

/-- **(c)** Along the chain, the dual side tends to `0 = h⁰({0})`: `h⁰(J_k^⊥) = h0Ar (log c − k log p) → 0`. -/
theorem tendsto_dual_side (c : ℝ) {p : ℕ} (hp : p.Prime) :
    Tendsto (fun k : ℕ => h0Ar (Real.log c - k * Real.log p)) atTop (𝓝 0) := by
  have hlogp : 0 < Real.log p := Real.log_pos (by exact_mod_cast hp.one_lt)
  have hD : Tendsto (fun k : ℕ => (k : ℝ) * Real.log p - Real.log c) atTop atTop :=
    tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop.atTop_mul_const hlogp)
  have := tendsto_h0Ar_neg.comp hD
  refine this.congr fun k => ?_
  simp only [Function.comp]
  congr 1
  ring

/-! ## (d) The renormalised limit and the change of representative -/

/-- **(d)** `h0Ar (d + k log p) − k log p → d`. -/
theorem renormalized_limit (d : ℝ) {p : ℕ} (hp : p.Prime) :
    Tendsto (fun k : ℕ => h0Ar (d + k * Real.log p) - k * Real.log p) atTop (𝓝 d) := by
  have hlogp : 0 < Real.log p := Real.log_pos (by exact_mod_cast hp.one_lt)
  have hD : Tendsto (fun k : ℕ => d + (k : ℝ) * Real.log p) atTop atTop :=
    tendsto_atTop_add_const_left _ _ (tendsto_natCast_atTop_atTop.atTop_mul_const hlogp)
  have h := (tendsto_h0Ar_neg.comp hD).const_add d
  rw [add_zero] at h
  refine h.congr fun k => ?_
  simp only [Function.comp]
  have := arakelov_rr (d + k * Real.log p)
  linarith

/-- `c` and `pc` give the same subgroup: `cℤ[1/p] = (pc)ℤ[1/p]`, the same point of `C_p`. -/
theorem zInvScaled_mul_p {c : ℝ} {p : ℕ} (hp : p ≠ 0) (x : ℝ) :
    InZInvScaled c p x ↔ InZInvScaled (p * c) p x := by
  have hp' : (p : ℝ) ≠ 0 := by exact_mod_cast hp
  constructor
  · rintro ⟨k, a, rfl⟩
    exact ⟨k + 1, a, by rw [pow_succ]; field_simp⟩
  · rintro ⟨k, a, rfl⟩
    exact ⟨k, a * p, by push_cast; ring⟩

/-- **(d)** The renormalised `h⁰` is not a function on `C_p`. The representatives `c` and `pc` of the same point
`cℤ[1/p]` have renormalised limits `−log c` and `−log c − log p`. -/
theorem renormalized_moves {c : ℝ} (hc : 0 < c) {p : ℕ} (hp : p.Prime) :
    (∀ x, InZInvScaled c p x ↔ InZInvScaled (p * c) p x) ∧
      Tendsto (fun k : ℕ => Real.log (thetaR ((c / (p : ℝ) ^ k) ^ 2)) - k * Real.log p) atTop
        (𝓝 (-Real.log c)) ∧
      Tendsto (fun k : ℕ => Real.log (thetaR ((p * c / (p : ℝ) ^ k) ^ 2)) - k * Real.log p) atTop
        (𝓝 (-Real.log c - Real.log p)) ∧
      -Real.log c - Real.log p < -Real.log c := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hlogp : 0 < Real.log p := Real.log_pos (by exact_mod_cast hp.one_lt)
  refine ⟨zInvScaled_mul_p hp.ne_zero, ?_, ?_, by linarith⟩
  · refine (renormalized_limit (-Real.log c) hp).congr fun k => ?_
    rw [(h0_chain hc hp k).2]
  · have hpc : 0 < (p : ℝ) * c := by positivity
    refine (renormalized_limit (-Real.log c - Real.log p) hp).congr fun k => ?_
    rw [(h0_chain hpc hp k).2, Real.log_mul hp0.ne' hc.ne']
    ring_nf

/-- `h⁰(J_{k+1}) − h⁰(J_k) → log p`, the period of `C_p`. -/
theorem increment_tendsto (d : ℝ) {p : ℕ} (hp : p.Prime) :
    Tendsto (fun k : ℕ => h0Ar (d + (k + 1 : ℕ) * Real.log p) - h0Ar (d + k * Real.log p)) atTop
      (𝓝 (Real.log p)) := by
  have h1 := (renormalized_limit d hp).comp (tendsto_add_atTop_nat 1)
  have h2 := renormalized_limit d hp
  have := (h1.sub h2).add_const (Real.log p)
  rw [sub_self, zero_add] at this
  refine this.congr fun k => ?_
  simp only [Function.comp]
  push_cast
  ring

end RH.JacobianSpecZ
