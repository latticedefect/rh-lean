import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.NumberTheory.ModularForms.JacobiTheta.Bounds

/-!
# `BoundaryDecayMechanism` — polynomial weight times exponential decay vanishes

## Context

`TransportSymmetryKernel.lean`'s layer 2 (`sage/174_boundary_deficiency.py`'s
`R(s) := I(s) + (s+1)J(s)` check): whether the boundary term
`[u^{s+1}·ψ_ij(u)·ψ_kl(u)]` vanishes at `u → 0` and `u → ∞` for the theta-
difference functions `ψ_{a,b}(u) = θ_a(u) - θ_b(u)`. `sage/179_boundary_term_
direct_eval.py` (this session) evaluated this integrand directly at extreme
`u` and found it small at both ends (`~1e-28` to `~1e-113` at the sampled
points) — consistent with, but not a proof of, vanishing.

## The mechanism, isolated

Tom's point, same shape as `TransportSymmetryKernel`: don't leave this as a
numerical trend — the u → ∞ half has a standard, provable mechanism: theta
functions decay exponentially (`θ_a(u) = Σ exp(-π(n+a)²u)`, so each term, and
hence the sum, is bounded by a constant times `exp(-b·u)` for suitable `b`),
and polynomial growth never beats exponential decay. This file proves that
mechanism in general form, citing Mathlib's own
`tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero`
(`Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics`, `x^s·exp(-b·x) → 0`).

## Honest scope, updated

`tendsto_rpow_mul_of_exp_decay` takes the exponential bounds on `f, g` as
HYPOTHESES (`hf`, `hg`). Those hypotheses are NOT free-standing assumptions —
`psiShift_isBigO_exp` below discharges them for the actual `ψ_{a,b}` from
Mathlib's OWN theta bound, `HurwitzKernelBounds.isBigO_atTop_F_int_zero_sub`
(`Mathlib.NumberTheory.ModularForms.JacobiTheta.Bounds`, already proved,
zero sorry, standard trio). `boundary_integrand_tendsto_zero_atTop` composes
both into the actual `u → ∞` half of the boundary term, fully closed, zero
sorry, for any shifts `a, b, c, d` that are not integers (i.e. nonzero in
`UnitAddCircle`) — exactly the shifts `sage/174_boundary_deficiency.py` uses
(`1/5, 2/5, 1/3, 1/7, 3/7`, all non-integer). The `u → 0` half is a
DIFFERENT, separate question (governed by the modular transformation law,
not this mechanism) and is NOT addressed by this file at all — `layer 2` of
`TransportSymmetryKernel.lean` is therefore now HALF-closed: `u → ∞` proved,
`u → 0` still open. Separately, and NOT resolved here: the integration-by-
parts identity `R(s) = [boundary] + J(s)` (worked out this session) means
this `u → ∞` boundary-vanishing result does not, by itself, give `R = 0`
(the actual symmetry criterion `sage/174`'s own comment states) — it gives
`R = J` in that limit, a fact whose relationship to `iD`'s symmetry has NOT
been reconciled and is flagged, not resolved, here.
-/

namespace RiemannHypothesis.BoundaryDecayMechanism

open Filter Topology

/-- **Polynomial weight times a product of two exponentially-decaying
functions tends to `0` at `+∞`.** If `f, g` are each eventually bounded by
`C·exp(-b·u)` for some `b > 0`, then `u^s·(f u·g u) → 0` as `u → ∞`, for
ANY real exponent `s` — polynomial growth never beats exponential decay.
Proved via Mathlib's `tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero` applied
at rate `2b` (from squaring the two decay bounds) and the squeeze theorem
(`tendsto_of_tendsto_of_tendsto_of_le_of_le'`). -/
theorem tendsto_rpow_mul_of_exp_decay (s b C : ℝ) (hb : 0 < b) (f g : ℝ → ℝ)
    (hf : ∀ᶠ u in atTop, |f u| ≤ C * Real.exp (-b * u))
    (hg : ∀ᶠ u in atTop, |g u| ≤ C * Real.exp (-b * u)) :
    Tendsto (fun u : ℝ => u ^ s * (f u * g u)) atTop (nhds 0) := by
  set h : ℝ → ℝ := fun u => C ^ 2 * (u ^ s * Real.exp (-(2 * b) * u)) with hh_def
  have hh0 : Tendsto h atTop (nhds 0) := by
    have := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero s (2 * b) (by linarith)).const_mul (C ^ 2)
    simpa [hh_def] using this
  have hmain : ∀ᶠ u in atTop, u ^ s * |f u * g u| ≤ h u := by
    filter_upwards [hf, hg, eventually_ge_atTop (0:ℝ)] with u hfu hgu hu0
    have hprod : |f u * g u| ≤ (C * Real.exp (-b * u)) ^ 2 := by
      rw [abs_mul]
      calc |f u| * |g u| ≤ (C * Real.exp (-b * u)) * (C * Real.exp (-b * u)) :=
            mul_le_mul hfu hgu (abs_nonneg _) (le_trans (abs_nonneg _) hfu)
        _ = (C * Real.exp (-b * u)) ^ 2 := by ring
    calc u ^ s * |f u * g u| ≤ u ^ s * (C * Real.exp (-b * u)) ^ 2 :=
          mul_le_mul_of_nonneg_left hprod (Real.rpow_nonneg hu0 s)
      _ = h u := by
          simp only [hh_def]
          rw [show (-(2 * b) * u) = (-b * u) + (-b * u) by ring, Real.exp_add]
          ring
  have hub : ∀ᶠ u in atTop, u ^ s * (f u * g u) ≤ h u := by
    filter_upwards [hmain, eventually_ge_atTop (0:ℝ)] with u hm hu0
    exact (mul_le_mul_of_nonneg_left (le_abs_self _) (Real.rpow_nonneg hu0 s)).trans hm
  have hlb : ∀ᶠ u in atTop, -h u ≤ u ^ s * (f u * g u) := by
    filter_upwards [hmain, eventually_ge_atTop (0:ℝ)] with u hm hu0
    have h1 : -(u ^ s * |f u * g u|) ≤ u ^ s * (f u * g u) := by
      rw [← mul_neg]
      exact mul_le_mul_of_nonneg_left (neg_abs_le _) (Real.rpow_nonneg hu0 s)
    linarith [hm]
  have hh0' : Tendsto (fun u => -h u) atTop (nhds 0) := by
    simpa using hh0.neg
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hh0' hh0 hlb hub

open HurwitzKernelBounds

/-- **The theta-difference shift**: `θ_a(t) = Σ'_{n:ℤ} exp(-π(n+a)²t)`, matching
`sage/174_boundary_deficiency.py`'s `theta(a, u)` (there a finite truncation
for numerics; here the true infinite sum, `HurwitzKernelBounds.F_int 0 a t`
with weight `k = 0`, i.e. `|n+a|^0 = 1`). -/
noncomputable def thetaShift (a : ℝ) (t : ℝ) : ℝ := F_int 0 (a : UnitAddCircle) t

/-- **`θ_a` decays exponentially**, for any non-integer shift `a` (the case
`sage/174`'s five shifts `1/5, 2/5, 1/3, 1/7, 3/7` are all in) — Mathlib's own
`isBigO_atTop_F_int_zero_sub` specialized to the `a ≠ 0` branch (where the
subtracted constant is `0`), unpacked from `IsBigO` to an explicit bound. -/
theorem thetaShift_isBigO_exp (a : ℝ) (ha : (a : UnitAddCircle) ≠ 0) :
    ∃ p C : ℝ, 0 < p ∧ ∀ᶠ t in atTop, |thetaShift a t| ≤ C * Real.exp (-p * t) := by
  obtain ⟨p, hp, hbO⟩ := isBigO_atTop_F_int_zero_sub (a : UnitAddCircle)
  simp only [ha, if_false, sub_zero] at hbO
  obtain ⟨C, hC⟩ := hbO.bound
  refine ⟨p, C, hp, ?_⟩
  filter_upwards [hC] with t ht
  simpa only [thetaShift, Real.norm_eq_abs, abs_of_pos (Real.exp_pos (-p * t))] using ht

/-- **`ψ_{a,b} = θ_a - θ_b` decays exponentially**, for non-integer `a, b` —
combining `thetaShift_isBigO_exp` at both shifts, weakened to their shared
(slower) rate `min pa pb`. -/
theorem psiShift_isBigO_exp (a b : ℝ) (ha : (a : UnitAddCircle) ≠ 0)
    (hb : (b : UnitAddCircle) ≠ 0) :
    ∃ p C : ℝ, 0 < p ∧
      ∀ᶠ t in atTop, |thetaShift a t - thetaShift b t| ≤ C * Real.exp (-p * t) := by
  obtain ⟨pa, Ca, hpa, hCa⟩ := thetaShift_isBigO_exp a ha
  obtain ⟨pb, Cb, hpb, hCb⟩ := thetaShift_isBigO_exp b hb
  refine ⟨min pa pb, Ca + Cb, lt_min hpa hpb, ?_⟩
  filter_upwards [hCa, hCb, eventually_ge_atTop (0:ℝ)] with t hta htb ht0
  have hCa0 : 0 ≤ Ca := by
    by_contra h
    push_neg at h
    have : Ca * Real.exp (-pa * t) < 0 := mul_neg_of_neg_of_pos h (Real.exp_pos _)
    linarith [abs_nonneg (thetaShift a t), hta]
  have hCb0 : 0 ≤ Cb := by
    by_contra h
    push_neg at h
    have : Cb * Real.exp (-pb * t) < 0 := mul_neg_of_neg_of_pos h (Real.exp_pos _)
    linarith [abs_nonneg (thetaShift b t), htb]
  have hea : Real.exp (-pa * t) ≤ Real.exp (-min pa pb * t) := by
    apply Real.exp_le_exp.mpr; nlinarith [min_le_left pa pb]
  have heb : Real.exp (-pb * t) ≤ Real.exp (-min pa pb * t) := by
    apply Real.exp_le_exp.mpr; nlinarith [min_le_right pa pb]
  calc |thetaShift a t - thetaShift b t| ≤ |thetaShift a t| + |thetaShift b t| := abs_sub _ _
    _ ≤ Ca * Real.exp (-pa * t) + Cb * Real.exp (-pb * t) := add_le_add hta htb
    _ ≤ Ca * Real.exp (-min pa pb * t) + Cb * Real.exp (-min pa pb * t) :=
        add_le_add (mul_le_mul_of_nonneg_left hea hCa0) (mul_le_mul_of_nonneg_left heb hCb0)
    _ = (Ca + Cb) * Real.exp (-min pa pb * t) := by ring

/-- **The actual boundary term vanishes as `u → ∞`**, for the real
`ψ_{a,b}, ψ_{c,d}` used in `sage/174_boundary_deficiency.py` — the composition
of `psiShift_isBigO_exp` (applied twice, weakened to a shared rate) with
`tendsto_rpow_mul_of_exp_decay`. Closes the `u → ∞` half of
`TransportSymmetryKernel.lean`'s layer 2, for any four non-integer shifts. -/
theorem boundary_integrand_tendsto_zero_atTop (s a b c d : ℝ)
    (ha : (a : UnitAddCircle) ≠ 0) (hb : (b : UnitAddCircle) ≠ 0)
    (hc : (c : UnitAddCircle) ≠ 0) (hd : (d : UnitAddCircle) ≠ 0) :
    Tendsto (fun u : ℝ =>
      u ^ s * ((thetaShift a u - thetaShift b u) * (thetaShift c u - thetaShift d u)))
      atTop (nhds 0) := by
  obtain ⟨p1, C1, hp1, hC1⟩ := psiShift_isBigO_exp a b ha hb
  obtain ⟨p2, C2, hp2, hC2⟩ := psiShift_isBigO_exp c d hc hd
  set p := min p1 p2 with hp_def
  set C := max C1 C2 with hC_def
  have hC10 : 0 ≤ C1 := by
    obtain ⟨t, ht⟩ := hC1.exists
    by_contra hneg
    push_neg at hneg
    have : C1 * Real.exp (-p1 * t) < 0 := mul_neg_of_neg_of_pos hneg (Real.exp_pos _)
    linarith [abs_nonneg (thetaShift a t - thetaShift b t)]
  have hC20 : 0 ≤ C2 := by
    obtain ⟨t, ht⟩ := hC2.exists
    by_contra hneg
    push_neg at hneg
    have : C2 * Real.exp (-p2 * t) < 0 := mul_neg_of_neg_of_pos hneg (Real.exp_pos _)
    linarith [abs_nonneg (thetaShift c t - thetaShift d t)]
  have hC0 : 0 ≤ C := le_trans hC10 (le_max_left C1 C2)
  have hC1' : ∀ᶠ t in atTop, |thetaShift a t - thetaShift b t| ≤ C * Real.exp (-p * t) := by
    filter_upwards [hC1, eventually_ge_atTop (0:ℝ)] with t ht ht0
    calc |thetaShift a t - thetaShift b t| ≤ C1 * Real.exp (-p1 * t) := ht
      _ ≤ C * Real.exp (-p * t) :=
          mul_le_mul (le_max_left C1 C2) (Real.exp_le_exp.mpr (by nlinarith [min_le_left p1 p2]))
            (Real.exp_pos _).le hC0
  have hC2' : ∀ᶠ t in atTop, |thetaShift c t - thetaShift d t| ≤ C * Real.exp (-p * t) := by
    filter_upwards [hC2, eventually_ge_atTop (0:ℝ)] with t ht ht0
    calc |thetaShift c t - thetaShift d t| ≤ C2 * Real.exp (-p2 * t) := ht
      _ ≤ C * Real.exp (-p * t) :=
          mul_le_mul (le_max_right C1 C2) (Real.exp_le_exp.mpr (by nlinarith [min_le_right p1 p2]))
            (Real.exp_pos _).le hC0
  exact tendsto_rpow_mul_of_exp_decay s p C (lt_min hp1 hp2) _ _ hC1' hC2'

end RiemannHypothesis.BoundaryDecayMechanism
