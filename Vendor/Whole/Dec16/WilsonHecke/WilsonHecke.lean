import Vendor.Whole.Dec14.HeckeAngleLaw.HeckeAngleLaw

/-!
# The Hecke edge sits below the spin-½ Wilson ratio's powers

Tom, 2026-12-16: "Add it" (Seth Schultz's note on receipt `2026-12-14_hecke_angle_law`: after matching spin ½,
`0 < W_k < H_k < W₁^k` for every coupling and every `k ≥ 2`, with `W_k` the one-link Wilson ratio and `H_k` the Hecke
edge ratio).

Write `η > 0` for the rapidity, `B_k(η) = Σ_j cosh((k − 2j)η)` for the boost character (`RH.BoostRotation.boostChar`)
and `H_k(η) = (k + 1)/B_k(η)` for the Hecke edge ratio at spin `k/2` (`heckeEdge`; at `η = rapidity q` it is the ratio
`a_k(2√q)/a_k(q + 1)` of `RH.HeckeAngleLaw.edge_ratio`). The Wilson ratio at spin ½ matched to the edge is `sech η`
(`RH.HeckeAngleLaw.wilson_one_eq_edge`).

* **The closed form** (`boostChar_mul_sinh`): `B_k(η) sinh η = sinh((k + 1)η)`.
* **The tanh step** (`tanh_step`, `tanh_step_lt`): `tanh(jη) ≤ j tanh η`, strict for `j ≥ 2`, `η > 0`.
* **One step of the edge is at most one Wilson factor** (`heckeEdge_succ_le`, `heckeEdge_succ_lt`):
  `H_{n+1}/H_n ≤ sech η`, strict from `n = 1` on; equivalently `(n + 2) cosh η · B_n ≤ (n + 1) B_{n+1}`
  (`boostChar_step`, `boostChar_step_lt`), which is the tanh step at `j = n + 1`.
* **Hence the edge is below the Wilson powers** (`boostChar_ge_pow`, `boostChar_gt_pow`, `heckeEdge_lt_sech_pow`):
  `(k + 1) coshᵏ η ≤ B_k(η)`, strict for `k ≥ 2`, i.e. `H_k < sechᵏ η`.
* **On the Wilson side** (`edge_lt_decayRatio_one_pow`, `edge_lt_wilson_one_pow`): for every coupling `β` with
  `r1 β = sech η`, and in particular at `β*(q)` for every `q > 1`, `H_k < (decayRatio 1 β)ᵏ` for every `k ≥ 2`.

**Not proved here** (`WilsonBelowEdge`, stated as a `Prop`): the other half, `0 < decayRatio k β < H_k(η)` when
`r1 β = sech η`. Classically `decayRatio k β = I_{k+1}(2β)/I₁(2β)`; the tree defines it by integrals and has no
Bessel-ratio facts. Receipt `2026-12-16_wilson_hecke`: no failure in 9,499 cases (`β` from `10⁻⁴` to `10⁴`,
`k = 2..60`, 50 digits); the step form `W_{n+1}/W_n < H_{n+1}/H_n` also holds there; the `η⁴` coefficient of
`W_k − H_k` is `−k(k + 2)(k − 1)(k + 3)/180` from the Bessel asymptotic series (`k = 2..7`).
`sandwich_of_wilsonBelowEdge` gives the full chain from it.

Mathlib only past the tree's `RH.BoostRotation`, `RH.ClassGaugeBridge`, `RH.HeckeAngleLaw`; rh-lean's pin.
-/

set_option autoImplicit false

namespace RH.WilsonHecke

open Real RH.BoostRotation RH.ClassGaugeBridge RH.HeckeAngleLaw

/-- **The Hecke edge ratio at spin `k/2`**: `(k + 1)/B_k(η)`, matter at the Ramanujan edge over the vacuum. -/
noncomputable def heckeEdge (k : ℕ) (η : ℝ) : ℝ := (k + 1) / boostChar k η

theorem boostChar_pos (k : ℕ) (η : ℝ) : 0 < boostChar k η := by
  unfold boostChar
  exact Finset.sum_pos (fun j _ => cosh_pos _) ⟨0, by simp⟩

theorem heckeEdge_pos (k : ℕ) (η : ℝ) : 0 < heckeEdge k η := by
  unfold heckeEdge
  exact div_pos (by positivity) (boostChar_pos k η)

/-- **The closed form of the boost character**: `B_k(η) sinh η = sinh((k + 1)η)`. -/
theorem boostChar_mul_sinh (k : ℕ) (η : ℝ) : boostChar k η * sinh η = sinh (((k : ℝ) + 1) * η) := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    match k, ih with
    | 0, _ => simp [boostChar_zero]
    | 1, _ =>
      rw [boostChar_one]
      push_cast
      rw [show ((1 : ℝ) + 1) * η = η + η by ring, sinh_add]
      ring
    | k + 2, ih =>
      rw [boostChar_succ_succ]
      have h1 := ih (k + 1) (by omega)
      have h0 := ih k (by omega)
      push_cast at h1 h0 ⊢
      have e1 : sinh (((k : ℝ) + 2 + 1) * η) =
          sinh (((k : ℝ) + 1 + 1) * η) * cosh η + cosh (((k : ℝ) + 1 + 1) * η) * sinh η := by
        rw [← sinh_add]; congr 1; ring
      have e0 : sinh (((k : ℝ) + 1) * η) =
          sinh (((k : ℝ) + 1 + 1) * η) * cosh η - cosh (((k : ℝ) + 1 + 1) * η) * sinh η := by
        rw [← sinh_sub]; congr 1; ring
      have hr : (2 * cosh η * boostChar (k + 1) η - boostChar k η) * sinh η =
          2 * cosh η * (boostChar (k + 1) η * sinh η) - boostChar k η * sinh η := by ring
      rw [hr, h1, h0, e1, e0]
      ring

/-- **The tanh step**: `sinh(jη) cosh η ≤ j cosh(jη) sinh η` (`tanh(jη) ≤ j tanh η`), `j = n + 1`, `η ≥ 0`. -/
theorem tanh_step {η : ℝ} (hη : 0 ≤ η) (n : ℕ) :
    sinh (((n : ℝ) + 1) * η) * cosh η ≤ ((n : ℝ) + 1) * cosh (((n : ℝ) + 1) * η) * sinh η := by
  induction n with
  | zero => simp [mul_comm]
  | succ n ih =>
    push_cast
    have ha : 0 ≤ sinh (((n : ℝ) + 1) * η) := sinh_nonneg_iff.2 (by positivity)
    have hs : 0 ≤ sinh η := sinh_nonneg_iff.2 hη
    have hc : 0 < cosh η := cosh_pos η
    have hb : 0 < cosh (((n : ℝ) + 1) * η) := cosh_pos _
    rw [show ((n : ℝ) + 1 + 1) * η = ((n : ℝ) + 1) * η + η by ring, sinh_add, cosh_add]
    have h1 := mul_le_mul_of_nonneg_right ih hc.le
    have h2 : 0 ≤ ((n : ℝ) + 1 + 1) * (sinh (((n : ℝ) + 1) * η) * (sinh η * sinh η)) := by positivity
    nlinarith [h1, h2]

/-- **The tanh step is strict from `j = 2` on**, for `η > 0`. -/
theorem tanh_step_lt {η : ℝ} (hη : 0 < η) (n : ℕ) :
    sinh (((n : ℝ) + 2) * η) * cosh η < ((n : ℝ) + 2) * cosh (((n : ℝ) + 2) * η) * sinh η := by
  have ih := tanh_step hη.le n
  have ha : 0 < sinh (((n : ℝ) + 1) * η) := sinh_pos_iff.2 (by positivity)
  have hs : 0 < sinh η := sinh_pos_iff.2 hη
  have hc : 0 < cosh η := cosh_pos η
  rw [show ((n : ℝ) + 2) * η = ((n : ℝ) + 1) * η + η by ring, sinh_add, cosh_add]
  have h1 := mul_le_mul_of_nonneg_right ih hc.le
  have h2 : 0 < ((n : ℝ) + 2) * (sinh (((n : ℝ) + 1) * η) * (sinh η * sinh η)) := by positivity
  nlinarith [h1, h2]

/-- **One step of the boost character**: `(n + 2) cosh η · B_n ≤ (n + 1) B_{n+1}`, for `η > 0`. -/
theorem boostChar_step {η : ℝ} (hη : 0 < η) (n : ℕ) :
    ((n : ℝ) + 2) * cosh η * boostChar n η ≤ ((n : ℝ) + 1) * boostChar (n + 1) η := by
  have hs : 0 < sinh η := sinh_pos_iff.2 hη
  have h0 := boostChar_mul_sinh n η
  have h1 := boostChar_mul_sinh (n + 1) η
  push_cast at h1
  have ht := tanh_step hη.le n
  have e : sinh (((n : ℝ) + 1 + 1) * η) =
      sinh (((n : ℝ) + 1) * η) * cosh η + cosh (((n : ℝ) + 1) * η) * sinh η := by
    rw [← sinh_add]; congr 1; ring
  refine le_of_mul_le_mul_right ?_ hs
  calc ((n : ℝ) + 2) * cosh η * boostChar n η * sinh η
      = ((n : ℝ) + 2) * cosh η * (boostChar n η * sinh η) := by ring
    _ = ((n : ℝ) + 2) * cosh η * sinh (((n : ℝ) + 1) * η) := by rw [h0]
    _ ≤ ((n : ℝ) + 1) * sinh (((n : ℝ) + 1 + 1) * η) := by rw [e]; nlinarith [ht]
    _ = ((n : ℝ) + 1) * boostChar (n + 1) η * sinh η := by rw [mul_assoc, h1]

/-- **The step is strict from `n = 1` on**: `(m + 3) cosh η · B_{m+1} < (m + 2) B_{m+2}`, for `η > 0`. -/
theorem boostChar_step_lt {η : ℝ} (hη : 0 < η) (m : ℕ) :
    ((m : ℝ) + 3) * cosh η * boostChar (m + 1) η < ((m : ℝ) + 2) * boostChar (m + 2) η := by
  have hs : 0 < sinh η := sinh_pos_iff.2 hη
  have h0 := boostChar_mul_sinh (m + 1) η
  have h1 := boostChar_mul_sinh (m + 2) η
  push_cast at h0 h1
  have ht := tanh_step_lt hη m
  have e : sinh (((m : ℝ) + 2 + 1) * η) =
      sinh (((m : ℝ) + 2) * η) * cosh η + cosh (((m : ℝ) + 2) * η) * sinh η := by
    rw [← sinh_add]; congr 1; ring
  have e0 : sinh (((m : ℝ) + 1 + 1) * η) = sinh (((m : ℝ) + 2) * η) := by congr 1; ring
  refine lt_of_mul_lt_mul_right ?_ hs.le
  calc ((m : ℝ) + 3) * cosh η * boostChar (m + 1) η * sinh η
      = ((m : ℝ) + 3) * cosh η * (boostChar (m + 1) η * sinh η) := by ring
    _ = ((m : ℝ) + 3) * cosh η * sinh (((m : ℝ) + 2) * η) := by rw [h0, e0]
    _ < ((m : ℝ) + 2) * sinh (((m : ℝ) + 2 + 1) * η) := by rw [e]; nlinarith [ht]
    _ = ((m : ℝ) + 2) * boostChar (m + 2) η * sinh η := by rw [mul_assoc, h1]

/-- **The edge's character dominates**: `(k + 1) coshᵏ η ≤ B_k(η)` for `η > 0`. -/
theorem boostChar_ge_pow {η : ℝ} (hη : 0 < η) (k : ℕ) : ((k : ℝ) + 1) * cosh η ^ k ≤ boostChar k η := by
  induction k with
  | zero => simp [boostChar_zero]
  | succ n ih =>
    have hst := boostChar_step hη n
    have hc : 0 < cosh η := cosh_pos η
    push_cast
    have key : ((n : ℝ) + 1) * (((n : ℝ) + 1 + 1) * cosh η ^ (n + 1)) ≤
        ((n : ℝ) + 1) * boostChar (n + 1) η := by
      calc ((n : ℝ) + 1) * (((n : ℝ) + 1 + 1) * cosh η ^ (n + 1))
          = ((n : ℝ) + 2) * cosh η * (((n : ℝ) + 1) * cosh η ^ n) := by ring
        _ ≤ ((n : ℝ) + 2) * cosh η * boostChar n η := by gcongr
        _ ≤ ((n : ℝ) + 1) * boostChar (n + 1) η := hst
    exact le_of_mul_le_mul_left key (by positivity)

/-- **Strictly, from spin 1 on**: `(k + 1) coshᵏ η < B_k(η)` for `η > 0`, `k ≥ 2`. -/
theorem boostChar_gt_pow {η : ℝ} (hη : 0 < η) {k : ℕ} (hk : 2 ≤ k) :
    ((k : ℝ) + 1) * cosh η ^ k < boostChar k η := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  have hst := boostChar_step_lt hη m
  have hge := boostChar_ge_pow hη (m + 1)
  have hc : 0 < cosh η := cosh_pos η
  push_cast at hge ⊢
  have key : ((m : ℝ) + 2) * (((m : ℝ) + 2 + 1) * cosh η ^ (m + 2)) <
      ((m : ℝ) + 2) * boostChar (m + 2) η := by
    calc ((m : ℝ) + 2) * (((m : ℝ) + 2 + 1) * cosh η ^ (m + 2))
        = ((m : ℝ) + 3) * cosh η * (((m : ℝ) + 1 + 1) * cosh η ^ (m + 1)) := by ring
      _ ≤ ((m : ℝ) + 3) * cosh η * boostChar (m + 1) η := by gcongr
      _ < ((m : ℝ) + 2) * boostChar (m + 2) η := hst
  exact lt_of_mul_lt_mul_left key (by positivity)

/-- **One step of the edge is at most one Wilson factor**: `H_{n+1} ≤ H_n · sech η`. -/
theorem heckeEdge_succ_le {η : ℝ} (hη : 0 < η) (n : ℕ) :
    heckeEdge (n + 1) η ≤ heckeEdge n η / cosh η := by
  have hB0 := boostChar_pos n η
  have hB1 := boostChar_pos (n + 1) η
  have hc : 0 < cosh η := cosh_pos η
  have hst := boostChar_step hη n
  unfold heckeEdge
  push_cast
  rw [div_div, div_le_div_iff₀ hB1 (mul_pos hB0 hc)]
  nlinarith [hst]

/-- **Strictly from spin 1 on**: `H_{m+2} < H_{m+1} · sech η`. -/
theorem heckeEdge_succ_lt {η : ℝ} (hη : 0 < η) (m : ℕ) :
    heckeEdge (m + 2) η < heckeEdge (m + 1) η / cosh η := by
  have hB0 := boostChar_pos (m + 1) η
  have hB1 := boostChar_pos (m + 2) η
  have hc : 0 < cosh η := cosh_pos η
  have hst := boostChar_step_lt hη m
  unfold heckeEdge
  push_cast
  rw [div_div, div_lt_div_iff₀ hB1 (mul_pos hB0 hc)]
  nlinarith [hst]

/-- **The edge is below the Wilson powers**: `H_k(η) ≤ sechᵏ η` for `η > 0`. -/
theorem heckeEdge_le_sech_pow {η : ℝ} (hη : 0 < η) (k : ℕ) : heckeEdge k η ≤ (1 / cosh η) ^ k := by
  have hB := boostChar_pos k η
  have hck : 0 < cosh η ^ k := pow_pos (cosh_pos η) k
  unfold heckeEdge
  rw [div_le_iff₀ hB, one_div, inv_pow, ← div_eq_inv_mul, le_div_iff₀ hck]
  exact boostChar_ge_pow hη k

/-- **Strictly, from spin 1 on**: `H_k(η) < sechᵏ η` for `η > 0`, `k ≥ 2`. -/
theorem heckeEdge_lt_sech_pow {η : ℝ} (hη : 0 < η) {k : ℕ} (hk : 2 ≤ k) : heckeEdge k η < (1 / cosh η) ^ k := by
  have hB := boostChar_pos k η
  have hck : 0 < cosh η ^ k := pow_pos (cosh_pos η) k
  unfold heckeEdge
  rw [div_lt_iff₀ hB, one_div, inv_pow, ← div_eq_inv_mul, lt_div_iff₀ hck]
  exact boostChar_gt_pow hη hk

/-- **At every coupling matched at spin ½**: if `r1 β = sech η`, `η > 0`, then `H_k(η) < (decayRatio 1 β)ᵏ` for
every `k ≥ 2`. -/
theorem edge_lt_decayRatio_one_pow {β η : ℝ} (hη : 0 < η) (hβ : r1 β = 1 / cosh η) {k : ℕ} (hk : 2 ≤ k) :
    heckeEdge k η < decayRatio 1 β ^ k := by
  rw [show decayRatio 1 β = 1 / cosh η from hβ]
  exact heckeEdge_lt_sech_pow hη hk

theorem rapidity_pos {q : ℝ} (hq : 1 < q) : 0 < rapidity q := by
  unfold rapidity
  exact div_pos (Real.log_pos hq) two_pos

/-- **At the bridge coupling `β*(q)`**, for every `q > 1` and `k ≥ 2`: the Hecke edge ratio
`a_k(2√q)/a_k(q + 1)` is below `(decayRatio 1 β*(q))ᵏ`. -/
theorem edge_lt_wilson_one_pow {q : ℝ} (hq : 1 < q) {k : ℕ} (hk : 2 ≤ k) :
    heckePow q (2 * √q) k / heckePow q (q + 1) k < decayRatio 1 (couplingStar q) ^ k := by
  rw [edge_ratio (by linarith) k]
  exact edge_lt_decayRatio_one_pow (rapidity_pos hq) (couplingStar_spec hq).2 hk

/-- **The Wilson ratio below the edge**: the Wilson ratio is positive and below the Hecke edge at every spin past ½, at
every coupling matched at spin ½ (Seth Schultz's other half; classically on `I_{k+1}(2β)/I₁(2β)`). -/
def WilsonBelowEdge : Prop :=
  ∀ β η : ℝ, 0 < β → 0 < η → r1 β = 1 / cosh η → ∀ k : ℕ, 2 ≤ k →
    0 < decayRatio k β ∧ decayRatio k β < heckeEdge k η

/-- **The full chain from the open half**: `0 < W_k < H_k < W₁ᵏ`. -/
theorem sandwich_of_wilsonBelowEdge (h : WilsonBelowEdge) {β η : ℝ} (hβ0 : 0 < β) (hη : 0 < η)
    (hβ : r1 β = 1 / cosh η) {k : ℕ} (hk : 2 ≤ k) :
    0 < decayRatio k β ∧ decayRatio k β < heckeEdge k η ∧ heckeEdge k η < decayRatio 1 β ^ k :=
  ⟨(h β η hβ0 hη hβ k hk).1, (h β η hβ0 hη hβ k hk).2, edge_lt_decayRatio_one_pow hη hβ hk⟩

end RH.WilsonHecke
