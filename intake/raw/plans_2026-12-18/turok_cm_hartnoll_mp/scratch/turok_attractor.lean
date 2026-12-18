import Vendor.Whole.Dec14.CMCorners.CMCorners

/-! Quick test (not filed): Turok's modulus `turokX m = (1 + m)²/m` evaluated at the CM attractor
`RH.FabricEntropy.attractor A 1` (a point `τ ∈ ℍ`), at both corners and for every `A` with `A² ≤ 4`. -/

open RH.CMCorners

/-- The `j = 0` corner: the attractor of `(1, 1)`, read as Turok's `m`, gives `x = 3`. -/
example : turokX (RH.FabricEntropy.attractor 1 1) = 3 := by
  rw [attractor_one_add_ρ]
  simpa using turokX_one_add_ρ

/-- The `j = 1728` corner: the attractor of `(0, 1)` is `i`, and Turok's `x` there is `2`, not `0`. -/
example : turokX (RH.FabricEntropy.attractor 0 1) = 2 := by
  have h : RH.FabricEntropy.attractor 0 1 = Complex.I := by
    apply Complex.ext <;> norm_num [RH.FabricEntropy.attractor]
  rw [h]
  unfold turokX
  rw [div_eq_iff Complex.I_ne_zero]
  ring_nf
  simp [Complex.I_sq]

example : jTurok (2 : ℂ) = 128 := by
  unfold jTurok
  norm_num

/-- At `q = 1` the attractor is on the unit circle, so `m + 1/m = A` and Turok's `x` is `A + 2`. -/
example {A : ℝ} (hA : A ^ 2 ≤ 4) : turokX (RH.FabricEntropy.attractor A 1) = (A : ℂ) + 2 := by
  have hr := RH.FabricEntropy.attractor_root (A := A) (q := 1) (by linarith)
  have h0 : RH.FabricEntropy.attractor A 1 ≠ 0 := by
    intro h
    rw [h] at hr
    simp at hr
  unfold turokX
  rw [div_eq_iff h0]
  push_cast at hr
  linear_combination hr
