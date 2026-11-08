
/-! # Part 3. The rescaled photon (2026-11-06)

Tom: "Yes, build it" (`NOTES_M8.md` §4 item 1). `toCascadeLevel` takes the photon `H = m` with `Σ m = (q − 1)/2`, so
`B(H, H) = ((q − 1)/2)²` differs between levels and no `CascadeBridge` transition map can satisfy `e_B` and `e_H`. Every
field of a `CascadeLevel` (and `HodgeHyp`) is invariant under a positive rescaling of `H` (`CascadeLevel.rescale`).
`BrandtCert.normLevel` rescales by `166/(q − 1)`, so `B(H, H) = 83²` at every level, the value of the sealed `level167`
(`Σ mass167 = 83`). `chain_photon_sq`: the chain `23 → 67 → 107 → 167` has one photon norm. What remains for the tower
maps (`NOTES_M8.md` §4 items 3–5) is untouched. -/

namespace RH.Plans.FillM8

open RH.WeilCS RH.CascadeBridge RH.EsTower

/-- **Rescale the photon of a cascade level** by `c > 0`: same space, form, Fricke and Hecke; `H := c • H`. -/
noncomputable def _root_.RH.CascadeBridge.CascadeLevel.rescale (L : CascadeLevel) (c : ℝ) (hc : 0 < c) :
    CascadeLevel where
  V := L.V
  B := L.B
  H := c • L.H
  F := L.F
  T := L.T
  level := L.level
  level_prime := L.level_prime
  primes := L.primes
  primes_prime := L.primes_prime
  symm := L.symm
  pos := by
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
    exact mul_pos hc (mul_pos hc L.pos)
  hodge := fun D hD => by
    simp only [map_smul, smul_eq_mul] at hD
    exact L.hodge D ((mul_eq_zero.mp hD).resolve_left hc.ne')
  F_invol := L.F_invol
  F_isom := L.F_isom
  F_H := by rw [map_smul, L.F_H]
  T_selfAdj := L.T_selfAdj
  T_F := L.T_F
  T_H := fun p hp => by rw [map_smul, L.T_H p hp, smul_comm]

theorem rescale_photon_sq (L : CascadeLevel) (c : ℝ) (hc : 0 < c) :
    (L.rescale c hc).B (L.rescale c hc).H (L.rescale c hc).H = c ^ 2 * L.B L.H L.H := by
  show L.B (c • L.H) (c • L.H) = _
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]; ring

namespace BrandtCert

variable {n : ℕ} (c : BrandtCert n) {q : ℕ}

/-- The level-`q` photon square before rescaling: `B(m, m) = (Σ m)² = ((q − 1)/2)²`. -/
theorem cascadeLevel_photon_sq (hq : q.Prime) (hq2 : q ≠ 2) (hg : c.Good q) :
    (c.cascadeLevel hq hq2 hg).B (c.cascadeLevel hq hq2 hg).H (c.cascadeLevel hq hq2 hg).H
      = ((q : ℝ) - 1) ^ 2 / 4 := by
  have := c.nonempty hq hg
  let L := c.toLevelData hq hq2 hg
  change hodgeLap L.m L.μ (L.B L.ℓ₀) L.m L.m = _
  rw [hodgeLap_photon_right L.m L.facts.m_pos L.μ (L.B L.ℓ₀) L.rowSum0]
  have hs : ∑ j, L.m j = ((q : ℝ) - 1) / 2 := by
    have h := congrArg (Int.cast : ℤ → ℝ) (c.good_mass_sum hg)
    push_cast at h
    show ∑ j, ((c.mass j : ℤ) : ℝ) = _
    linarith
  rw [hs]; ring

theorem rescale_pos (hq : q.Prime) : 0 < (166 : ℝ) / ((q : ℝ) - 1) := by
  have : (1 : ℝ) < q := by exact_mod_cast hq.one_lt
  exact div_pos (by norm_num) (by linarith)

/-- **The normalised level at `q`**: the photon rescaled by `166/(q − 1)`. -/
noncomputable def normLevel (hq : q.Prime) (hq2 : q ≠ 2) (hg : c.Good q) : CascadeLevel :=
  (c.cascadeLevel hq hq2 hg).rescale (166 / ((q : ℝ) - 1)) (rescale_pos hq)

/-- **One photon norm at every level**: `B(H, H) = 83²`, the value at the sealed level 167. -/
theorem normLevel_photon_sq (hq : q.Prime) (hq2 : q ≠ 2) (hg : c.Good q) :
    (c.normLevel hq hq2 hg).B (c.normLevel hq hq2 hg).H (c.normLevel hq hq2 hg).H = 83 ^ 2 := by
  have h1 : (1 : ℝ) < q := by exact_mod_cast hq.one_lt
  have hne : (q : ℝ) - 1 ≠ 0 := by linarith
  rw [normLevel, rescale_photon_sq, cascadeLevel_photon_sq]
  field_simp
  ring

/-- The normalised level keeps the level, the dimension `ssCount q`, `HodgeHyp` and `pos`. -/
theorem normLevel_spec (hq : q.Prime) (hq2 : q ≠ 2) (hg : c.Good q) :
    (c.normLevel hq hq2 hg).level = q ∧ (c.normLevel hq hq2 hg).primes = {2} ∧
    Module.finrank ℝ (c.normLevel hq hq2 hg).V = ssCount q ∧
    HodgeHyp (c.normLevel hq hq2 hg).B (c.normLevel hq hq2 hg).H :=
  ⟨(c.cascadeLevel_spec hq hq2 hg).1, rfl, (c.cascadeLevel_spec hq hq2 hg).2.1, (c.normLevel hq hq2 hg).hodge⟩

end BrandtCert

noncomputable def N23 : CascadeLevel := c23.normLevel (by norm_num) (by norm_num) good23
noncomputable def N67 : CascadeLevel := c67.normLevel (by norm_num) (by norm_num) good67
noncomputable def N107 : CascadeLevel := c107.normLevel (by norm_num) (by norm_num) good107
noncomputable def N167 : CascadeLevel := c167.normLevel (by norm_num) (by norm_num) good167

/-- **The chain `23 → 67 → 107 → 167` has one photon norm**, `83²` (equal to the sealed `level167`'s): the photon
obstruction to `e_B` + `e_H` (`NOTES_M8.md` §4 item 1) is gone. -/
theorem chain_photon_sq :
    N23.B N23.H N23.H = 83 ^ 2 ∧ N67.B N67.H N67.H = 83 ^ 2 ∧
    N107.B N107.H N107.H = 83 ^ 2 ∧ N167.B N167.H N167.H = 83 ^ 2 :=
  ⟨c23.normLevel_photon_sq _ _ _, c67.normLevel_photon_sq _ _ _, c107.normLevel_photon_sq _ _ _,
    c167.normLevel_photon_sq _ _ _⟩

end RH.Plans.FillM8
