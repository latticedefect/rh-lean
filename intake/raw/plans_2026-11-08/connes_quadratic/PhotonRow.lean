import Mathlib
import Definitions.Def_RH_Triangle_FoldOrbits

/-!
# PhotonRow: no zero of ζ takes the photon's Hecke value `p + 1`

Tom: "so rule it out", "no rule out the photon can't be l+1", "and taht isn't filed".

On windows the prime Hecke operator acts by `p^s + p^{1−s}` (the Eisenstein `T_p`-eigenvalue at `s`), and on the pole
moment, the photon, by `p + 1`, the value at `s = 1`. In the Toeplitz picture of `Toeplitz.lean` (normalised symbol
`cos kθ`, `p^s + p^{1−s} = 2√p cos θ`) there are three bands: `|a| ≤ 2√p` (positive semidefinite, roots on the circle),
`2√p < |a| < p + 1`, and `a = p + 1` (the photon). This file empties the last band for the zeros of ζ:

* `heckeEig_eq_photon_iff`: `p^ρ + p^{1−ρ} = p + 1 ↔ p^ρ = p ∨ p^ρ = 1` (the two terms multiply to `p`, so they are the
  roots of `(X − p)(X − 1)`);
* `re_of_heckeEig_eq_photon`: for `p > 1` this forces `Re ρ = 1` or `Re ρ = 0`;
* `stripZero_heckeEig_ne_photon`: no strip zero (`RH.FoldOrbits.StripZero`) takes the value `p + 1`;
* `zetaZero_heckeEig_ne_photon`, `_nat`: no zero of ζ with `Re ρ > 0` takes it, through Mathlib's
  `riemannZeta_ne_zero_of_one_le_re`;
* `four_not_mem_badRungs`: the photon rung `D = 4` is not a bad rung.

The middle band, `1/2 < Re ρ < 1`, is untouched: emptying it is `RH.FoldOrbits.rh_iff_no_badRung`.

Intake (not built). Compile from the repository root: `lake env lean intake/raw/plans_2026-11-08/connes_quadratic/PhotonRow.lean`.
-/

open Complex

namespace RH.PhotonRow

/-- **The photon value is `p^ρ ∈ {p, 1}`.** For `p > 0`, `p^ρ + p^{1−ρ} = p + 1` exactly when `p^ρ = p` or `p^ρ = 1`.
Proof path: the Hecke value of a zero is compared with the photon's `p + 1`, the bottom band of the Toeplitz picture. -/
theorem heckeEig_eq_photon_iff {p : ℝ} (hp : 0 < p) (ρ : ℂ) :
    (p : ℂ) ^ ρ + (p : ℂ) ^ (1 - ρ) = p + 1 ↔ (p : ℂ) ^ ρ = p ∨ (p : ℂ) ^ ρ = 1 := by
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  have hmul : (p : ℂ) ^ ρ * (p : ℂ) ^ (1 - ρ) = p := by
    rw [← cpow_add _ _ hp0]; simp
  constructor
  · intro h
    have h2 : ((p : ℂ) ^ ρ - p) * ((p : ℂ) ^ ρ - 1) = 0 := by
      linear_combination (p : ℂ) ^ ρ * h - hmul
    rcases mul_eq_zero.1 h2 with h3 | h3
    · exact Or.inl (sub_eq_zero.1 h3)
    · exact Or.inr (sub_eq_zero.1 h3)
  · rintro (hu | hu)
    · have hv : (p : ℂ) ^ (1 - ρ) = 1 := by
        rw [hu] at hmul
        exact mul_left_cancel₀ hp0 (by rw [hmul, mul_one])
      rw [hu, hv]
    · have hv : (p : ℂ) ^ (1 - ρ) = p := by
        rw [hu, one_mul] at hmul; exact hmul
      rw [hu, hv]; ring

/-- **Only the edges of the strip take the photon value.** For `p > 1`, `p^ρ + p^{1−ρ} = p + 1` forces `Re ρ = 1` or
`Re ρ = 0`.
Proof path: places the photon band of the Toeplitz picture on the lines `Re s = 0, 1`. -/
theorem re_of_heckeEig_eq_photon {p : ℝ} (hp : 1 < p) {ρ : ℂ}
    (h : (p : ℂ) ^ ρ + (p : ℂ) ^ (1 - ρ) = p + 1) : ρ.re = 1 ∨ ρ.re = 0 := by
  have hp0 : 0 < p := by linarith
  have hlog : Real.log p ≠ 0 := (Real.log_pos hp).ne'
  have hn := Complex.norm_cpow_eq_rpow_re_of_pos hp0 ρ
  rcases (heckeEig_eq_photon_iff hp0 ρ).1 h with hu | hu
  · left
    rw [hu, Complex.norm_real, Real.norm_of_nonneg hp0.le] at hn
    have := congrArg Real.log hn
    rw [Real.log_rpow hp0] at this
    field_simp at this
    linarith [this]
  · right
    rw [hu, norm_one] at hn
    have := congrArg Real.log hn
    rw [Real.log_rpow hp0, Real.log_one] at this
    rcases mul_eq_zero.1 this.symm with h' | h'
    · exact h'
    · exact absurd h' hlog

/-- **No strip zero takes the photon value.** For `p > 1` and `ρ` a zero of ζ with `0 < Re ρ < 1`,
`p^ρ + p^{1−ρ} ≠ p + 1`.
Proof path: empties the photon band of the Toeplitz picture for the strip zeros that `badRungs` counts. -/
theorem stripZero_heckeEig_ne_photon {p : ℝ} (hp : 1 < p) {ρ : ℂ} (hρ : RH.FoldOrbits.StripZero ρ) :
    (p : ℂ) ^ ρ + (p : ℂ) ^ (1 - ρ) ≠ p + 1 := by
  intro h
  rcases re_of_heckeEig_eq_photon hp h with h1 | h0
  · linarith [hρ.2.2]
  · linarith [hρ.2.1]

/-- **No zero of ζ in the right half-plane takes the photon value.** For `p > 1` and `ρ` a zero of ζ with `Re ρ > 0`,
`p^ρ + p^{1−ρ} ≠ p + 1`.
Proof path: the photon band is empty for ζ by the nonvanishing of ζ on `Re s = 1`; the middle band is what RH needs. -/
theorem zetaZero_heckeEig_ne_photon {p : ℝ} (hp : 1 < p) {ρ : ℂ} (hz : riemannZeta ρ = 0)
    (hre : 0 < ρ.re) : (p : ℂ) ^ ρ + (p : ℂ) ^ (1 - ρ) ≠ p + 1 := by
  intro h
  rcases re_of_heckeEig_eq_photon hp h with h1 | h0
  · exact riemannZeta_ne_zero_of_one_le_re h1.ge hz
  · linarith

/-- **The same at an integer `p ≥ 2`**, with `p` cast from `ℕ` as in the window Hecke operator `heckeW p`.
Proof path: the photon band at every prime, in the form the window Hecke symbol uses. -/
theorem zetaZero_heckeEig_ne_photon_nat {p : ℕ} (hp : 2 ≤ p) {ρ : ℂ} (hz : riemannZeta ρ = 0)
    (hre : 0 < ρ.re) : (p : ℂ) ^ ρ + (p : ℂ) ^ (1 - ρ) ≠ (p : ℂ) + 1 := by
  have hp' : (1 : ℝ) < p := by exact_mod_cast hp
  have := zetaZero_heckeEig_ne_photon hp' hz hre
  simpa [Complex.ofReal_natCast] using this

/-- **The photon rung is not a bad rung:** `4 ∉ badRungs`.
Proof path: the rung `D = 4` (the photon, `s = 1`) is excluded; `rh_iff_no_badRung` needs every `D ∈ (2, 4)`. -/
theorem four_not_mem_badRungs : (4 : ℝ) ∉ RH.FoldOrbits.badRungs := by
  rintro ⟨ρ, ⟨_, h0, h1⟩, h | h⟩ <;> linarith

end RH.PhotonRow

#print axioms RH.PhotonRow.heckeEig_eq_photon_iff
#print axioms RH.PhotonRow.re_of_heckeEig_eq_photon
#print axioms RH.PhotonRow.stripZero_heckeEig_ne_photon
#print axioms RH.PhotonRow.zetaZero_heckeEig_ne_photon
#print axioms RH.PhotonRow.zetaZero_heckeEig_ne_photon_nat
#print axioms RH.PhotonRow.four_not_mem_badRungs
