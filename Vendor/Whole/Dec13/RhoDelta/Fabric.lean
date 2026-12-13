import Vendor.Whole.Dec13.RhoDelta.AdmissibleFields
import Vendor.Whole.Nov07.KerrComplexTime
import Vendor.Whole.Nov16.Bootstrap
import Vendor.Whole.Nov16.TouchStep
import Vendor.Whole.Nov20.KerrOfRH.KerrOfRH
import Vendor.Nov22.HeckeTouch
import Vendor.Nov22.ErgoTemp
import Definitions.Def_U64_GenusHalfStep
import Theorems.Thm_RH_ErgoTemp_ergo_outside_iff_ramanujan
import Theorems.Thm_RH_HeckeTouch_photon_eigen
import Theorems.Thm_RH_HeckeTouch_cusp_sq_le
import Theorems.Thm_RH_GluedGenus_globalHolonomy_rank8
import Theorems.Thm_RH_GluedGenus_globalHolonomy_rank16_of_count
import Theorems.Thm_RH_Rank16Holonomy_hasGaloisRep_N16
import Theorems.Thm_RH_Rank16Holonomy_cyclotomicAt
import Theorems.Thm_RH_Rank16Holonomy_tau_two
import Theorems.Thm_RH_Rank16Holonomy_tau_three

/-!
# The fabric: a black hole at every prime, woven by the Galois representation

At a prime `p` the gluing of a genus has a ward number `q` (every class has `q + 1` neighbours) and eigenvalues `λ`. The
eigenvalue `λ` is the record's Kerr hole of mass `λ/4` and spin `√q/2` (`RH.KerrComplexTime.rp`, `rm`):
* `horizons_sum`, `hole_frobenius`: its doubled horizons sum to `λ`, and when they are real they are the two roots of
  `X² − λX + q`, the Frobenius pair;
* `horizons_meet_iff`: its horizons meet exactly when `λ² ≤ 4q`, the Ramanujan bound; there the Frobenius pair is the
  conjugate pair of modulus twice the spin (`hole_frobenius_meet`), the hole is cold (`hole_cold_of_meet`), and the
  eigenvalue sits in the ergoregion of the prime's hole (`horizons_meet_iff_ergo`);
* `photon_hole`, `genus_hole`: the photon `λ = q + 1` is the record's prime hole, horizons `½` and `q/2`, sitting at the
  ergosurfaces' touch; under the genus's Ramanujan bound every photon-free eigenvalue's horizons meet;
* `rank16_holes`: at 2 the rank-16 genus's eigenvalue 1800 has horizons apart (`q = 32894`), while `τ(2)` and `τ(3)` on
  `q = p¹¹` have horizons met;
* `zero_holes_met`, `photon_lam`: the record's Kerr picture (`RH.KerrOfRH.kerrPicture`, from the root) read on these holes:
  at every base `p > 1` every nontrivial zero `s` of `ζ` gives the real value `λ = p^s + p^{1−s}`, whose hole has its
  horizons met, with Frobenius pair `(p^s, p^{1−s})` on the circle of twice the spin; the photon is `s = 0`, `λ = p + 1`.

The Galois representation weaves the holes: `WovenAt ρ a p` (every Frobenius element at `p` has trace `a p`), `Fabric G`
(every eigen-system woven by a continuous `ℓ`-adic representation at every prime outside a finite set). `Fabric G` is
`GlobalHolonomy G` unfolded (`fabric_iff_globalHolonomy`, by `Iff.rfl`). Rank 8 is woven (`fabric_rank8`); the rank-16
photon is woven with no hypothesis (`photon16_woven`). For `ρ_Δ`: `WovenAt5040` (woven to `τ` at the primes
`p ≡ 1 (mod 5040)`) is the same as being woven at the Frobenius elements of `Gal(ℚ̄/ℚ(ζ₅₀₄₀))` (`wovenAt5040_iff`); the twist
by the sign of `ℚ(√-3)` is woven there too and has the opposite traces at `p ≡ 2 (mod 3)` (`tear`); the one node left is
`Mend`, `τ(p)` as the trace at the primes `p ≢ 1 (mod 5040)`, and `WovenAt5040` with `Mend` is `DeligneDelta`
(`deligneDelta_iff_mend`); the whole rank-16 fabric follows (`fabric_rank16`).
-/

set_option autoImplicit false

namespace RH.RhoDelta

open RH.KerrComplexTime RH.GluedGenus RH.Rank16Holonomy

/-! ## The black hole at `p` -/

/-- The doubled horizons of the Kerr hole of mass `λ/4` and spin `√q/2` sum to `λ`. On the fabric it reads a gluing
eigenvalue as the hole whose doubled horizons are its Frobenius pair. -/
theorem horizons_sum (q lam : ℝ) :
    2 * rp (lam / 4) (Real.sqrt q / 2) + 2 * rm (lam / 4) (Real.sqrt q / 2) = lam := by
  unfold rp rm; ring

/-- For `q ≥ 0` and `λ² ≥ 4q`, `√(M² − a²)² = (λ² − 4q)/16` for the hole of mass `λ/4` and spin `√q/2`. -/
theorem hole_disc_sq {q lam : ℝ} (hq : 0 ≤ q) (h : 4 * q ≤ lam ^ 2) :
    D (lam / 4) (Real.sqrt q / 2) ^ 2 = (lam ^ 2 - 4 * q) / 16 := by
  have hs : Real.sqrt q ^ 2 = q := Real.sq_sqrt hq
  unfold D
  rw [Real.sq_sqrt (by rw [div_pow, div_pow, hs]; nlinarith)]
  rw [div_pow, div_pow, hs]; ring

/-- **The horizons are the Frobenius pair.** For `q ≥ 0` and `λ² ≥ 4q`, `X² − λX + q = (X − 2r₊)(X − 2r₋)` for the hole of
mass `λ/4` and spin `√q/2`. On the fabric: the hole at `p` built from a gluing eigenvalue has the eigenvalue's Frobenius
roots as its doubled horizons. -/
theorem hole_frobenius {q lam : ℝ} (hq : 0 ≤ q) (h : 4 * q ≤ lam ^ 2) (x : ℝ) :
    x ^ 2 - lam * x + q =
      (x - 2 * rp (lam / 4) (Real.sqrt q / 2)) * (x - 2 * rm (lam / 4) (Real.sqrt q / 2)) := by
  have hD := hole_disc_sq hq h
  unfold rp rm
  linear_combination 4 * hD

/-- **The horizons meet exactly under Ramanujan.** For `q ≥ 0`, the hole of mass `λ/4` and spin `√q/2` has `r₊ = r₋`
exactly when `λ² ≤ 4q`. On the fabric it is the touch of the hole at `p`: the Ramanujan bound at `p`. -/
theorem horizons_meet_iff {q lam : ℝ} (hq : 0 ≤ q) :
    rp (lam / 4) (Real.sqrt q / 2) = rm (lam / 4) (Real.sqrt q / 2) ↔ lam ^ 2 ≤ 4 * q := by
  have hs : Real.sqrt q ^ 2 = q := Real.sq_sqrt hq
  unfold rp rm D
  rw [show ∀ M d : ℝ, M + d = M - d ↔ d = 0 from fun M d => by constructor <;> intro h <;> linarith,
    Real.sqrt_eq_zero', div_pow, div_pow, hs]
  constructor <;> intro h <;> linarith

/-- **At the touch the Frobenius pair is on the spin circle.** For `q ≥ 0` and `λ² ≤ 4q`, `X² − λX + q = (X − α)(X − ᾱ)`
with `Re α = 2r₊ = 2r₋` and `|α|` twice the spin `√q/2`. On the fabric: where the horizons meet, the Frobenius roots are the
conjugate pair of the met horizon. -/
theorem hole_frobenius_meet {q lam : ℝ} (hq : 0 ≤ q) (h : lam ^ 2 ≤ 4 * q) :
    ∃ α : ℂ, (∀ x : ℂ, x ^ 2 - (lam : ℂ) * x + (q : ℂ) = (x - α) * (x - (starRingEnd ℂ) α)) ∧
      α.re = 2 * rp (lam / 4) (Real.sqrt q / 2) ∧ ‖α‖ = 2 * (Real.sqrt q / 2) := by
  set w := Real.sqrt (q - lam ^ 2 / 4) with hw
  have hw2 : w ^ 2 = q - lam ^ 2 / 4 := Real.sq_sqrt (by linarith)
  have hsum := horizons_sum q lam
  have hmeet := (horizons_meet_iff hq).2 h
  refine ⟨⟨lam / 2, w⟩, fun x => ?_, ?_, ?_⟩
  · have e1 : (⟨lam / 2, w⟩ : ℂ) + (starRingEnd ℂ) ⟨lam / 2, w⟩ = (lam : ℂ) := by
      apply Complex.ext <;> simp
    have e2 : (⟨lam / 2, w⟩ : ℂ) * (starRingEnd ℂ) ⟨lam / 2, w⟩ = (q : ℂ) := by
      apply Complex.ext <;> simp
      · nlinarith
      · ring
    linear_combination e1 * x - e2
  · show lam / 2 = _
    linarith
  · rw [Complex.norm_def, Complex.normSq_mk]
    have : lam / 2 * (lam / 2) + w * w = (Real.sqrt q) ^ 2 := by rw [Real.sq_sqrt hq]; nlinarith
    rw [this, Real.sqrt_sq (Real.sqrt_nonneg _)]; ring

/-- **The touch is cold.** For `q ≥ 0` and `λ² ≤ 4q`, the outer surface gravity of the hole of mass `λ/4` and spin `√q/2`
is `0` (`RH.ErgoTemp.surface_gravity_extremal`). On the fabric: a Ramanujan eigenvalue's hole is extremal. -/
theorem hole_cold_of_meet {q lam : ℝ} (hq : 0 ≤ q) (h : lam ^ 2 ≤ 4 * q) :
    kp (lam / 4) (Real.sqrt q / 2) = 0 :=
  RH.ErgoTemp.surface_gravity_extremal ((horizons_meet_iff hq).2 h)

/-- **The two readings of the touch agree.** For `q > 0`, the hole of `λ` has its horizons met exactly when `λ`, read at
polar cosine `λ/(2√q)` on the prime's hole (mass `(q + 1)/4`, spin `√q/2`), has its ergosurface at or outside the outer
horizon (`RH.ErgoTemp.ergo_outside_iff_ramanujan`). On the fabric: the hole built from the eigenvalue and the record's
prime hole give the same Ramanujan condition. -/
theorem horizons_meet_iff_ergo {q lam : ℝ} (hq : 0 < q) :
    rp (lam / 4) (Real.sqrt q / 2) = rm (lam / 4) (Real.sqrt q / 2) ↔
      ((q + 1) / 4) ^ 2 - (Real.sqrt q / 2) ^ 2 * (lam / (2 * Real.sqrt q)) ^ 2 ≥
        ((q + 1) / 4) ^ 2 - (Real.sqrt q / 2) ^ 2 := by
  rw [horizons_meet_iff hq.le, RH.ErgoTemp.ergo_outside_iff_ramanujan hq]

/-- **The photon's hole is the prime's hole.** For `q > 1`, the hole of `λ = q + 1` (mass `(q + 1)/4`, spin `√q/2`) has
horizons `q/2` and `½`, their doubles are the roots `q, 1` of `X² − (q + 1)X + q`, and they do not meet. On the fabric:
the photon's Frobenius pair is the horizons of the record's hole of rung `q + 1`. -/
theorem photon_hole {q : ℝ} (hq : 1 < q) :
    rp ((q + 1) / 4) (Real.sqrt q / 2) = q / 2 ∧ rm ((q + 1) / 4) (Real.sqrt q / 2) = 1 / 2 ∧
      (∀ x : ℝ, x ^ 2 - (q + 1) * x + q =
        (x - 2 * rp ((q + 1) / 4) (Real.sqrt q / 2)) * (x - 2 * rm ((q + 1) / 4) (Real.sqrt q / 2))) ∧
      rp ((q + 1) / 4) (Real.sqrt q / 2) ≠ rm ((q + 1) / 4) (Real.sqrt q / 2) := by
  obtain ⟨h1, h2⟩ := RH.Bootstrap.Kerr.rung_horizons hq
  exact ⟨h1, h2, fun x => by rw [h1, h2]; ring, by rw [h1, h2]; intro h; linarith⟩

/-- **The black hole at `p` of a glued genus.** Let every class of `G` have `q + 1` neighbours at `p`, `q > 1`, with
reciprocal gluing. Then the constant vector has eigenvalue `4M` with `M = (q + 1)/4`, the doubled horizons of its hole are
`1` and `q`, and `q + 1 = 2√q cosh(touch (q + 1))`; and if the genus at `p` satisfies the half-step family's Ramanujan bound,
every gluing eigenvector `v ≠ 0` with `∑ᵢ vᵢ/|Aut i| = 0` has its eigenvalue's horizons met. On the fabric it is the hole at
`p` built from the genus's gluing: the photon's horizons are its Frobenius roots, and Ramanujan is the touch. -/
theorem genus_hole (G : GluedGenus) (p q : ℕ) (hward : ∀ i, ∑ j, G.nbr p i j = q + 1) (hbal : BalancedAt G p)
    (hq : 1 < q) :
    (∀ i, ∑ j, (G.nbr p i j : ℝ) * 1 = 4 * (((q : ℝ) + 1) / 4)) ∧
    2 * rm (((q : ℝ) + 1) / 4) (Real.sqrt q / 2) = 1 ∧ 2 * rp (((q : ℝ) + 1) / 4) (Real.sqrt q / 2) = q ∧
    ((q : ℝ) + 1 = 2 * Real.sqrt q * Real.cosh (RH.TouchStep.touch ((q : ℝ) + 1))) ∧
    ((toHalfStepFamily G p q hward hbal).Ramanujan →
      ∀ (v : G.ι → ℝ) (lam : ℝ), (∀ i, ∑ j, (G.nbr p i j : ℝ) * v j = lam * v i) →
        ∑ i, 1 / (G.aut i : ℝ) * v i = 0 → v ≠ 0 →
        rp (lam / 4) (Real.sqrt q / 2) = rm (lam / 4) (Real.sqrt q / 2)) := by
  have hq' : (1 : ℝ) < q := by exact_mod_cast hq
  obtain ⟨h1, h2, -, -⟩ := photon_hole hq'
  refine ⟨fun i => ?_, by rw [h2]; ring, by rw [h1]; ring,
    RH.HeckeTouch.photon_at_touch (toHalfStepFamily G p q hward hbal) hq, fun hram v lam hv hperp hne => ?_⟩
  · rw [show 4 * (((q : ℝ) + 1) / 4) = (q : ℝ) + 1 by ring]
    exact RH.HeckeTouch.photon_eigen (toHalfStepFamily G p q hward hbal) i
  · exact (horizons_meet_iff (by positivity)).2
      (RH.HeckeTouch.cusp_sq_le (toHalfStepFamily G p q hward hbal) hram v lam hv hperp hne)

/-- **The rank-16 holes at 2 and 3.** The rank-16 genus's eigenvalue `1800` at 2, on its ward number `32894`, has horizons
apart; Ramanujan's `τ(2)` and `τ(3)`, on `q = p¹¹`, have horizons met. On the fabric: the genus's own yardstick at 2 tears
the matter hole, and the cusp part `τ(p)` of that eigenvalue is a met hole. -/
theorem rank16_holes :
    rp (1800 / 4) (Real.sqrt 32894 / 2) ≠ rm (1800 / 4) (Real.sqrt 32894 / 2) ∧
    rp ((tau 2 : ℝ) / 4) (Real.sqrt (2 ^ 11) / 2) = rm ((tau 2 : ℝ) / 4) (Real.sqrt (2 ^ 11) / 2) ∧
    rp ((tau 3 : ℝ) / 4) (Real.sqrt (3 ^ 11) / 2) = rm ((tau 3 : ℝ) / 4) (Real.sqrt (3 ^ 11) / 2) := by
  refine ⟨fun h => ?_, (horizons_meet_iff (by norm_num)).2 ?_, (horizons_meet_iff (by norm_num)).2 ?_⟩
  · have := (horizons_meet_iff (by norm_num)).1 h
    norm_num at this
  · rw [tau_two]; norm_num
  · rw [tau_three]; norm_num

/-! ## The Kerr picture on the holes -/

/-- **Every zero of `ζ` is a met hole at every base.** For a nontrivial zero `s` of `riemannZeta` and `p > 1`, with
`λ = p^s + p^{1−s}` (`RH.LightCone.lam`): `λ` is real; the hole of `Re λ` with spin `√p/2` has its horizons met;
`X² − λX + p = (X − p^s)(X − p^{1−s})`; and `‖p^s‖ = ‖p^{1−s}‖` is twice the spin. From the record's Kerr picture
(`RH.KerrOfRH.kerrPicture`, its field `zeros_confined_every_base`). On the fabric it puts the zeros of `ζ` on the same holes
as the gluing eigenvalues: each zero is a hole at the touch, its Frobenius pair on the spin circle. -/
theorem zero_holes_met (s : ℂ) (hs : riemannZeta s = 0) (hn : ¬∃ n : ℕ, s = -2 * (n + 1)) (h1 : s ≠ 1)
    {p : ℝ} (hp : 1 < p) :
    (RH.LightCone.lam p s).im = 0 ∧
    rp ((RH.LightCone.lam p s).re / 4) (Real.sqrt p / 2) = rm ((RH.LightCone.lam p s).re / 4) (Real.sqrt p / 2) ∧
    (∀ x : ℂ, x ^ 2 - RH.LightCone.lam p s * x + (p : ℂ) = (x - (p : ℂ) ^ s) * (x - (p : ℂ) ^ (1 - s))) ∧
    ‖(p : ℂ) ^ s‖ = 2 * (Real.sqrt p / 2) ∧ ‖(p : ℂ) ^ (1 - s)‖ = 2 * (Real.sqrt p / 2) := by
  obtain ⟨him, hsq⟩ := RH.KerrOfRH.kerrPicture.zeros_confined_every_base p hp s hs hn h1
  have hre : s.re = 1 / 2 := (RH.LightCone.re_half_iff_confined hp s).2 ⟨him, hsq⟩
  have hp0 : (0 : ℝ) < p := by linarith
  have hpc : (p : ℂ) ≠ 0 := by exact_mod_cast hp0.ne'
  have hprod : (p : ℂ) ^ s * (p : ℂ) ^ (1 - s) = p := by
    rw [← Complex.cpow_add _ _ hpc, add_sub_cancel, Complex.cpow_one]
  have hnorm : ∀ t : ℂ, t.re = 1 / 2 → ‖(p : ℂ) ^ t‖ = 2 * (Real.sqrt p / 2) := fun t ht => by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hp0, ht, Real.sqrt_eq_rpow]; ring
  refine ⟨him, (horizons_meet_iff hp0.le).2 hsq, fun x => ?_, hnorm s hre, hnorm (1 - s) (by simp [hre]; norm_num)⟩
  unfold RH.LightCone.lam
  linear_combination -hprod

/-- **The photon is `s = 0`.** For `p > 0`, `p⁰ + p¹ = p + 1`. On the fabric: the photon's hole and the zeros' holes are the
one family `p^s + p^{1−s}`, the photon with horizons apart (`photon_hole`), the zeros with horizons met
(`zero_holes_met`). -/
theorem photon_lam (p : ℝ) (hp : 0 < p) : RH.LightCone.lam p 0 = (p : ℂ) + 1 := by
  have hpc : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  simp [RH.LightCone.lam, Complex.cpow_zero]; ring

/-! ## The fabric -/

/-- `ρ` is woven to `a` at `p`: every Frobenius element at `p` has trace `a p`. -/
def WovenAt {n ℓ : ℕ} [Fact ℓ.Prime]
    (ρ : Field.absoluteGaloisGroup ℚ →* Matrix.GeneralLinearGroup (Fin n) (PadicAlgCl ℓ)) (a : ℕ → ℚ) (p : ℕ) : Prop :=
  ∀ σ, IsFrobeniusAt σ p →
    Matrix.trace (ρ σ : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ)) = algebraMap ℚ (PadicAlgCl ℓ) (a p)

/-- **The fabric of a genus**: every gluing eigen-system `a` is woven by one continuous `ℓ`-adic representation of
`Gal(ℚ̄/ℚ)` of dimension the rank, at every prime outside a finite set. -/
def Fabric (G : GluedGenus) : Prop :=
  ∀ f a, IsHeckeEigen G f a → ∃ (ℓ : ℕ) (_ : Fact ℓ.Prime)
    (ρ : Field.absoluteGaloisGroup ℚ →* Matrix.GeneralLinearGroup (Fin G.rank) (PadicAlgCl ℓ)) (S : Finset ℕ),
    Continuous (fun σ => (ρ σ : Matrix (Fin G.rank) (Fin G.rank) (PadicAlgCl ℓ))) ∧
    ∀ p, p.Prime → p ∉ S → WovenAt ρ a p

/-- **The fabric is the global holonomy.** `Fabric G` is `GlobalHolonomy G` with `HasGaloisRep` unfolded, so the two are
equal by definition (`Iff.rfl`). On the fabric it says the weaving of the holes is the genus's one open field. -/
theorem fabric_iff_globalHolonomy (G : GluedGenus) : Fabric G ↔ GlobalHolonomy G := Iff.rfl

/-- **Rank 8 is woven** (`globalHolonomy_rank8`). -/
theorem fabric_rank8 : Fabric rank8 := (fabric_iff_globalHolonomy rank8).2 globalHolonomy_rank8

/-- **The rank-16 photon is woven**, with no hypothesis: `⊕_{j=0}^{14} εʲ ⊕ ε⁷` is continuous with Frobenius trace
`N16 p` (`hasGaloisRep_N16` on `cyclotomicAt`). On the fabric it is the part of rank 16 that needs no node. -/
theorem photon16_woven (ℓ : ℕ) [Fact ℓ.Prime] : HasGaloisRep 16 N16 := by
  obtain ⟨χ, hc, hF⟩ := cyclotomicAt ℓ
  exact hasGaloisRep_N16 ℓ χ hc hF

/-! ## Rank 16: woven over `ℚ(ζ₅₀₄₀)`, the tear, the mend -/

/-- `ρ` is woven to `τ` over `ℚ(ζ₅₀₄₀)`: at every prime `p ≡ 1 (mod 5040)` outside `S`, every Frobenius element at `p` has
trace `τ(p)`. -/
def WovenAt5040 {ℓ : ℕ} [Fact ℓ.Prime]
    (ρ : Field.absoluteGaloisGroup ℚ →* Matrix.GeneralLinearGroup (Fin 2) (PadicAlgCl ℓ)) (S : Finset ℕ) : Prop :=
  ∀ p, p.Prime → p ∉ S → p ≡ 1 [MOD 5040] → WovenAt ρ (fun n => (tau n : ℚ)) p

/-- The mend: at every prime `p ≢ 1 (mod 5040)` outside `S`, every Frobenius element at `p` has trace `τ(p)`. -/
def Mend {ℓ : ℕ} [Fact ℓ.Prime]
    (ρ : Field.absoluteGaloisGroup ℚ →* Matrix.GeneralLinearGroup (Fin 2) (PadicAlgCl ℓ)) (S : Finset ℕ) : Prop :=
  ∀ p, p.Prime → p ∉ S → ¬ p ≡ 1 [MOD 5040] → WovenAt ρ (fun n => (tau n : ℚ)) p

/-- A prime `p ≡ 1 (mod 5040)` does not divide 5040. -/
theorem not_dvd_5040 {p : ℕ} (hp : p.Prime) (h1 : p ≡ 1 [MOD 5040]) : ¬ p ∣ 5040 := by
  intro hd
  have h := (Nat.modEq_iff_dvd' hp.one_le).1 h1.symm
  have hpp : p ∣ p - 1 := dvd_trans hd h
  have hlt : p - 1 < p := Nat.sub_lt hp.pos one_pos
  have hpos : 0 < p - 1 := Nat.sub_pos_of_lt hp.one_lt
  exact absurd (Nat.le_of_dvd hpos hpp) (not_le.2 hlt)

/-- **Woven over `ℚ(ζ₅₀₄₀)` is woven at its Frobenius elements.** For a primitive 5040th root of unity `ζ`, `ρ` is woven to
`τ` at the primes `p ≡ 1 (mod 5040)` outside `S` exactly when every Frobenius element fixing `ζ` over a prime outside
`S ∪ {2, 3, 5, 7}` has trace `τ(p)` (`frob_of_fixes_root5040`, `frob_fixes_primitiveRoot_iff`). On the fabric it is what a
representation attached over a field containing `ζ₅₀₄₀` can weave: 2, 3, 5, 7 enter because they divide 5040. -/
theorem wovenAt5040_iff {ℓ : ℕ} [Fact ℓ.Prime]
    (ρ : Field.absoluteGaloisGroup ℚ →* Matrix.GeneralLinearGroup (Fin 2) (PadicAlgCl ℓ)) (S : Finset ℕ)
    {ζ : AlgebraicClosure ℚ} (hζ : IsPrimitiveRoot ζ 5040) :
    WovenAt5040 ρ S ↔ ∀ p, p.Prime → p ∉ S → p ∉ ({2, 3, 5, 7} : Finset ℕ) → ∀ σ, IsFrobeniusAt σ p →
      (show AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ from σ) ζ = ζ →
      Matrix.trace (ρ σ : Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ)) = algebraMap ℚ (PadicAlgCl ℓ) (tau p) := by
  constructor
  · intro h p hp hS h2357 σ hσ hfix
    rcases frob_of_fixes_root5040 hp hσ hζ hfix with h2 | h3 | h5 | h7 | h1
    · simp [h2] at h2357
    · simp [h3] at h2357
    · simp [h5] at h2357
    · simp [h7] at h2357
    · exact h p hp hS h1 σ hσ
  · intro h p hp hS h1 σ hσ
    have h2357 : p ∉ ({2, 3, 5, 7} : Finset ℕ) := by
      have hm : p % 5040 = 1 := h1
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> rintro rfl <;> norm_num at hm
    exact h p hp hS h2357 σ hσ ((frob_fixes_primitiveRoot_iff hp (not_dvd_5040 hp h1) hσ hζ).2 h1)

/-- **The tear.** If `ρ` is continuous and woven to `τ` over `ℚ(ζ₅₀₄₀)`, so is its twist `ρ ⊗ χ₋₃` by the sign of
`ℚ(√-3)`, and at every Frobenius element over a prime `p ≡ 2 (mod 3)` the twist has the opposite trace. On the fabric: what
the fields containing `ζ₅₀₄₀` weave does not fix the traces at the primes `p ≢ 1 (mod 5040)`. -/
theorem tear {ℓ : ℕ} [Fact ℓ.Prime]
    (ρ : Field.absoluteGaloisGroup ℚ →* Matrix.GeneralLinearGroup (Fin 2) (PadicAlgCl ℓ)) (S : Finset ℕ)
    (hc : Continuous (fun σ => (ρ σ : Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ)))) (h : WovenAt5040 ρ S) :
    Continuous (fun σ => ((twist ρ (signChar ℓ (D := 3) three_pos) σ : Matrix.GeneralLinearGroup (Fin 2) (PadicAlgCl ℓ)) :
      Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ))) ∧
    WovenAt5040 (twist ρ (signChar ℓ (D := 3) three_pos)) S ∧
    ∀ p, p.Prime → p % 3 = 2 → ∀ σ, IsFrobeniusAt σ p →
      Matrix.trace ((twist ρ (signChar ℓ (D := 3) three_pos) σ : Matrix.GeneralLinearGroup (Fin 2) (PadicAlgCl ℓ)) :
        Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ)) = -Matrix.trace (ρ σ : Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ)) := by
  obtain ⟨ζ, hζ⟩ : ∃ ζ : AlgebraicClosure ℚ, IsPrimitiveRoot ζ 5040 := by
    obtain ⟨ζ, hζ⟩ := IsAlgClosed.exists_root (Polynomial.cyclotomic 5040 (AlgebraicClosure ℚ))
      (Polynomial.degree_cyclotomic_pos 5040 _ (by norm_num)).ne'
    exact ⟨ζ, (Polynomial.isRoot_cyclotomic_iff_charZero (by norm_num)).1 hζ⟩
  refine ⟨?_, fun p hp hS h1 σ hσ => ?_, fun p hp hp3 σ hσ => trace_twist_frob ρ hp hp3 hσ⟩
  · have e : (fun σ => ((twist ρ (signChar ℓ (D := 3) three_pos) σ : Matrix.GeneralLinearGroup (Fin 2) (PadicAlgCl ℓ)) :
        Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ))) = fun σ =>
        ((signChar ℓ (D := 3) three_pos σ : (PadicAlgCl ℓ)ˣ) : PadicAlgCl ℓ) •
          (ρ σ : Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ)) := funext fun σ => twist_apply ρ _ σ
    rw [e]
    exact (continuous_signChar ℓ three_pos).smul hc
  · have hfix := (frob_fixes_primitiveRoot_iff hp (not_dvd_5040 hp h1) hσ hζ).2 h1
    rw [twist_eq_on_fixer ρ (by norm_num) (by norm_num) hζ σ hfix]
    exact h p hp hS h1 σ hσ

/-- **Woven over `ℚ(ζ₅₀₄₀)` and mended is Deligne's `ρ_Δ`.** `DeligneDelta ℓ` holds exactly when some continuous `ρ` and
finite `S` have `WovenAt5040 ρ S` and `Mend ρ S`. On the fabric: the node `Mend` is `DeligneDelta` at the primes
`p ≢ 1 (mod 5040)`, the part no field containing `ζ₅₀₄₀` sees. -/
theorem deligneDelta_iff_mend (ℓ : ℕ) [Fact ℓ.Prime] :
    DeligneDelta ℓ ↔ ∃ (ρ : Field.absoluteGaloisGroup ℚ →* Matrix.GeneralLinearGroup (Fin 2) (PadicAlgCl ℓ))
      (S : Finset ℕ), Continuous (fun σ => (ρ σ : Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ))) ∧
        WovenAt5040 ρ S ∧ Mend ρ S := by
  constructor
  · rintro ⟨ρ, S, hc, htr⟩
    exact ⟨ρ, S, hc, fun p hp hS _ => htr p hp hS, fun p hp hS _ => htr p hp hS⟩
  · rintro ⟨ρ, S, hc, h1, h2⟩
    refine ⟨ρ, S, hc, fun p hp hS => ?_⟩
    by_cases hm : p ≡ 1 [MOD 5040]
    · exact h1 p hp hS hm
    · exact h2 p hp hS hm

/-- **The rank-16 fabric from the mend.** With ward and reciprocity at every prime (`WardBalanced16`), the
`D16⁺`-neighbour count of `E8 ⊕ E8` at every odd prime (`CountCL`), a continuous `ρ` woven to `τ` over `ℚ(ζ₅₀₄₀)` and the
mend at the other primes, the rank-16 genus is woven (`globalHolonomy_rank16_of_count`). On the fabric it is the whole
rank-16 fabric, with `Mend` the one node beyond the genus's count and what grh-compact's fields could weave. -/
theorem fabric_rank16 (nbrOdd : ℕ → Fin 2 → Fin 2 → ℕ) (hW : WardBalanced16 nbrOdd) (hC : CountCL nbrOdd)
    (ℓ : ℕ) [Fact ℓ.Prime] (ρ : Field.absoluteGaloisGroup ℚ →* Matrix.GeneralLinearGroup (Fin 2) (PadicAlgCl ℓ))
    (S : Finset ℕ) (hc : Continuous (fun σ => (ρ σ : Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ))))
    (hwov : WovenAt5040 ρ S) (hmend : Mend ρ S) : Fabric (rank16 nbrOdd) :=
  (fabric_iff_globalHolonomy _).2
    (globalHolonomy_rank16_of_count nbrOdd hW hC ℓ ((deligneDelta_iff_mend ℓ).2 ⟨ρ, S, hc, hwov, hmend⟩))

end RH.RhoDelta

#print axioms RH.RhoDelta.horizons_sum
#print axioms RH.RhoDelta.hole_disc_sq
#print axioms RH.RhoDelta.hole_frobenius
#print axioms RH.RhoDelta.horizons_meet_iff
#print axioms RH.RhoDelta.hole_frobenius_meet
#print axioms RH.RhoDelta.hole_cold_of_meet
#print axioms RH.RhoDelta.horizons_meet_iff_ergo
#print axioms RH.RhoDelta.photon_hole
#print axioms RH.RhoDelta.genus_hole
#print axioms RH.RhoDelta.rank16_holes
#print axioms RH.RhoDelta.zero_holes_met
#print axioms RH.RhoDelta.photon_lam
#print axioms RH.RhoDelta.fabric_iff_globalHolonomy
#print axioms RH.RhoDelta.fabric_rank8
#print axioms RH.RhoDelta.photon16_woven
#print axioms RH.RhoDelta.not_dvd_5040
#print axioms RH.RhoDelta.wovenAt5040_iff
#print axioms RH.RhoDelta.tear
#print axioms RH.RhoDelta.deligneDelta_iff_mend
#print axioms RH.RhoDelta.fabric_rank16
