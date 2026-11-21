import Slope

/-!
# AlpoSkeleton.Lift — the construction under the slope layer, reduced: nearly orthogonal lifted rows

Fifth pass on the skeleton. Under `Slope.inert_aux_on_windows` the outside tree builds, at each point of a family's
windows, a record `D7` (`Formalism/LocalRingCardinality/RhoDetPrimeEqMuTildeMulChiPow.lean:76`) whose auxiliary map
`Bk u : Nu u → dual RR` (`DataArith.lean:139`) is a matrix of Bessel periods of the lifted forms (`BuRational`, `BesselId`),
and proves four inputs of it (`GlobalTheoremInputs`, `Formalism/SharpRestriction/GlobalTheoremInputs.lean:158`):
`LinkS` (the lifted vectors are nearly orthogonal: Gram entries off the diagonal within `e^{−x^{ε/8}}`), `LinkG` (at the
places over the inert primes the kernel lattice lies `τ_w` deep, `LocLe`, and the depths cover the class sums),
`LinkDIV` (the map's archimedean height is at most an explicit `h = hExpl6`, and `h` is at most the main term plus the
error), `LinkMu`, `LinkIRR`; the Harder–Narasimhan slope theorem then gives the slope chain. Here, over `ℤ`:

* §1 Three facts about an integer square matrix `A`, from Mathlib: `abs_det_le_rowNorm` (Hadamard,
  `|det A| ≤ Π ‖row i‖`, from `Orientation.abs_volumeForm_apply_le`), `pow_sum_dvd_det` (rows divisible by `p^{d i}` give
  `p^{Σ d i} ∣ det A`), `det_ne_zero_of_nearOrth` (a diagonally dominant Gram matrix `A Aᵀ` gives `det A ≠ 0`, from
  `det_ne_zero_of_sum_row_lt_diag`).
* §2 `LiftAux`: the record reduced, with its four inputs as fields (`nearOrth` for `LinkS`, `dvd_row` and `count` for
  `LinkG`, `height` for `LinkDIV`); `LiftAux.inertAux`: `Z = det A` is an inert auxiliary integer (Hadamard in place of the
  slope theorem).
* §3 On windows: `LiftOnWindows`, the door `inertAuxOnWindows_of_lift`, `everyCharacter_of_lift`,
  `riemannHypothesis_of_lift`. Node (`sorry`): `lift_on_windows`.
-/

set_option autoImplicit false

namespace RH.AlpoSkeleton.Lift

open RH.AlpoSkeleton RH.AlpoSkeleton.Core RH.AlpoSkeleton.Slope

noncomputable section

/-! ## §1 An integer square matrix: Hadamard, row depths, near-orthogonality -/

/-- **Hadamard's inequality** for a real square matrix: `|det A|` is at most the product of the Euclidean lengths of its
rows. On the proof path it is the slope inequality at this rank: the size of the determinant from the rows' lengths. -/
theorem abs_det_le_prod_norm {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    |A.det| ≤ ∏ i, ‖(WithLp.toLp 2 (A i) : EuclideanSpace ℝ (Fin n))‖ := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n) := ⟨finrank_euclideanSpace_fin⟩
  set b := EuclideanSpace.basisFun (Fin n) ℝ
  set o : Orientation ℝ (EuclideanSpace ℝ (Fin n)) (Fin n) := b.toBasis.orientation
  have h := o.abs_volumeForm_apply_le (fun i => (WithLp.toLp 2 (A i) : EuclideanSpace ℝ (Fin n)))
  rw [o.volumeForm_robust b rfl, Module.Basis.det_apply] at h
  convert h using 2
  rw [← Matrix.det_transpose]
  congr 1

/-- The Euclidean length of row `i` of an integer matrix. -/
def rowNorm {r : ℕ} (A : Matrix (Fin r) (Fin r) ℤ) (i : Fin r) : ℝ := Real.sqrt (∑ j, ((A i j : ℝ)) ^ 2)

/-- **Hadamard for an integer matrix**: `|det A| ≤ Π_i rowNorm A i`. On the proof path it bounds the auxiliary integer's
size by the lifted rows' lengths. -/
theorem abs_det_le_rowNorm {r : ℕ} (A : Matrix (Fin r) (Fin r) ℤ) : |((A.det : ℤ) : ℝ)| ≤ ∏ i, rowNorm A i := by
  have h := abs_det_le_prod_norm (A.map fun x => (x : ℝ))
  rw [← Int.cast_det] at h
  convert h using 2 with i
  rw [EuclideanSpace.norm_eq]
  unfold rowNorm
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [Real.norm_eq_abs, sq_abs]

/-- **Row depths multiply**: if every entry of row `i` is divisible by `p^{d i}`, then `p^{Σ d i}` divides `det A`. On the
proof path it turns the lifts' depths at a prime into the auxiliary integer's divisibility there. -/
theorem pow_sum_dvd_det {r : ℕ} (A : Matrix (Fin r) (Fin r) ℤ) (p : ℕ) (d : Fin r → ℕ)
    (h : ∀ i j, ((p ^ d i : ℕ) : ℤ) ∣ A i j) : ((p ^ ∑ i, d i : ℕ) : ℤ) ∣ A.det := by
  rw [Matrix.det_apply]
  refine Finset.dvd_sum fun σ _ => ?_
  have e : ((p ^ ∑ i, d i : ℕ) : ℤ) = ∏ i, ((p ^ d (σ i) : ℕ) : ℤ) := by
    rw [Equiv.prod_comp σ (fun i => ((p ^ d i : ℕ) : ℤ))]
    push_cast
    rw [Finset.prod_pow_eq_pow_sum]
  rw [e, Units.smul_def]
  exact Dvd.dvd.mul_left (Finset.prod_dvd_prod_of_dvd _ _ fun i _ => h (σ i) i) _

/-- The Gram matrix `A Aᵀ` of the rows. -/
def gramZ {r : ℕ} (A : Matrix (Fin r) (Fin r) ℤ) : Matrix (Fin r) (Fin r) ℤ := A * A.transpose

/-- **Nearly orthogonal rows are independent**: if each row's Gram entries off the diagonal add up to less than its own,
then `det A ≠ 0`. On the proof path it gives the auxiliary integer's nonvanishing from the lifts' near-orthogonality. -/
theorem det_ne_zero_of_nearOrth {r : ℕ} (A : Matrix (Fin r) (Fin r) ℤ)
    (h : ∀ i, ∑ j ∈ Finset.univ.erase i, |((gramZ A i j : ℤ) : ℝ)| < |((gramZ A i i : ℤ) : ℝ)|) : A.det ≠ 0 := by
  have hG : ((gramZ A).map fun x => (x : ℝ)).det ≠ 0 :=
    det_ne_zero_of_sum_row_lt_diag (by simpa [Real.norm_eq_abs] using h)
  rw [← Int.cast_det] at hG
  intro h0
  apply hG
  unfold gramZ
  rw [Matrix.det_mul, Matrix.det_transpose, h0, zero_mul, Int.cast_zero]

/-! ## §2 The lifted rows as an inert auxiliary integer -/

variable (Λ : Level)

/-- **Lifted rows at `x`, of multiplicity `m`.** An integer square matrix whose rows are nearly orthogonal (`nearOrth`),
whose row `i` is divisible by `p^{depth i p}` at the primes of `S` (`dvd_row`), whose total depths dominate `m` times the
inert-prime count (`count`), and whose rows' lengths multiply to at most `exp (m · main + E)` (`height`). On the proof path
it is the construction that gives an inert auxiliary integer. -/
structure LiftAux (ξ : PChar) (x : ℝ) (m : ℕ) (E : ℝ) where
  r : ℕ
  A : Matrix (Fin r) (Fin r) ℤ
  nearOrth : ∀ i, ∑ j ∈ Finset.univ.erase i, |((gramZ A i j : ℤ) : ℝ)| < |((gramZ A i i : ℤ) : ℝ)|
  S : Finset ℕ
  prime : ∀ p ∈ S, p.Prime
  depth : Fin r → ℕ → ℕ
  dvd_row : ∀ p ∈ S, ∀ i j, ((p ^ depth i p : ℕ) : ℤ) ∣ A i j
  count : (m : ℝ) * ask Λ ξ x 1 ≤ ∑ p ∈ S, ((∑ i, depth i p : ℕ) : ℝ) * Real.log p
  height : Real.log (∏ i, rowNorm A i) ≤ m * main Λ ξ x 1 + E

/-- **The determinant of the lifted rows is an inert auxiliary integer**: `Z = det A`, nonzero by near-orthogonality,
divisible by `p^{Σ_i depth i p}`, of size at most the rows' lengths by Hadamard. -/
def LiftAux.inertAux {ξ : PChar} {x : ℝ} {m : ℕ} {E : ℝ} (L : LiftAux Λ ξ x m E) : InertAuxM Λ ξ x m E where
  S := L.S
  prime := L.prime
  mult := fun p => ∑ i, L.depth i p
  Z := L.A.det
  ne_zero := det_ne_zero_of_nearOrth L.A L.nearOrth
  dvd := fun p hp => pow_sum_dvd_det L.A p (fun i => L.depth i p) (L.dvd_row p hp)
  count := L.count
  size := by
    have h0 : (0 : ℝ) < |((L.A.det : ℤ) : ℝ)| :=
      abs_pos.2 (Int.cast_ne_zero.2 (det_ne_zero_of_nearOrth L.A L.nearOrth))
    exact (Real.log_le_log h0 (abs_det_le_rowNorm L.A)).trans L.height

/-! ## §3 On windows -/

/-- Lifted rows on windows at `ψ`: for small `ε`, windows `[Y, Y^{3/2}]` beyond every point on which, at every real host
good on the window, each `x` has a multiplicity `m` in `[x^{1/2−ε}, x^{1/2+ε/2}]` and lifted rows of excess
`2 m x^{1/2+Cε}`. -/
def LiftOnWindows (ψ : PChar) : Prop :=
  ∃ C ε₁ : ℝ, 0 ≤ C ∧ 0 < ε₁ ∧ ε₁ ≤ 1 / 2 ∧ ∀ ε : ℝ, 0 < ε → ε < ε₁ → ∀ y : ℝ, ∃ Y : ℝ, y ≤ Y ∧
    ∀ ξ : PChar, ξ.IsReal → (∀ x : ℝ, Y ≤ x → x ≤ Y ^ ((3 : ℝ) / 2) → HostAt (Level.cyc ψ) ξ ε x) →
      ∀ x : ℝ, Y ≤ x → x ≤ Y ^ ((3 : ℝ) / 2) →
        ∃ m : ℕ, MultWindow ε x m ∧ Nonempty (LiftAux (Level.cyc ψ) ξ x m (2 * m * x ^ ((1 : ℝ) / 2 + C * ε)))

/-- **Door: inert auxiliary integers on windows from lifted rows on windows.** -/
theorem inertAuxOnWindows_of_lift (ψ : PChar) (h : LiftOnWindows ψ) : InertAuxOnWindows ψ := by
  obtain ⟨C, ε₁, hC, hε₁, hε₁2, h⟩ := h
  refine ⟨C, ε₁, hC, hε₁, hε₁2, fun ε hε hεl y => ?_⟩
  obtain ⟨Y, hyY, hY⟩ := h ε hε hεl y
  refine ⟨Y, hyY, fun ξ hξ hH x h1 h2 => ?_⟩
  obtain ⟨m, hm, ⟨L⟩⟩ := hY ξ hξ hH x h1 h2
  exact ⟨m, hm, ⟨LiftAux.inertAux (Level.cyc ψ) L⟩⟩

/-- **Door: `EveryCharacter` (the GRH root's statement) from the hosts and lifted rows on windows.** -/
theorem everyCharacter_of_lift (hH : ∀ ψ, HostOnWindows ψ) (hL : ∀ ψ, LiftOnWindows ψ) :
    RH.AlpoClose.EveryCharacter :=
  everyCharacter_of_inertAux hH fun ψ => inertAuxOnWindows_of_lift ψ (hL ψ)

/-- **Door: RH from the hosts and lifted rows on windows.** -/
theorem riemannHypothesis_of_lift (hH : ∀ ψ, HostOnWindows ψ) (hL : ∀ ψ, LiftOnWindows ψ) : RiemannHypothesis :=
  riemannHypothesis_of_inertAux hH fun ψ => inertAuxOnWindows_of_lift ψ (hL ψ)

/-- **Node: lifted rows on windows.** For every primitive `ψ`, on windows and at every real host good on the window, an
integer square matrix with nearly orthogonal rows, depths at the primes whose total covers `m` times the inert-prime count
of `ψ`'s cyclic level, and rows' lengths multiplying to at most `exp (m · main + 2 m x^{1/2+Cε})`, with `m` in
`[x^{1/2−ε}, x^{1/2+ε/2}]`. On the proof path it is the construction the lift layer's doors apply. -/
theorem lift_on_windows (ψ : PChar) : LiftOnWindows ψ := sorry

/-- **N0 through the lift layer**: `host_on_windows`, `lift_on_windows`. -/
theorem riemannHypothesis_lift : RiemannHypothesis := riemannHypothesis_of_lift host_on_windows lift_on_windows

end

end RH.AlpoSkeleton.Lift

#print axioms RH.AlpoSkeleton.Lift.abs_det_le_prod_norm
#print axioms RH.AlpoSkeleton.Lift.abs_det_le_rowNorm
#print axioms RH.AlpoSkeleton.Lift.pow_sum_dvd_det
#print axioms RH.AlpoSkeleton.Lift.det_ne_zero_of_nearOrth
#print axioms RH.AlpoSkeleton.Lift.LiftAux.inertAux
#print axioms RH.AlpoSkeleton.Lift.inertAuxOnWindows_of_lift
#print axioms RH.AlpoSkeleton.Lift.everyCharacter_of_lift
#print axioms RH.AlpoSkeleton.Lift.riemannHypothesis_of_lift
#print axioms RH.AlpoSkeleton.Lift.riemannHypothesis_lift
