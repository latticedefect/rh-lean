import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Rat.Cast.Lemmas
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

/-!
# Ramanujan and Ihara-RH for the supersingular 2-isogeny graph mod 167, kernel-checked (2026-11-01)
Tom: "we haven't fully leveraged the FLT and the finite group work", "and we have the hasse bound stuff done as well".

`B = brandt167` is the Brandt matrix `B₂(167)` on the 15 supersingular classes mod 167 (Sage `BrandtModule(167)`, the
same matrix as `golden5/GoldenFive.lean`; FLT's `ClassSetHecke` is the Hecke operator it represents). `mass167` are the
Eichler weights `6·2/|Aut|` (3 at `j = 1728`, 2 at `j = 0`, 6 elsewhere; `Σ = 83 = 12 · (167 − 1)/24`, the mass formula),
and `M B` is symmetric for `M = diag(mass)` (`brandt167_selfAdjoint`).

* The photon: `B 1 = 3 · 1` (the Eisenstein vector, eigenvalue `p + 1`; `brandt167_row_sum`).
* **`brandt167_ramanujan`**: every real eigenvector `v` of `B` that is mass-orthogonal to the photon (`Σ mᵢ vᵢ = 0`,
  photon-free) has eigenvalue `λ² ≤ 8 = (2√2)²`. That is the Ramanujan–Petersson (Hasse/Eichler–Deligne) bound at
  `p = 2`, proved here with no Deligne: `N = 83·M(8 − B²) + m mᵀ = L D Lᵀ` with `D ≥ 0`, checked exactly over `ℚ` by the
  kernel (`N167_ldl`, `D167_nonneg`). Exactly one pivot is `0`, on the photon.
* **`brandt167_ihara_rh`**: hence every root `u` of the Ihara factor `2u² − λu + 1` of a photon-free eigenvalue lies on
  the critical circle `‖u‖² = 1/2`, i.e. `Re s = 1/2` under `u = 2^{−s}`: the Riemann hypothesis for the Ihara zeta of
  this graph (a Ramanujan graph).

The golden sector (`B² + B − 1 = 0` on `e₄ − e₆`, `e₇ − e₈`, eigenvalues `1/φ`, `−φ`, from the order-5 / A₅ rung) is
inside the bound. What this does NOT give: ζ's RH. The bridge from these finite Hecke matrices to `RH.Thesis.weilForm`
is a trace-formula identity that is not in Lean (the thesis's `lean_2/ClassicalRH/EichlerSelberg.lean` states it as an
`axiom`, "lifts to ζ(s) ≠ 0", which is RH itself).
-/

namespace RH.Thesis.Ramanujan167

open Matrix

def brandt167 : Matrix (Fin 15) (Fin 15) ℤ := !![1, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0; 1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
  0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0; 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0;
  0, 0, 0, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0;
  0, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 1, 0;
  0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0; 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0;
  0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 1; 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
  0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 0; 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 1;
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1]

/-- Eichler weights `6 · 2/|Aut(E)|`. -/
def mass167 : Fin 15 → ℤ := ![3, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 2, 6, 6, 6]

theorem mass167_sum : ∑ i, mass167 i = 83 := by decide +kernel

theorem brandt167_selfAdjoint : diagonal mass167 * brandt167 = (diagonal mass167 * brandt167)ᵀ := by decide +kernel

theorem brandt167_row_sum : brandt167 *ᵥ (fun _ => 1) = fun _ => 3 := by decide +kernel

def L167 : Matrix (Fin 15) (Fin 15) ℚ := !![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0; (-80/209), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0; (-80/209), (-31/387), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0; (-80/209), (-31/387), (-511/1037), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0; (3/209), (-191/774), (5/1037), (10/2089), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0; (3/209), (1/43), (36/1037), (-965/2089), (424/20247), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0; (3/209), (-191/774), (5/1037), (10/2089), (-8999/20247), (742/21283), 1, 0, 0, 0, 0, 0, 0, 0, 0; (3/209), (1/43), (36/1037), (-893/4178), (-74/397), (-26571/85132), (-5513/82656), 1, 0, 0, 0, 0, 0, 0, 0; (3/209), (1/43), (36/1037), (-893/4178), (404/20247), (-26995/85132), (-17321/82656), (-129763/354365), 1, 0, 0, 0, 0, 0, 0; (3/209), (-191/774), (5/1037), (10/2089), (-643/20247), (-18127/85132), (-581/11808), (-18529/354365), (-2647/32086), 1, 0, 0, 0, 0, 0; (3/209), (1/43), (-351/1037), (-367/4178), (-3764/20247), (-439/42566), (-247/738), (-20048/354365), (-1432/16043), (-1371/147730), 1, 0, 0, 0, 0; (1/209), (-203/774), (-19/1037), (-38/2089), (-899/20247), (191/42566), (-947/11808), (-371/70873), (-265/32086), (-39691/147730), (-40207/1206963), 1, 0, 0, 0; (3/209), (1/43), (-351/1037), (-367/4178), (138/6749), (-651/42566), (221/5904), (2786/354365), (199/16043), (-60923/147730), (-358541/1206963), (-2463190/5048911), 1, 0, 0; (3/209), (1/43), (36/1037), (72/2089), (-3794/20247), (3031/85132), (-1001/2952), (-8372/32215), (-6578/16043), (-4931/147730), (-500777/1206963), (-1023613/5048911), (-772585/2238314), 1, 0; (3/209), (1/43), (36/1037), (72/2089), (128/6749), (-4410/21283), (31/738), (-8624/32215), (-6776/16043), (-20407/73865), (-307438/1206963), (-1562108/5048911), (-1465729/2238314), -1, 1]
def D167 : Fin 15 → ℚ := ![1254, (385452/209), (172142/129), (2080644/1037), (5041503/2089), (14131912/6749), (41162688/21283), (29412295/13776), (655131948/354365), (36784770/16043), (300533787/147730), (419059613/804642), (3344041116/5048911), (1458138771/1119157), 0]

/-- `83 · M (8 − B²) + m mᵀ`, `M = diag(mass)`. -/
def N167 : Matrix (Fin 15) (Fin 15) ℚ :=
  (83 : ℚ) • (diagonal (fun i => (mass167 i : ℚ)) *
    ((8 : ℚ) • 1 - (brandt167.map (Int.cast : ℤ → ℚ)) * (brandt167.map (Int.cast : ℤ → ℚ))))
  + vecMulVec (fun i => (mass167 i : ℚ)) (fun i => (mass167 i : ℚ))

/-- The certificate, checked by the kernel over `ℚ`. -/
theorem N167_ldl : N167 = L167 * diagonal D167 * L167ᵀ := by decide +kernel

theorem D167_nonneg : ∀ i, 0 ≤ D167 i := by decide +kernel

section General

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- An `L D Lᵀ` form with `D ≥ 0` is nonnegative. -/
theorem qform_ldl_nonneg (L : Matrix n n ℝ) (D : n → ℝ) (hD : ∀ i, 0 ≤ D i) (v : n → ℝ) :
    0 ≤ v ⬝ᵥ ((L * diagonal D * Lᵀ) *ᵥ v) := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose]
  simp only [dotProduct, mulVec_diagonal]
  exact Finset.sum_nonneg fun i _ => by
    have := hD i
    nlinarith [mul_self_nonneg ((Lᵀ *ᵥ v) i)]

/-- On a photon-free eigenvector the form `83·M(8 − B²) + m mᵀ` is `83 (8 − λ²) Σ mᵢ vᵢ²`. -/
theorem qform_N (m : n → ℝ) (B : Matrix n n ℝ) (lam : ℝ) (v : n → ℝ) (hv : B *ᵥ v = lam • v)
    (hperp : m ⬝ᵥ v = 0) :
    v ⬝ᵥ (((83 : ℝ) • (diagonal m * ((8 : ℝ) • 1 - B * B)) + vecMulVec m m) *ᵥ v)
      = 83 * (8 - lam ^ 2) * ∑ i, m i * v i ^ 2 := by
  have hBB : (B * B) *ᵥ v = lam ^ 2 • v := by
    rw [← mulVec_mulVec, hv, mulVec_smul, hv, smul_smul, sq]
  rw [add_mulVec, smul_mulVec, ← mulVec_mulVec, sub_mulVec, smul_mulVec, one_mulVec, hBB,
    vecMulVec_mulVec, hperp]
  simp only [dotProduct, mulVec_diagonal, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
    MulOpposite.op_zero, zero_smul, Pi.zero_apply, add_zero, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => by ring

theorem map_qN (m : n → ℚ) (B : Matrix n n ℤ) :
    ((83 : ℚ) • (diagonal m * ((8 : ℚ) • 1 - B.map (Int.cast : ℤ → ℚ) * B.map (Int.cast : ℤ → ℚ)))
      + vecMulVec m m).map (Rat.cast : ℚ → ℝ)
    = (83 : ℝ) • (diagonal (fun i => (m i : ℝ)) * ((8 : ℝ) • 1 - B.map (Int.cast : ℤ → ℝ) * B.map (Int.cast : ℤ → ℝ)))
      + vecMulVec (fun i => (m i : ℝ)) (fun i => (m i : ℝ)) := by
  ext i j
  simp [Matrix.mul_apply, vecMulVec_apply, diagonal_apply, Matrix.sub_apply, Matrix.one_apply]
  left; split_ifs <;> simp

theorem map_ldl (L : Matrix n n ℚ) (D : n → ℚ) :
    (L * diagonal D * Lᵀ).map (Rat.cast : ℚ → ℝ)
      = L.map (Rat.cast : ℚ → ℝ) * diagonal (fun i => (D i : ℝ)) * (L.map (Rat.cast : ℚ → ℝ))ᵀ := by
  ext i j
  simp only [Matrix.map_apply, Matrix.mul_apply, Matrix.transpose_apply, Rat.cast_sum, Rat.cast_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  by_cases h : l = k <;> simp [h]

end General

/-- **Ramanujan at 167, p = 2.** A real eigenvector of `B₂(167)` that is mass-orthogonal to the photon has `λ² ≤ 8`. -/
theorem brandt167_ramanujan (v : Fin 15 → ℝ) (lam : ℝ)
    (hv : brandt167.map (Int.cast : ℤ → ℝ) *ᵥ v = lam • v)
    (hperp : (fun i => (mass167 i : ℝ)) ⬝ᵥ v = 0) (hne : v ≠ 0) : lam ^ 2 ≤ 8 := by
  have hcast : N167.map (Rat.cast : ℚ → ℝ)
      = (83 : ℝ) • (diagonal (fun i => ((mass167 i : ℚ) : ℝ)) *
          ((8 : ℝ) • 1 - brandt167.map (Int.cast : ℤ → ℝ) * brandt167.map (Int.cast : ℤ → ℝ)))
        + vecMulVec (fun i => ((mass167 i : ℚ) : ℝ)) (fun i => ((mass167 i : ℚ) : ℝ)) :=
    map_qN (fun i => (mass167 i : ℚ)) brandt167
  have hnn := qform_ldl_nonneg (L167.map (Rat.cast : ℚ → ℝ)) (fun i => (D167 i : ℝ))
    (fun i => by exact_mod_cast D167_nonneg i) v
  rw [← map_ldl, ← N167_ldl, hcast] at hnn
  simp only [Rat.cast_intCast] at hnn
  rw [qform_N _ _ lam v hv hperp] at hnn
  have hpos : 0 < ∑ i, (mass167 i : ℝ) * v i ^ 2 := by
    obtain ⟨j, hj⟩ : ∃ j, v j ≠ 0 := Function.ne_iff.mp hne
    have hm : ∀ i, (2 : ℝ) ≤ mass167 i := by
      intro i; have : (2 : ℤ) ≤ mass167 i := by revert i; decide
      exact_mod_cast this
    refine lt_of_lt_of_le ?_ (Finset.single_le_sum (f := fun i => (mass167 i : ℝ) * v i ^ 2)
      (fun i _ => mul_nonneg (by linarith [hm i]) (sq_nonneg _)) (Finset.mem_univ j))
    exact mul_pos (by linarith [hm j]) (by positivity)
  nlinarith

/-- The Ihara factor `2u² − λu + 1` of an eigenvalue with `λ² ≤ 8` has all its roots on `‖u‖² = 1/2`. -/
theorem ihara_root_on_circle (lam : ℝ) (hlam : lam ^ 2 ≤ 8) (u : ℂ)
    (hu : 2 * u ^ 2 - lam * u + 1 = 0) : Complex.normSq u = 1 / 2 := by
  have hre := congrArg Complex.re hu
  have him := congrArg Complex.im hu
  simp [sq, Complex.mul_re, Complex.mul_im] at hre him
  rw [Complex.normSq_apply]
  by_cases hb : u.im = 0
  · rw [hb] at hre ⊢
    nlinarith [sq_nonneg (4 * u.re - lam)]
  · have ha : u.re = lam / 4 := by
      have : u.im * (4 * u.re - lam) = 0 := by linarith
      rcases mul_eq_zero.mp this with h | h
      · exact absurd h hb
      · linarith
    rw [ha] at hre ⊢
    nlinarith

/-- **RH for the Ihara zeta of the 167 graph.** Every Ihara root of a photon-free eigenvalue is on the critical circle. -/
theorem brandt167_ihara_rh (v : Fin 15 → ℝ) (lam : ℝ)
    (hv : brandt167.map (Int.cast : ℤ → ℝ) *ᵥ v = lam • v)
    (hperp : (fun i => (mass167 i : ℝ)) ⬝ᵥ v = 0) (hne : v ≠ 0) (u : ℂ)
    (hu : 2 * u ^ 2 - lam * u + 1 = 0) : Complex.normSq u = 1 / 2 :=
  ihara_root_on_circle lam (brandt167_ramanujan v lam hv hperp hne) u hu

/-! ## The swapped pairs and the Cunningham chain 41 → 83 → 167
Sage (2026-11-01): mod 167 there are 15 supersingular `j`, 11 of them in `𝔽₁₆₇`; the other 4 form two Frobenius pairs.
Frobenius is the Atkin–Lehner flip (sealed, `cmfrob`), and on the cuspidal Brandt module `w₁₆₇ = −Frob`, so
`genus X₀(p)⁺ = dim(w = +1) = #(swapped pairs)`. Along the Cunningham chain `41 → 83 → 167` (`2p + 1`), the genus of
`X₀(p)⁺` is `0, 1, 2` (41 is Ogg's supersingular/Monster prime: every supersingular `j` is in `𝔽₄₁`). At 167 the two
pairs are `(4 6)` and `(7 8)`, the swap commutes with `B`, and its `−1` space is spanned by `gold1 = e₄ − e₆` and
`gold2 = e₇ − e₈`, on which `B² + B − 1 = 0` (`GoldenFive`): the Hecke eigenvalues `1/φ`, `−φ` of the genus-2 curve
`X₀(167)⁺`. The chain also runs through the mass formula: `Σ mass167 = 83`, i.e. the Eichler mass `(167 − 1)/24 = 83/12`. -/

/-- The involution exchanging the two non-`𝔽₁₆₇` supersingular pairs. -/
def frob167 : Equiv.Perm (Fin 15) := Equiv.swap 4 6 * Equiv.swap 7 8

/-- It is a symmetry of the 2-isogeny graph mod 167. -/
theorem frob167_comm : brandt167.submatrix frob167 frob167 = brandt167 := by decide +kernel

/-- `167 = 2·83 + 1` and `83 = 2·41 + 1`, all prime: the Cunningham chain, and `Σ mass = 83 = (167 − 1)/2`. -/
theorem cunningham_chain : Nat.Prime 41 ∧ Nat.Prime 83 ∧ Nat.Prime 167 ∧ 83 = 2 * 41 + 1 ∧ 167 = 2 * 83 + 1 ∧
    (∑ i, mass167 i) = (167 - 1) / 2 := by
  refine ⟨by norm_num, by norm_num, by norm_num, rfl, rfl, ?_⟩
  rw [mass167_sum]; rfl

end RH.Thesis.Ramanujan167
