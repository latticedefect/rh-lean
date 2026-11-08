import TauThreeDigits

/-!
# V232 carry bound on the original octavians (structural only)

Unchanged original objects: `DesertOctavian.star`, `normSq`, `octConj`,
`Generations.octB`, `Generations.octC`, `latticeVec`, `physicalVec` (`k/12`),
`latticeN`, `conjCoefficients`, the supplier `latticeProduct` /
`physical_latticeProduct` (`LatticeClosure`), the V228 objects `polar`, `e0`,
`polarC`, `oneC`, `unitList`, and the V231 objects `assoc`, `mmul`, `A`, `Phi`,
`assocC`.

New definitions (over every commutative ring `R`):
* `idM = !![e0, 0; 0, e0]` (the identity matrix of `mmul`);
* `PR` (PRIMARY convention, right-nested, `a₁` outermost):
  `PR [a] = A a`, `PR (a :: b :: w) = mmul (A a) (PR (b :: w))`, `PR [] = idM`;
* `PL w = foldl (fun M a => mmul M (A a)) idM w` (left-nested:
  `PL (w ++ [a]) = mmul (PL w) (A a)`, `PL [a] = A a`);
* `tau M = -Phi M` (so `tau (PR [a,b,c])` is the V231 carry);
* for `M = !![α, β; γ, δ]` (V230 `sgcore.py`, lines 43-72):
  `Zvec M = N(α) • δ - γ (ᾱ β)`,
  `DeltaL M = N(α) N(δ) + N(β) N(γ) - B((δ̄ γ)(ᾱ β), e0)`,
  `DeltaR M = N(α) N(δ) + N(β) N(γ) - B((δ̄ (γ ᾱ)) β, e0)`;
* `ct M = (conjugate transpose)`, `J (a₁ … a_r) = (ā_r, …, ā₁)`.

Results:
* (a1) `tau_eq_DeltaL_sub_DeltaR`: `tau M = DeltaL M - DeltaR M` for every `M`;
* (a2) `DeltaR_mmul_A`: `DeltaR (A a M) = DeltaR M`, `DeltaR_A`: `DeltaR (A a) = 1`,
  hence `DeltaR_PR`: `DeltaR (PR w) = 1` for every word;
* (a3) `schur`: `N(α) · DeltaL M = N(Zvec M)` for every `M`;
* (a4) over `ℝ`: `tau_PR_ge_neg_one`: `α (PR w) ≠ 0 → -1 ≤ tau (PR w)`;
  `tau_PR_eq_neg_one_iff`: then `tau (PR w) = -1 ↔ Zvec (PR w) = 0`;
  `one_add_tau_PR`: `1 + tau = N(Z)/N(α)`; on original octavians
  `tau_octavian`: `tau (PR (cs.map phys)) = tauC (PRC cs)` is an integer and
  `tauC_ge_neg_one`;
* (b) `tau_w114`: `tau (PR w114) = -1` for the four original-octavian digits of the
  V230 tie-free record, with `Zvec_w114 = 0`, `DeltaL = 0`, `DeltaR = 1`,
  `normSq α = 114`; `tau_w64 = -1` (lexmin record); `carry_bound_sharp`.
  `w114_strict_root_witness`: the Gauss-map chain `x₀ = λ/114`,
  `x_k = x_{k-1}⁻¹ - a_k` ends at `x₄ = 0`, and every nonzero node satisfies the 240
  STRICT root inequalities `B(x_k, u) < 1`, `u ∈ unitList` (integer form
  `B(W_k, u) < q_k`); `x0_w114`: `x₀ = γ α⁻¹` for `PR w114`. This is a strict
  root-inequality witness; no Voronoi-cell lemma is claimed.
* (c) `ct_mmul`, `ct_A`, `PL_eq_ct_PR_J`: `PL w = ct (PR (J w))`; `tau_PL`:
  `tau (PL w) = -tau (PR (J w))`; `tau_PL_le_one` and `tau_PL_eq_one_iff`.

Structural only: moves no RH node and supplies no signed bound. Minimality of the
witnesses is not addressed.
-/

namespace DesertOctavian.V232

open DesertOctavian
open DesertOctavian.V228
open DesertOctavian.V231

section Ring

variable {R : Type*} [CommRing R]

/-! ## Definitions -/

/-- The identity matrix of `mmul`. -/
def idM : Matrix (Fin 2) (Fin 2) (Fin 8 → R) := !![e0, 0; 0, e0]

/-- The right-nested word product (primary convention, `a₁` outermost). -/
def PR : List (Fin 8 → R) → Matrix (Fin 2) (Fin 2) (Fin 8 → R)
  | [] => idM
  | [a] => A a
  | a :: b :: w => mmul (A a) (PR (b :: w))

/-- The left-nested word product `((A a₁ A a₂) …) A a_r`. -/
def PL (w : List (Fin 8 → R)) : Matrix (Fin 2) (Fin 2) (Fin 8 → R) :=
  w.foldl (fun M a => mmul M (A a)) idM

/-- The carry `tau M = -Phi M = -B([α, β, γ], δ)`. -/
def tau (M : Matrix (Fin 2) (Fin 2) (Fin 8 → R)) : R := -Phi M

/-- The Schur vector `Z = N(α) δ - γ (ᾱ β)`. -/
def Zvec (M : Matrix (Fin 2) (Fin 2) (Fin 8 → R)) : Fin 8 → R :=
  normSq (M 0 0) • M 1 1 - star (M 1 0) (star (octConj (M 0 0)) (M 0 1))

/-- `DeltaL M = N(α) N(δ) + N(β) N(γ) - B((δ̄ γ)(ᾱ β), 1)`. -/
def DeltaL (M : Matrix (Fin 2) (Fin 2) (Fin 8 → R)) : R :=
  normSq (M 0 0) * normSq (M 1 1) + normSq (M 0 1) * normSq (M 1 0) -
    polar (star (star (octConj (M 1 1)) (M 1 0)) (star (octConj (M 0 0)) (M 0 1))) e0

/-- `DeltaR M = N(α) N(δ) + N(β) N(γ) - B((δ̄ (γ ᾱ)) β, 1)`. -/
def DeltaR (M : Matrix (Fin 2) (Fin 2) (Fin 8 → R)) : R :=
  normSq (M 0 0) * normSq (M 1 1) + normSq (M 0 1) * normSq (M 1 0) -
    polar (star (star (octConj (M 1 1)) (star (M 1 0) (octConj (M 0 0)))) (M 0 1)) e0

/-- Conjugate transpose. -/
def ct (M : Matrix (Fin 2) (Fin 2) (Fin 8 → R)) : Matrix (Fin 2) (Fin 2) (Fin 8 → R) :=
  Matrix.of fun i j => octConj (M j i)

/-- `J (a₁, …, a_r) = (ā_r, …, ā₁)`. -/
def J (w : List (Fin 8 → R)) : List (Fin 8 → R) := (w.map octConj).reverse

/-! ## Entry lemmas -/

theorem mmul_apply (M P : Matrix (Fin 2) (Fin 2) (Fin 8 → R)) (i j : Fin 2) :
    mmul M P i j = star (M i 0) (P 0 j) + star (M i 1) (P 1 j) := rfl

theorem ct_apply (M : Matrix (Fin 2) (Fin 2) (Fin 8 → R)) (i j : Fin 2) :
    ct M i j = octConj (M j i) := rfl

theorem A_00 (x : Fin 8 → R) : A x 0 0 = x := rfl
theorem A_01 (x : Fin 8 → R) : A x 0 1 = e0 := rfl
theorem A_10 (x : Fin 8 → R) : A x 1 0 = e0 := rfl
theorem A_11 (x : Fin 8 → R) : A x 1 1 = 0 := rfl
theorem idM_00 : (idM : Matrix (Fin 2) (Fin 2) (Fin 8 → R)) 0 0 = e0 := rfl
theorem idM_01 : (idM : Matrix (Fin 2) (Fin 2) (Fin 8 → R)) 0 1 = 0 := rfl
theorem idM_10 : (idM : Matrix (Fin 2) (Fin 2) (Fin 8 → R)) 1 0 = 0 := rfl
theorem idM_11 : (idM : Matrix (Fin 2) (Fin 2) (Fin 8 → R)) 1 1 = e0 := rfl

/-! ## Linear-algebra helpers -/

theorem octConj_add (x y : Fin 8 → R) : octConj (x + y) = octConj x + octConj y := by
  funext i
  fin_cases i <;> simp [octConj] <;> ring

theorem octConj_zero : octConj (0 : Fin 8 → R) = 0 := by
  funext i
  fin_cases i <;> simp [octConj]

theorem octConj_e0 : octConj (e0 : Fin 8 → R) = e0 := by
  funext i
  fin_cases i <;> simp [octConj, e0]

theorem octConj_smul (r : R) (x : Fin 8 → R) : octConj (r • x) = r • octConj x := by
  funext i
  fin_cases i <;> simp [octConj]

theorem polar_octConj_both (u v : Fin 8 → R) : polar (octConj u) (octConj v) = polar u v := by
  simp only [polar_eq_two_weightedInner, V133.weightedInner, octConj,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

theorem polar_smul_left (r : R) (u v : Fin 8 → R) : polar (r • u) v = r * polar u v := by
  rw [polar_comm, polar_smul_right, polar_comm]

theorem polar_zero_right (w : Fin 8 → R) : polar w (0 : Fin 8 → R) = 0 := by
  rw [polar_comm, polar_zero_left]

theorem normSq_sub' (u y : Fin 8 → R) : normSq (u - y) = normSq u + normSq y - polar u y := by
  simp only [polar, normSq, Pi.add_apply, Pi.sub_apply]
  ring

theorem normSq_zero' : normSq (0 : Fin 8 → R) = 0 := by
  simp [normSq]

theorem normSq_e0 : normSq (e0 : Fin 8 → R) = 1 := by
  simp [normSq, e0]

/-- `Re((x y) z) = Re(x (y z))`, from `assoc_re`. -/
theorem polar_e0_assoc (x y z : Fin 8 → R) :
    polar (star (star x y) z) e0 = polar (star x (star y z)) e0 := by
  have h := assoc_re x y z
  rw [assoc, Pi.sub_apply, sub_eq_zero] at h
  rw [polar_e0, polar_e0, h]

theorem polar_conj_e0 (d X : Fin 8 → R) : polar (star (octConj d) X) e0 = polar X d := by
  rw [polar_star_adjoint (octConj d) X e0, octConj_involutive, star_e0_right]

theorem assoc_conj_mid (g a b : Fin 8 → R) : assoc g (octConj a) b = -assoc g a b := by
  have h1 : octConj a + a = (2 * a 0) • (e0 : Fin 8 → R) := by
    rw [octConj_eq]
    abel
  have h2 := assoc_add_mid g (octConj a) a b
  rw [h1, assoc_scalar_mid] at h2
  rw [eq_neg_iff_add_eq_zero]
  exact h2.symm

/-! ## Products -/

theorem mmul_idM_right (M : Matrix (Fin 2) (Fin 2) (Fin 8 → R)) : mmul M idM = M := by
  ext i j : 2
  fin_cases j
  · rw [mmul_apply]
    simp only [Fin.zero_eta, Fin.isValue]
    rw [idM_00, idM_10, star_e0_right, star_zero_right, add_zero]
  · rw [mmul_apply]
    simp only [Fin.mk_one, Fin.isValue]
    rw [idM_01, idM_11, star_e0_right, star_zero_right, zero_add]

theorem mmul_idM_left (M : Matrix (Fin 2) (Fin 2) (Fin 8 → R)) : mmul idM M = M := by
  ext i j : 2
  fin_cases i
  · rw [mmul_apply]
    simp only [Fin.zero_eta, Fin.isValue]
    rw [idM_00, idM_01, star_e0_left, star_zero_left, add_zero]
  · rw [mmul_apply]
    simp only [Fin.mk_one, Fin.isValue]
    rw [idM_10, idM_11, star_e0_left, star_zero_left, zero_add]

theorem PR_singleton (a : Fin 8 → R) : PR [a] = A a := rfl

theorem PR_cons (a : Fin 8 → R) (w : List (Fin 8 → R)) : PR (a :: w) = mmul (A a) (PR w) := by
  cases w with
  | nil => exact (mmul_idM_right (A a)).symm
  | cons b w => rfl

/-- The length-3 reduction: `PR [a, b, c]` is the V231 right-bracketed product. -/
theorem PR_three (a b c : Fin 8 → R) : PR [a, b, c] = mmul (A a) (mmul (A b) (A c)) := rfl

/-- `tau (PR [a, b, c])` is the V231 three-digit carry `N(b) N([a,b,c])`. -/
theorem tau_PR_three (a b c : Fin 8 → R) :
    tau (PR [a, b, c]) = normSq b * normSq (assoc a b c) :=
  tau_three_digits a b c

theorem PL_nil : PL ([] : List (Fin 8 → R)) = idM := rfl

theorem PL_singleton (a : Fin 8 → R) : PL [a] = A a := mmul_idM_left (A a)

theorem PL_append_singleton (w : List (Fin 8 → R)) (a : Fin 8 → R) :
    PL (w ++ [a]) = mmul (PL w) (A a) := by
  simp only [PL, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem PL_three (a b c : Fin 8 → R) : PL [a, b, c] = mmul (mmul (A a) (A b)) (A c) := by
  show mmul (mmul (mmul idM (A a)) (A b)) (A c) = _
  rw [mmul_idM_left]

theorem tau_PL_three (a b c : Fin 8 → R) :
    tau (PL [a, b, c]) = -(normSq b * normSq (assoc a b c)) := by
  rw [PL_three, tau, tau_other_bracket]

theorem mmulA_00 (x : Fin 8 → R) (M : Matrix (Fin 2) (Fin 2) (Fin 8 → R)) :
    mmul (A x) M 0 0 = star x (M 0 0) + M 1 0 := by
  rw [mmul_apply, A_00, A_01, star_e0_left]

theorem mmulA_01 (x : Fin 8 → R) (M : Matrix (Fin 2) (Fin 2) (Fin 8 → R)) :
    mmul (A x) M 0 1 = star x (M 0 1) + M 1 1 := by
  rw [mmul_apply, A_00, A_01, star_e0_left]

theorem mmulA_10 (x : Fin 8 → R) (M : Matrix (Fin 2) (Fin 2) (Fin 8 → R)) :
    mmul (A x) M 1 0 = M 0 0 := by
  rw [mmul_apply, A_10, A_11, star_e0_left, star_zero_left, add_zero]

theorem mmulA_11 (x : Fin 8 → R) (M : Matrix (Fin 2) (Fin 2) (Fin 8 → R)) :
    mmul (A x) M 1 1 = M 0 1 := by
  rw [mmul_apply, A_10, A_11, star_e0_left, star_zero_left, add_zero]

/-! ## (a1) `tau = DeltaL - DeltaR` -/

theorem DeltaL_term (M : Matrix (Fin 2) (Fin 2) (Fin 8 → R)) :
    polar (star (star (octConj (M 1 1)) (M 1 0)) (star (octConj (M 0 0)) (M 0 1))) e0 =
      polar (star (M 1 0) (star (octConj (M 0 0)) (M 0 1))) (M 1 1) := by
  rw [polar_e0_assoc, polar_conj_e0]

theorem DeltaR_term (M : Matrix (Fin 2) (Fin 2) (Fin 8 → R)) :
    polar (star (star (octConj (M 1 1)) (star (M 1 0) (octConj (M 0 0)))) (M 0 1)) e0 =
      polar (star (star (M 1 0) (octConj (M 0 0))) (M 0 1)) (M 1 1) := by
  rw [polar_e0_assoc, polar_conj_e0]

/-- (a1) V226 R4: `tau M = DeltaL M - DeltaR M` for every matrix. -/
theorem tau_eq_DeltaL_sub_DeltaR (M : Matrix (Fin 2) (Fin 2) (Fin 8 → R)) :
    tau M = DeltaL M - DeltaR M := by
  have hA : polar (assoc (M 1 0) (octConj (M 0 0)) (M 0 1)) (M 1 1) =
      polar (star (star (M 1 0) (octConj (M 0 0))) (M 0 1)) (M 1 1) -
        polar (star (M 1 0) (star (octConj (M 0 0)) (M 0 1))) (M 1 1) := by
    rw [assoc, polar_sub_left]
  have hB : polar (assoc (M 1 0) (octConj (M 0 0)) (M 0 1)) (M 1 1) =
      -polar (assoc (M 0 0) (M 0 1) (M 1 0)) (M 1 1) := by
    rw [assoc_conj_mid, polar_neg_left, assoc_cyclic (M 1 0) (M 0 0) (M 0 1)]
  have key := hB.symm.trans hA
  show -polar (assoc (M 0 0) (M 0 1) (M 1 0)) (M 1 1) = DeltaL M - DeltaR M
  rw [DeltaL, DeltaR, DeltaL_term, DeltaR_term, key]
  ring

/-! ## (a2) `DeltaR (PR w) = 1` -/

/-- `DeltaR M = N(α) N(δ) + N(β) N(γ) - B(γ ᾱ, δ β̄)`. -/
theorem DeltaR_alt (M : Matrix (Fin 2) (Fin 2) (Fin 8 → R)) :
    DeltaR M = normSq (M 0 0) * normSq (M 1 1) + normSq (M 0 1) * normSq (M 1 0) -
      polar (star (M 1 0) (octConj (M 0 0))) (star (M 1 1) (octConj (M 0 1))) := by
  have h : polar (star (star (octConj (M 1 1)) (star (M 1 0) (octConj (M 0 0)))) (M 0 1)) e0 =
      polar (star (M 1 0) (octConj (M 0 0))) (star (M 1 1) (octConj (M 0 1))) := by
    rw [polar_star_adjoint_right (star (octConj (M 1 1)) (star (M 1 0) (octConj (M 0 0))))
        (M 0 1) e0, star_e0_left,
      polar_star_adjoint (octConj (M 1 1)) (star (M 1 0) (octConj (M 0 0))) (octConj (M 0 1)),
      octConj_involutive]
  rw [DeltaR, h]

/-- The core of (a2): with `a b g d x` arbitrary,
`N(x a + g) N(b) + N(x b + d) N(a) - B(a conj(x a + g), b conj(x b + d))
  = N(a) N(d) + N(b) N(g) - B(g ā, d b̄)`. -/
theorem DeltaR_step_core (x a b g d : Fin 8 → R) :
    normSq (star x a + g) * normSq b + normSq (star x b + d) * normSq a -
        polar (star a (octConj (star x a + g))) (star b (octConj (star x b + d))) =
      normSq a * normSq d + normSq b * normSq g -
        polar (star g (octConj a)) (star d (octConj b)) := by
  have e1 : star a (octConj (star x a + g)) = normSq a • octConj x + star a (octConj g) := by
    rw [octConj_add, octConj_star, star_add_right, star_octConj_right]
  have e2 : star b (octConj (star x b + d)) = normSq b • octConj x + star b (octConj d) := by
    rw [octConj_add, octConj_star, star_add_right, star_octConj_right]
  have n1 : normSq (star x a + g) = normSq x * normSq a + normSq g + polar (star x a) g := by
    rw [polar, normSq_star]
    ring
  have n2 : normSq (star x b + d) = normSq x * normSq b + normSq d + polar (star x b) d := by
    rw [polar, normSq_star]
    ring
  have p1 : polar (star x a) g = polar (star g (octConj a)) x := by
    rw [polar_star_adjoint_right x a g, polar_comm]
  have p2 : polar (star x b) d = polar x (star d (octConj b)) :=
    polar_star_adjoint_right x b d
  have c1 : polar (octConj x) (star b (octConj d)) = polar x (star d (octConj b)) := by
    rw [← polar_octConj_both x (star d (octConj b)), octConj_star, octConj_involutive]
  have c2 : polar (star a (octConj g)) (octConj x) = polar (star g (octConj a)) x := by
    rw [← polar_octConj_both (star g (octConj a)) x, octConj_star, octConj_involutive]
  have c3 : polar (star a (octConj g)) (star b (octConj d)) =
      polar (star g (octConj a)) (star d (octConj b)) := by
    rw [← polar_octConj_both (star g (octConj a)) (star d (octConj b)), octConj_star,
      octConj_star, octConj_involutive, octConj_involutive]
  have c4 : polar (octConj x) (octConj x) = 2 * normSq x := by
    rw [polar_octConj_both, polar_self]
  have ex : polar (normSq a • octConj x + star a (octConj g))
      (normSq b • octConj x + star b (octConj d)) =
        normSq a * normSq b * (2 * normSq x) + normSq a * polar x (star d (octConj b)) +
          normSq b * polar (star g (octConj a)) x +
            polar (star g (octConj a)) (star d (octConj b)) := by
    rw [polar_add_left, polar_add_right, polar_add_right, polar_smul_left, polar_smul_left,
      polar_smul_right, polar_smul_right, c4, c1, c2, c3]
    ring
  rw [e1, e2, ex, n1, n2, p1, p2]
  ring

/-- (a2) One-step invariance: `DeltaR (A x M) = DeltaR M` for every `x` and `M`. -/
theorem DeltaR_mmul_A (x : Fin 8 → R) (M : Matrix (Fin 2) (Fin 2) (Fin 8 → R)) :
    DeltaR (mmul (A x) M) = DeltaR M := by
  rw [DeltaR_alt, DeltaR_alt, mmulA_00, mmulA_01, mmulA_10, mmulA_11]
  exact DeltaR_step_core x (M 0 0) (M 0 1) (M 1 0) (M 1 1)

/-- (a2) `DeltaR (A a) = 1`. -/
theorem DeltaR_A (x : Fin 8 → R) : DeltaR (A x) = 1 := by
  rw [DeltaR_alt, A_00, A_01, A_10, A_11, star_zero_left, polar_zero_right, normSq_zero',
    normSq_e0]
  ring

theorem DeltaR_idM : DeltaR (idM : Matrix (Fin 2) (Fin 2) (Fin 8 → R)) = 1 := by
  rw [DeltaR_alt, idM_00, idM_01, idM_10, idM_11, star_zero_left, polar_zero_left,
    normSq_zero', normSq_e0]
  ring

/-- (a2) V230 S1: `DeltaR (PR w) = 1` for every word. -/
theorem DeltaR_PR (w : List (Fin 8 → R)) : DeltaR (PR w) = 1 := by
  induction w with
  | nil => exact DeltaR_idM
  | cons a w ih => rw [PR_cons, DeltaR_mmul_A, ih]

theorem DeltaL_PR (w : List (Fin 8 → R)) : DeltaL (PR w) = tau (PR w) + 1 := by
  rw [tau_eq_DeltaL_sub_DeltaR, DeltaR_PR]
  ring

/-! ## (a3) The Schur identity -/

/-- (a3) V230 S2: `N(α) · DeltaL M = N(Zvec M)` for every matrix. -/
theorem schur (M : Matrix (Fin 2) (Fin 2) (Fin 8 → R)) :
    normSq (M 0 0) * DeltaL M = normSq (Zvec M) := by
  rw [DeltaL, DeltaL_term, Zvec, normSq_sub', normSq_smul, polar_smul_left, normSq_star,
    normSq_star, normSq_octConj, polar_comm (M 1 1)]
  ring

/-! ## (c) Conjugate transpose and the `J`-transport -/

theorem ct_mmul (M P : Matrix (Fin 2) (Fin 2) (Fin 8 → R)) :
    ct (mmul M P) = mmul (ct P) (ct M) := by
  ext i j : 2
  simp only [ct_apply, mmul_apply, octConj_add, octConj_star]

theorem ct_A (x : Fin 8 → R) : ct (A x) = A (octConj x) := by
  ext i j : 2
  fin_cases i <;> fin_cases j <;> simp [ct, A, octConj_e0, octConj_zero]

theorem ct_idM : ct (idM : Matrix (Fin 2) (Fin 2) (Fin 8 → R)) = idM := by
  ext i j : 2
  fin_cases i <;> fin_cases j <;> simp [ct, idM, octConj_e0, octConj_zero]

theorem J_nil : J ([] : List (Fin 8 → R)) = [] := rfl

theorem J_append_singleton (w : List (Fin 8 → R)) (a : Fin 8 → R) :
    J (w ++ [a]) = octConj a :: J w := by
  simp [J]

/-- (c) `PL w = ct (PR (J w))`. -/
theorem PL_eq_ct_PR_J (w : List (Fin 8 → R)) : PL w = ct (PR (J w)) := by
  induction w using List.reverseRecOn with
  | nil => exact ct_idM.symm
  | append_singleton w a ih =>
    rw [PL_append_singleton, J_append_singleton, PR_cons, ct_mmul, ct_A, octConj_involutive, ih]

theorem PL_00 (w : List (Fin 8 → R)) : PL w 0 0 = octConj (PR (J w) 0 0) := by
  rw [PL_eq_ct_PR_J]
  rfl

theorem normSq_PL_00 (w : List (Fin 8 → R)) : normSq (PL w 0 0) = normSq (PR (J w) 0 0) := by
  rw [PL_00, normSq_octConj]

theorem tau_ct (M : Matrix (Fin 2) (Fin 2) (Fin 8 → R)) : tau (ct M) = -tau M := by
  have h : assoc (octConj (M 0 0)) (octConj (M 1 0)) (octConj (M 0 1)) =
      -octConj (assoc (M 0 0) (M 0 1) (M 1 0)) := by
    rw [assoc_cyclic (M 0 0) (M 0 1) (M 1 0), octConj_assoc, neg_neg]
  show -polar (assoc (ct M 0 0) (ct M 0 1) (ct M 1 0)) (ct M 1 1) =
    -(-polar (assoc (M 0 0) (M 0 1) (M 1 0)) (M 1 1))
  rw [ct_apply, ct_apply, ct_apply, ct_apply, h, polar_neg_left, polar_octConj_both]

/-- (c) `tau (PL w) = -tau (PR (J w))`. -/
theorem tau_PL (w : List (Fin 8 → R)) : tau (PL w) = -tau (PR (J w)) := by
  rw [PL_eq_ct_PR_J, tau_ct]

end Ring

/-! ## (a4) Real consequences -/

section Real

theorem one_add_tau_PR (w : List VecR) (h : PR w 0 0 ≠ 0) :
    1 + tau (PR w) = normSq (Zvec (PR w)) / normSq (PR w 0 0) := by
  have hpos := normSq_pos _ h
  rw [eq_div_iff hpos.ne', ← schur, DeltaL_PR]
  ring

/-- (a4) The universal carry bound: `α (PR w) ≠ 0 → -1 ≤ tau (PR w)`. -/
theorem tau_PR_ge_neg_one (w : List VecR) (h : PR w 0 0 ≠ 0) : -1 ≤ tau (PR w) := by
  have hpos := normSq_pos _ h
  have hs := schur (PR w)
  have hnn := normSq_nonneg (Zvec (PR w))
  rw [DeltaL_PR] at hs
  have h0 : 0 ≤ tau (PR w) + 1 := by
    by_contra hc
    push_neg at hc
    have := mul_neg_of_pos_of_neg hpos hc
    linarith
  linarith

/-- (a4) Equality case: `tau (PR w) = -1 ↔ Zvec (PR w) = 0` when `α (PR w) ≠ 0`. -/
theorem tau_PR_eq_neg_one_iff (w : List VecR) (h : PR w 0 0 ≠ 0) :
    tau (PR w) = -1 ↔ Zvec (PR w) = 0 := by
  have hpos := normSq_pos _ h
  have hs := schur (PR w)
  rw [DeltaL_PR] at hs
  constructor
  · intro ht
    rw [← normSq_eq_zero_iff, ← hs, ht]
    ring
  · intro hz
    rw [hz, normSq_zero'] at hs
    rcases mul_eq_zero.mp hs with h3 | h3
    · exact absurd h3 hpos.ne'
    · linarith

theorem octConj_ne_zero {x : VecR} (h : octConj x ≠ 0) : x ≠ 0 := by
  rintro rfl
  exact h octConj_zero

/-- (c) The left-nested bound: `α (PL w) ≠ 0 → tau (PL w) ≤ 1`. -/
theorem tau_PL_le_one (w : List VecR) (h : PL w 0 0 ≠ 0) : tau (PL w) ≤ 1 := by
  rw [PL_00] at h
  have h1 := tau_PR_ge_neg_one (J w) (octConj_ne_zero h)
  rw [tau_PL]
  linarith

/-- (c) Equality case of the left-nested bound. -/
theorem tau_PL_eq_one_iff (w : List VecR) (h : PL w 0 0 ≠ 0) :
    tau (PL w) = 1 ↔ Zvec (PR (J w)) = 0 := by
  rw [PL_00] at h
  rw [← tau_PR_eq_neg_one_iff (J w) (octConj_ne_zero h), tau_PL]
  constructor <;> intro h' <;> linarith

end Real

/-! ## (a4) Original octavians: integrality -/

section Octavian

/-- The original physical octavian with lattice coefficients `c`. -/
noncomputable def phys (c : VecZ) : VecR := physicalVec (latticeVec c)

/-- A coefficient matrix mapped to physical octavians. -/
noncomputable def physM (M : Matrix (Fin 2) (Fin 2) VecZ) : Matrix (Fin 2) (Fin 2) VecR :=
  Matrix.of fun i j => phys (M i j)

/-- The matrix product on coefficients, built with the original `latticeProduct`. -/
def mmulC (M P : Matrix (Fin 2) (Fin 2) VecZ) : Matrix (Fin 2) (Fin 2) VecZ :=
  Matrix.of fun i j => latticeProduct (M i 0) (P 0 j) + latticeProduct (M i 1) (P 1 j)

/-- Coefficients of the digit matrix (`oneC` the coefficients of `e0`). -/
def AC (c : VecZ) : Matrix (Fin 2) (Fin 2) VecZ := !![c, oneC; oneC, 0]

def idC : Matrix (Fin 2) (Fin 2) VecZ := !![oneC, 0; 0, oneC]

/-- Coefficient form of the right-nested product. -/
def PRC : List VecZ → Matrix (Fin 2) (Fin 2) VecZ
  | [] => idC
  | c :: w => mmulC (AC c) (PRC w)

/-- The integer carry of a coefficient matrix. -/
def tauC (M : Matrix (Fin 2) (Fin 2) VecZ) : ℤ :=
  -polarC (assocC (M 0 0) (M 0 1) (M 1 0)) (M 1 1)

theorem phys_zero : phys 0 = 0 := by
  funext i
  simp [phys, physicalVec, castZ, latticeVec]

theorem phys_add (c d : VecZ) : phys (c + d) = phys c + phys d := by
  rw [phys, latticeVec_add, physicalVec_add]
  rfl

theorem phys_sub (c d : VecZ) : phys (c - d) = phys c - phys d := by
  rw [phys, latticeVec_sub, physicalVec_sub]
  rfl

theorem phys_zsmul (n : ℤ) (c : VecZ) : phys (n • c) = (n : ℝ) • phys c := by
  funext i
  simp only [phys, physicalVec, castZ, latticeVec_apply, Pi.smul_apply, smul_eq_mul]
  push_cast
  ring

theorem phys_mul (c d : VecZ) : star (phys c) (phys d) = phys (latticeProduct c d) :=
  physical_latticeProduct c d

theorem phys_oneC' : phys oneC = e0 := phys_oneC

theorem phys_eq_zero_iff (c : VecZ) : phys c = 0 ↔ c = 0 := by
  constructor
  · intro h
    apply phys_injective
    have h0 : physicalVec (latticeVec (0 : VecZ)) = 0 := phys_zero
    exact h.trans h0.symm
  · rintro rfl
    exact phys_zero

theorem physM_apply (M : Matrix (Fin 2) (Fin 2) VecZ) (i j : Fin 2) :
    physM M i j = phys (M i j) := rfl

theorem mmul_physM (M P : Matrix (Fin 2) (Fin 2) VecZ) :
    mmul (physM M) (physM P) = physM (mmulC M P) := by
  ext i j : 2
  rw [mmul_apply, physM_apply, physM_apply, physM_apply, physM_apply, phys_mul, phys_mul,
    physM_apply, ← phys_add]
  rfl

theorem A_physM (c : VecZ) : A (phys c) = physM (AC c) := by
  ext i j : 2
  fin_cases i <;> fin_cases j <;> simp [A, AC, physM, phys_oneC', phys_zero]

theorem idM_physM : (idM : Matrix (Fin 2) (Fin 2) VecR) = physM idC := by
  ext i j : 2
  fin_cases i <;> fin_cases j <;> simp [idM, idC, physM, phys_oneC', phys_zero]

/-- The physical right-nested product of original octavians is the image of `PRC`. -/
theorem PR_map (cs : List VecZ) : PR (cs.map phys) = physM (PRC cs) := by
  induction cs with
  | nil => exact idM_physM
  | cons c cs ih => rw [List.map_cons, PR_cons, ih, A_physM, mmul_physM]; rfl

theorem tau_physM (M : Matrix (Fin 2) (Fin 2) VecZ) : tau (physM M) = (tauC M : ℝ) := by
  show -polar (assoc (phys (M 0 0)) (phys (M 0 1)) (phys (M 1 0))) (phys (M 1 1)) = _
  simp only [phys]
  rw [assoc_phys, polar_phys, tauC, Int.cast_neg]

/-- (a4) On original octavian digits the carry is the integer `tauC (PRC cs)`. -/
theorem tau_octavian (cs : List VecZ) : tau (PR (cs.map phys)) = (tauC (PRC cs) : ℝ) := by
  rw [PR_map, tau_physM]

theorem PR_map_00_ne_zero {cs : List VecZ} (h : PRC cs 0 0 ≠ 0) : PR (cs.map phys) 0 0 ≠ 0 := by
  rw [PR_map, physM_apply, Ne, phys_eq_zero_iff]
  exact h

/-- (a4) Integer form of the carry bound on original octavians. -/
theorem tauC_ge_neg_one (cs : List VecZ) (h : PRC cs 0 0 ≠ 0) : -1 ≤ tauC (PRC cs) := by
  have h1 := tau_PR_ge_neg_one _ (PR_map_00_ne_zero h)
  rw [tau_octavian] at h1
  exact_mod_cast h1

theorem tauC_eq_neg_one_iff (cs : List VecZ) (h : PRC cs 0 0 ≠ 0) :
    tauC (PRC cs) = -1 ↔ Zvec (PR (cs.map phys)) = 0 := by
  rw [← tau_PR_eq_neg_one_iff _ (PR_map_00_ne_zero h), tau_octavian]
  constructor
  · intro h'
    rw [h']
    push_cast
    rfl
  · intro h'
    exact_mod_cast h'

/-! ### Kernel-evaluable form of `latticeProduct` -/

/-- `latticeProduct` with the sums written as `Generations.sum8`. -/
def lp8 (c d : VecZ) : VecZ :=
  fun a => Generations.sum8 fun i => Generations.sum8 fun j => c i * d j * Generations.octC i j a

theorem latticeProduct_eq_lp8 (c d : VecZ) : latticeProduct c d = lp8 c d := by
  funext a
  simp only [latticeProduct, lp8, Generations.sum8, Fin.sum_univ_eight]

def mmulC8 (M P : Matrix (Fin 2) (Fin 2) VecZ) : Matrix (Fin 2) (Fin 2) VecZ :=
  Matrix.of fun i j => lp8 (M i 0) (P 0 j) + lp8 (M i 1) (P 1 j)

theorem mmulC_eq (M P : Matrix (Fin 2) (Fin 2) VecZ) : mmulC M P = mmulC8 M P := by
  simp only [mmulC, mmulC8, latticeProduct_eq_lp8]

theorem mat_ext_of_forall {M P : Matrix (Fin 2) (Fin 2) VecZ} (h : ∀ i j k, M i j k = P i j k) :
    M = P :=
  Matrix.ext fun i j => funext fun k => h i j k

theorem lp_of_forall {c d e : VecZ} (h : ∀ k, lp8 c d k = e k) : latticeProduct c d = e := by
  rw [latticeProduct_eq_lp8]
  funext k
  exact h k

/-! ## (b) The tie-free witness `w114` (V230 S4/S8 record `tiefree`, `a = 114`) -/

def d114a : VecZ := ![-2, -2, -1, 0, 0, -1, 0, -1]
def d114b : VecZ := ![2, 2, 1, -1, -1, 5, 2, 3]
def d114c : VecZ := ![-2, 1, 0, 0, 0, -1, 1, -1]
def d114d : VecZ := ![1, 0, -1, -8, 1, 31, 20, 19]

/-- The four digits of `w114` in lattice coordinates (outermost first). -/
def w114C : List VecZ := [d114a, d114b, d114c, d114d]

/-- The physical word `w114`. -/
noncomputable def w114 : List VecR := w114C.map phys

def S114_1 : Matrix (Fin 2) (Fin 2) VecZ := !![d114d, oneC; oneC, 0]
def S114_2 : Matrix (Fin 2) (Fin 2) VecZ :=
  !![![2, -2, -4, -8, 2, 31, 19, 17], d114c; d114d, oneC]
def S114_3 : Matrix (Fin 2) (Fin 2) VecZ :=
  !![![10, 5, -5, -26, 1, 106, 62, 62], ![0, -2, 0, 9, -1, -38, -24, -23];
    ![2, -2, -4, -8, 2, 31, 19, 17], d114c]

def al114 : VecZ := ![-4, -17, -15, -34, 7, 129, 81, 73]
def be114 : VecZ := ![-6, 4, -9, -47, 4, 191, 123, 112]
def ga114 : VecZ := ![10, 5, -5, -26, 1, 106, 62, 62]
def de114 : VecZ := ![0, -2, 0, 9, -1, -38, -24, -23]

/-- The recorded `P_R` of `w114` (lattice coordinates). -/
def S114 : Matrix (Fin 2) (Fin 2) VecZ := !![al114, be114; ga114, de114]

theorem step114_1 : mmulC (AC d114d) idC = S114_1 := by
  rw [mmulC_eq]
  apply mat_ext_of_forall
  decide +kernel

theorem step114_2 : mmulC (AC d114c) S114_1 = S114_2 := by
  rw [mmulC_eq]
  apply mat_ext_of_forall
  decide +kernel

theorem step114_3 : mmulC (AC d114b) S114_2 = S114_3 := by
  rw [mmulC_eq]
  apply mat_ext_of_forall
  decide +kernel

theorem step114_4 : mmulC (AC d114a) S114_3 = S114 := by
  rw [mmulC_eq]
  apply mat_ext_of_forall
  decide +kernel

theorem PRC_w114 : PRC w114C = S114 := by
  show mmulC (AC d114a) (mmulC (AC d114b) (mmulC (AC d114c) (mmulC (AC d114d) idC))) = S114
  rw [step114_1, step114_2, step114_3, step114_4]

theorem PR_w114 : PR w114 = physM S114 := by
  rw [w114, PR_map, PRC_w114]

theorem ab114 : latticeProduct al114 be114 = ![12, 38, 114, 338, -34, -1328, -834, -760] :=
  lp_of_forall (by decide +kernel)

theorem abg114 : latticeProduct ![12, 38, 114, 338, -34, -1328, -834, -760] ga114 =
    ![180, 176, 872, 3246, -346, -12944, -8180, -7502] :=
  lp_of_forall (by decide +kernel)

theorem bg114 : latticeProduct be114 ga114 = ![-45, 19, -8, -102, 10, 425, 290, 254] :=
  lp_of_forall (by decide +kernel)

theorem a_bg114 : latticeProduct al114 ![-45, 19, -8, -102, 10, 425, 290, 254] =
    ![180, 177, 888, 3309, -357, -13188, -8334, -7647] :=
  lp_of_forall (by decide +kernel)

theorem tauC_S114 : tauC S114 = -1 := by
  show -polarC (assocC al114 be114 ga114) de114 = -1
  rw [assocC, ab114, abg114, bg114, a_bg114]
  decide +kernel

/-- (b) The witness: `tau (PR w114) = -1`. -/
theorem tau_w114 : tau (PR w114) = -1 := by
  rw [w114, tau_octavian, PRC_w114, tauC_S114]
  norm_num

theorem normSq_al_w114 : normSq (PR w114 0 0) = 114 := by
  rw [PR_w114, physM_apply]
  show normSq (physicalVec (latticeVec al114)) = 114
  rw [latticeN_eval]
  have h : latticeN al114 = 114 := by decide +kernel
  rw [h]
  norm_num

theorem al_w114_ne_zero : PR w114 0 0 ≠ 0 := by
  intro h
  have h1 := normSq_al_w114
  rw [h, normSq_zero'] at h1
  norm_num at h1

theorem Zvec_w114 : Zvec (PR w114) = 0 :=
  (tau_PR_eq_neg_one_iff w114 al_w114_ne_zero).1 tau_w114

theorem DeltaL_w114 : DeltaL (PR w114) = 0 := by
  rw [DeltaL_PR, tau_w114]
  norm_num

theorem DeltaR_w114 : DeltaR (PR w114) = 1 := DeltaR_PR w114

/-- Sharpness of `tau_PR_ge_neg_one` on an original-octavian word. -/
theorem carry_bound_sharp : ∃ w : List VecR, PR w 0 0 ≠ 0 ∧ tau (PR w) = -1 :=
  ⟨w114, al_w114_ne_zero, tau_w114⟩

/-! ### The lexmin witness `w64` -/

def d64a : VecZ := ![-2, 1, 0, -2, -1, 10, 6, 6]
def d64b : VecZ := ![-1, 4, -3, -18, 1, 74, 47, 43]
def d64c : VecZ := ![2, 0, 1, 3, -1, -12, -8, -7]
def d64d : VecZ := ![1, -2, -1, -2, 0, 7, 4, 4]

def w64C : List VecZ := [d64a, d64b, d64c, d64d]

noncomputable def w64 : List VecR := w64C.map phys

def S64_1 : Matrix (Fin 2) (Fin 2) VecZ := !![d64d, oneC; oneC, 0]
def S64_2 : Matrix (Fin 2) (Fin 2) VecZ :=
  !![![2, -3, 0, 3, -1, -12, -9, -7], d64c; d64d, oneC]
def S64_3 : Matrix (Fin 2) (Fin 2) VecZ :=
  !![![2, 2, -4, -14, 3, 59, 35, 33], ![0, 2, -5, -23, 3, 94, 59, 55];
    ![2, -3, 0, 3, -1, -12, -9, -7], d64c]

def al64 : VecZ := ![3, 1, -5, -35, 1, 140, 88, 86]
def be64 : VecZ := ![2, -2, 3, 7, -2, -33, -19, -17]
def ga64 : VecZ := ![2, 2, -4, -14, 3, 59, 35, 33]
def de64 : VecZ := ![0, 2, -5, -23, 3, 94, 59, 55]

def S64 : Matrix (Fin 2) (Fin 2) VecZ := !![al64, be64; ga64, de64]

theorem step64_1 : mmulC (AC d64d) idC = S64_1 := by
  rw [mmulC_eq]
  apply mat_ext_of_forall
  decide +kernel

theorem step64_2 : mmulC (AC d64c) S64_1 = S64_2 := by
  rw [mmulC_eq]
  apply mat_ext_of_forall
  decide +kernel

theorem step64_3 : mmulC (AC d64b) S64_2 = S64_3 := by
  rw [mmulC_eq]
  apply mat_ext_of_forall
  decide +kernel

theorem step64_4 : mmulC (AC d64a) S64_3 = S64 := by
  rw [mmulC_eq]
  apply mat_ext_of_forall
  decide +kernel

theorem PRC_w64 : PRC w64C = S64 := by
  show mmulC (AC d64a) (mmulC (AC d64b) (mmulC (AC d64c) (mmulC (AC d64d) idC))) = S64
  rw [step64_1, step64_2, step64_3, step64_4]

theorem ab64 : latticeProduct al64 be64 = ![-50, -10, 41, 161, -38, -631, -389, -363] :=
  lp_of_forall (by decide +kernel)

theorem abg64 : latticeProduct ![-50, -10, 41, 161, -38, -631, -389, -363] ga64 =
    ![120, -1, -8, -291, -46, 1156, 683, 757] :=
  lp_of_forall (by decide +kernel)

theorem bg64 : latticeProduct be64 ga64 = ![40, -3, 8, 39, -2, -164, -119, -97] :=
  lp_of_forall (by decide +kernel)

theorem a_bg64 : latticeProduct al64 ![40, -3, 8, 39, -2, -164, -119, -97] =
    ![120, -20, -12, -284, -42, 1122, 662, 738] :=
  lp_of_forall (by decide +kernel)

theorem tauC_S64 : tauC S64 = -1 := by
  show -polarC (assocC al64 be64 ga64) de64 = -1
  rw [assocC, ab64, abg64, bg64, a_bg64]
  decide +kernel

/-- (b) The lexmin record: `tau (PR w64) = -1`. -/
theorem tau_w64 : tau (PR w64) = -1 := by
  rw [w64, tau_octavian, PRC_w64, tauC_S64]
  norm_num

/-! ### The Gauss-map chain of `w114` and the strict root inequalities -/

/-- The octavian inverse `x⁻¹ = N(x)⁻¹ x̄`. -/
noncomputable def octInv (x : VecR) : VecR := (normSq x)⁻¹ • octConj x

/-- The Gauss-map chain `x₀, x₁ = x₀⁻¹ - a₁, …, x_m = x_{m-1}⁻¹ - a_m`
(V227 `l3core.py`; digits `a₁` outermost). -/
noncomputable def gaussChain : VecR → List VecR → List VecR
  | x, [] => [x]
  | x, a :: w => x :: gaussChain (octInv x - a) w

/-- A rational node `W / q` with integral lattice coefficients `W`. -/
noncomputable def node (W : VecZ) (q : ℤ) : VecR := (1 / (q : ℝ)) • phys W

theorem normSq_node (W : VecZ) (q : ℤ) : normSq (node W q) = (latticeN W : ℝ) / (q : ℝ) ^ 2 := by
  rw [node, normSq_smul, phys, latticeN_eval]
  ring

/-- One step of the chain in integer form: if `N(W) = q q'` and `W̄ - q' c = W'`, then
`(W/q)⁻¹ - c = W'/q'`. -/
theorem chain_step (W W' c : VecZ) (q q' : ℤ) (hq : q ≠ 0) (hq' : q' ≠ 0)
    (hN : latticeN W = q * q') (hW : conjCoefficients W - q' • c = W') :
    octInv (node W q) - phys c = node W' q' := by
  have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast hq
  have hqR' : (q' : ℝ) ≠ 0 := by exact_mod_cast hq'
  have hn : normSq (node W q) = (q' : ℝ) / q := by
    rw [normSq_node, hN]
    push_cast
    field_simp
  have hc : octConj (phys W) = phys (conjCoefficients W) := octConj_phys W
  have e1 : ((q' : ℝ) / q)⁻¹ * (1 / q) = 1 / q' := by
    field_simp
  have e2 : (1 / (q' : ℝ)) * q' = 1 := by
    field_simp
  rw [octInv, hn, node, octConj_smul, hc, smul_smul, e1, node, ← hW, phys_sub, phys_zsmul,
    smul_sub, smul_smul, e2, one_smul]

theorem node_zero (q : ℤ) : node 0 q = 0 := by
  rw [node, phys_zero, smul_zero]

theorem polar_node (W u : VecZ) (q : ℤ) :
    polar (node W q) (phys u) = (polarC W u : ℝ) / q := by
  rw [node, polar_smul_left, phys, phys, polar_phys]
  ring

/-- Integer root inequalities `B(W, u) < q` give the strict real ones `B(W/q, u) < 1`. -/
theorem node_strict (W : VecZ) (q : ℤ) (hq : 0 < q) (h : ∀ u ∈ unitList, polarC W u < q) :
    ∀ u ∈ unitList, polar (node W q) (phys u) < 1 := by
  intro u hu
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  rw [polar_node, div_lt_one hqR]
  exact_mod_cast h u hu

theorem node_ne_zero (W : VecZ) (q : ℤ) (hq : q ≠ 0) (hW : latticeN W ≠ 0) : node W q ≠ 0 := by
  intro h
  have h1 := normSq_node W q
  rw [h, normSq_zero'] at h1
  have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast hq
  have hWR : (latticeN W : ℝ) ≠ 0 := by exact_mod_cast hW
  have : (latticeN W : ℝ) / (q : ℝ) ^ 2 ≠ 0 := div_ne_zero hWR (pow_ne_zero 2 hqR)
  exact this h1.symm

/-- The cusp numerator `λ` of `w114` (V230 record `cusp_lam`), `x₀ = λ / 114`. -/
def lam114 : VecZ := ![-57, 98, 50, -21, -12, 138, 126, 100]
def W114_1 : VecZ := ![19, -22, -12, 21, 12, -100, -69, -62]
def W114_2 : VecZ := ![-7, -4, -1, -8, 1, 35, 24, 23]
def W114_3 : VecZ := ![1, 0, 1, 8, -1, -31, -21, -19]

/-- The cusp point `x₀ = λ / 114`. -/
noncomputable def x0_114 : VecR := node lam114 114

/-- The four nonzero nodes `x₀, x₁, x₂, x₃` of the chain of `w114`. -/
noncomputable def nodes114 : List VecR :=
  [node lam114 114, node W114_1 38, node W114_2 13, node W114_3 4]

theorem cert114_N0 : latticeN lam114 = 114 * 38 := by decide +kernel
theorem cert114_N1 : latticeN W114_1 = 38 * 13 := by decide +kernel
theorem cert114_N2 : latticeN W114_2 = 13 * 4 := by decide +kernel
theorem cert114_N3 : latticeN W114_3 = 4 * 1 := by decide +kernel

theorem cert114_W1 : conjCoefficients lam114 - (38 : ℤ) • d114a = W114_1 :=
  funext (by decide +kernel)
theorem cert114_W2 : conjCoefficients W114_1 - (13 : ℤ) • d114b = W114_2 :=
  funext (by decide +kernel)
theorem cert114_W3 : conjCoefficients W114_2 - (4 : ℤ) • d114c = W114_3 :=
  funext (by decide +kernel)
theorem cert114_W4 : conjCoefficients W114_3 - (1 : ℤ) • d114d = 0 :=
  funext (by decide +kernel)

/-- Integer strict root inequalities `B(W_k, u) < q_k` at the four nonzero nodes. -/
theorem root114_0 : ∀ u ∈ unitList, polarC lam114 u < 114 := by decide +kernel
theorem root114_1 : ∀ u ∈ unitList, polarC W114_1 u < 38 := by decide +kernel
theorem root114_2 : ∀ u ∈ unitList, polarC W114_2 u < 13 := by decide +kernel
theorem root114_3 : ∀ u ∈ unitList, polarC W114_3 u < 4 := by decide +kernel

theorem gaussChain_w114 : gaussChain x0_114 w114 = nodes114 ++ [0] := by
  simp only [x0_114, w114, w114C, nodes114, List.map_cons, List.map_nil, gaussChain,
    List.cons_append, List.nil_append]
  rw [chain_step lam114 W114_1 d114a 114 38 (by norm_num) (by norm_num) cert114_N0 cert114_W1,
    chain_step W114_1 W114_2 d114b 38 13 (by norm_num) (by norm_num) cert114_N1 cert114_W2,
    chain_step W114_2 W114_3 d114c 13 4 (by norm_num) (by norm_num) cert114_N2 cert114_W3,
    chain_step W114_3 0 d114d 4 1 (by norm_num) (by norm_num) cert114_N3 cert114_W4, node_zero]

/-- (b) Strict root-inequality witness: the Gauss-map chain of `w114` from the cusp
point `x₀ = λ/114` ends at `0`, and each of its four nonzero nodes satisfies the 240
strict root inequalities `B(x_k, u) < 1` for `u ∈ unitList`. -/
theorem w114_strict_root_witness :
    gaussChain x0_114 w114 = nodes114 ++ [0] ∧
      ∀ x ∈ nodes114, x ≠ 0 ∧ ∀ u ∈ unitList, polar x (phys u) < 1 := by
  refine ⟨gaussChain_w114, ?_⟩
  intro x hx
  simp only [nodes114, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact ⟨node_ne_zero _ _ (by norm_num) (by rw [cert114_N0]; norm_num),
      node_strict _ _ (by norm_num) root114_0⟩
  · exact ⟨node_ne_zero _ _ (by norm_num) (by rw [cert114_N1]; norm_num),
      node_strict _ _ (by norm_num) root114_1⟩
  · exact ⟨node_ne_zero _ _ (by norm_num) (by rw [cert114_N2]; norm_num),
      node_strict _ _ (by norm_num) root114_2⟩
  · exact ⟨node_ne_zero _ _ (by norm_num) (by rw [cert114_N3]; norm_num),
      node_strict _ _ (by norm_num) root114_3⟩

theorem lam114_eq : latticeProduct ga114 (conjCoefficients al114) = lam114 :=
  lp_of_forall (by decide +kernel)

/-- The cusp point of the chain is `x₀ = γ α⁻¹` for `PR w114 = [[α, β], [γ, δ]]`. -/
theorem x0_w114 : x0_114 = star (PR w114 1 0) (octInv (PR w114 0 0)) := by
  have hN := normSq_al_w114
  rw [PR_w114, physM_apply] at hN
  rw [PR_w114, physM_apply, physM_apply, octInv, hN]
  show node lam114 114 = star (phys ga114) ((114 : ℝ)⁻¹ • octConj (phys al114))
  have hc : octConj (phys al114) = phys (conjCoefficients al114) := octConj_phys al114
  rw [hc, star_smul_right, phys_mul, lam114_eq, node]
  norm_num

end Octavian

end DesertOctavian.V232
