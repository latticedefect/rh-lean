-- MOVED from intake/raw/plans_2026-11-16/hopf_e8/HopfE8.lean@b75b7a677 (whole file, raw).
-- rh-lean's own (2026-11-16). Tom: "ricci flow acting on the spectral gemoetry, pointlcliare and hopf filbratltion on fiber
-- bundles being the prime at d4 s3 and d8 s7", "Yes, test it". The discrete quaternionic Hopf fibration `S³ → S⁷ → S⁴` on
-- the 240 roots of `E₈`, with `E₈` built from two Hurwitz quaternions glued modulo the prime over 2.
-- Compile: `lake env lean intake/raw/plans_2026-11-16/hopf_e8/HopfE8.lean`. Intake only: not built, not in the DAG.
import Vendor.Nov02.E8Hodge
import Mathlib.Algebra.Quaternion

set_option autoImplicit false

namespace RH.HopfE8

open Matrix CartanMatrix
open scoped Quaternion

/-! ## Hurwitz quaternions in doubled coordinates

A quaternion `q = (q₀ + q₁ i + q₂ j + q₃ k)` is recorded by `2q ∈ ℤ⁴`; it is a Hurwitz quaternion exactly when the four
integers have one parity. -/

/-- The Hamilton product of two integer 4-tuples `(re, i, j, k)`. -/
def ham (x y : Fin 4 → ℤ) : Fin 4 → ℤ :=
  ![x 0 * y 0 - x 1 * y 1 - x 2 * y 2 - x 3 * y 3,
    x 0 * y 1 + x 1 * y 0 + x 2 * y 3 - x 3 * y 2,
    x 0 * y 2 - x 1 * y 3 + x 2 * y 0 + x 3 * y 1,
    x 0 * y 3 + x 1 * y 2 - x 2 * y 1 + x 3 * y 0]

/-- The product in doubled coordinates: from `2p` and `2q`, the coordinates `(2p)(2q)/2 = 2pq`. -/
def hmul (x y : Fin 4 → ℤ) : Fin 4 → ℤ := fun i => ham x y i / 2

/-- The quaternion conjugate, coordinatewise. -/
def conj4 (x : Fin 4 → ℤ) : Fin 4 → ℤ := ![x 0, -x 1, -x 2, -x 3]

/-- `nrm (2q) = 4 N(q)`, `N` the reduced norm. -/
def nrm (x : Fin 4 → ℤ) : ℤ := x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2

/-- Doubled coordinates of a Hurwitz quaternion: four integers of one parity. -/
def IsHur (x : Fin 4 → ℤ) : Prop := (x 0 - x 1) % 2 = 0 ∧ (x 0 - x 2) % 2 = 0 ∧ (x 0 - x 3) % 2 = 0

instance : DecidablePred IsHur := fun x => by unfold IsHur; infer_instance

/-- The rational quaternion with doubled coordinates `x`. -/
def toQuat (x : Fin 4 → ℤ) : ℍ[ℚ] := ⟨(x 0 : ℚ) / 2, (x 1 : ℚ) / 2, (x 2 : ℚ) / 2, (x 3 : ℚ) / 2⟩

theorem toQuat_injective : Function.Injective toQuat := by
  intro x y h
  have h0 := congrArg QuaternionAlgebra.re h
  have h1 := congrArg QuaternionAlgebra.imI h
  have h2 := congrArg QuaternionAlgebra.imJ h
  have h3 := congrArg QuaternionAlgebra.imK h
  simp only [toQuat] at h0 h1 h2 h3
  funext i
  fin_cases i <;> simp <;> [skip; skip; skip; skip] <;>
    first
    | exact_mod_cast (div_left_inj' (two_ne_zero : (2 : ℚ) ≠ 0)).mp h0
    | exact_mod_cast (div_left_inj' (two_ne_zero : (2 : ℚ) ≠ 0)).mp h1
    | exact_mod_cast (div_left_inj' (two_ne_zero : (2 : ℚ) ≠ 0)).mp h2
    | exact_mod_cast (div_left_inj' (two_ne_zero : (2 : ℚ) ≠ 0)).mp h3

/-- Two Hurwitz quaternions have a Hamilton product (in doubled coordinates) with even entries, so `hmul` divides
exactly. -/
theorem ham_even {x y : Fin 4 → ℤ} (hx : IsHur x) (hy : IsHur y) (i : Fin 4) : 2 ∣ ham x y i := by
  obtain ⟨hx1, hx2, hx3⟩ := hx
  obtain ⟨hy1, hy2, hy3⟩ := hy
  obtain ⟨a1, ha1⟩ := Int.dvd_of_emod_eq_zero hx1
  obtain ⟨a2, ha2⟩ := Int.dvd_of_emod_eq_zero hx2
  obtain ⟨a3, ha3⟩ := Int.dvd_of_emod_eq_zero hx3
  obtain ⟨b1, hb1⟩ := Int.dvd_of_emod_eq_zero hy1
  obtain ⟨b2, hb2⟩ := Int.dvd_of_emod_eq_zero hy2
  obtain ⟨b3, hb3⟩ := Int.dvd_of_emod_eq_zero hy3
  have e1 : x 1 = x 0 - 2 * a1 := by linarith
  have e2 : x 2 = x 0 - 2 * a2 := by linarith
  have e3 : x 3 = x 0 - 2 * a3 := by linarith
  have f1 : y 1 = y 0 - 2 * b1 := by linarith
  have f2 : y 2 = y 0 - 2 * b2 := by linarith
  have f3 : y 3 = y 0 - 2 * b3 := by linarith
  fin_cases i <;> simp only [ham, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val] <;>
    rw [e1, e2, e3, f1, f2, f3]
  · exact ⟨-2 * a1 * b1 + a1 * y 0 - 2 * a2 * b2 + a2 * y 0 - 2 * a3 * b3 + a3 * y 0 + b1 * x 0 + b2 * x 0 +
      b3 * x 0 - x 0 * y 0, by ring⟩
  · exact ⟨-a1 * y 0 + 2 * a2 * b3 - a2 * y 0 - 2 * a3 * b2 + a3 * y 0 - b1 * x 0 + b2 * x 0 - b3 * x 0 +
      x 0 * y 0, by ring⟩
  · exact ⟨-2 * a1 * b3 + a1 * y 0 - a2 * y 0 + 2 * a3 * b1 - a3 * y 0 - b1 * x 0 - b2 * x 0 + b3 * x 0 +
      x 0 * y 0, by ring⟩
  · exact ⟨2 * a1 * b2 - a1 * y 0 - 2 * a2 * b1 + a2 * y 0 - a3 * y 0 + b1 * x 0 - b2 * x 0 - b3 * x 0 +
      x 0 * y 0, by ring⟩

/-- **`hmul` is quaternion multiplication.** For Hurwitz `x`, `y` (doubled coordinates), the quaternion of `hmul x y` is
the product of the quaternions of `x` and `y` in `ℍ[ℚ]`. So the right action below is the right multiplication of `ℍ`. -/
theorem toQuat_hmul {x y : Fin 4 → ℤ} (hx : IsHur x) (hy : IsHur y) :
    toQuat (hmul x y) = toQuat x * toQuat y := by
  have h := ham_even hx hy
  have c : ∀ i, ((hmul x y i : ℤ) : ℚ) = (ham x y i : ℚ) / 2 := fun i => by
    simp only [hmul]; rw [Int.cast_div (h i) (by norm_num)]; norm_num
  ext
  · rw [Quaternion.re_mul]; simp only [toQuat, c]; simp [ham]; ring
  · rw [Quaternion.imI_mul]; simp only [toQuat, c]; simp [ham]; ring
  · rw [Quaternion.imJ_mul]; simp only [toQuat, c]; simp [ham]; ring
  · rw [Quaternion.imK_mul]; simp only [toQuat, c]; simp [ham]; ring

/-! ## The 24 units and `E₈` as two Hurwitz quaternions glued modulo the prime over 2 -/

/-- The 24 Hurwitz units `±1, ±i, ±j, ±k, (±1 ± i ± j ± k)/2` (the 24-cell on `S³`), doubled. -/
def units : List (Fin 4 → ℤ) :=
  [![2, 0, 0, 0], ![-2, 0, 0, 0], ![0, 2, 0, 0], ![0, -2, 0, 0], ![0, 0, 2, 0], ![0, 0, -2, 0], ![0, 0, 0, 2],
   ![0, 0, 0, -2], ![1, 1, 1, 1], ![1, 1, 1, -1], ![1, 1, -1, 1], ![1, 1, -1, -1], ![1, -1, 1, 1], ![1, -1, 1, -1],
   ![1, -1, -1, 1], ![1, -1, -1, -1], ![-1, 1, 1, 1], ![-1, 1, 1, -1], ![-1, 1, -1, 1], ![-1, 1, -1, -1],
   ![-1, -1, 1, 1], ![-1, -1, 1, -1], ![-1, -1, -1, 1], ![-1, -1, -1, -1]]

/-- The 24 Hurwitz quaternions of norm 2 (`±1 ± i`, …), doubled. -/
def norm2 : List (Fin 4 → ℤ) :=
  [![2, 2, 0, 0], ![2, -2, 0, 0], ![-2, 2, 0, 0], ![-2, -2, 0, 0], ![2, 0, 2, 0], ![2, 0, -2, 0], ![-2, 0, 2, 0],
   ![-2, 0, -2, 0], ![2, 0, 0, 2], ![2, 0, 0, -2], ![-2, 0, 0, 2], ![-2, 0, 0, -2], ![0, 2, 2, 0], ![0, 2, -2, 0],
   ![0, -2, 2, 0], ![0, -2, -2, 0], ![0, 2, 0, 2], ![0, 2, 0, -2], ![0, -2, 0, 2], ![0, -2, 0, -2], ![0, 0, 2, 2],
   ![0, 0, 2, -2], ![0, 0, -2, 2], ![0, 0, -2, -2]]

/-- The pair `(a, b) ∈ ℍ²`, doubled, as a vector of `ℤ⁸`. -/
def pair (a b : Fin 4 → ℤ) : Fin 8 → ℤ := ![a 0, a 1, a 2, a 3, b 0, b 1, b 2, b 3]

/-- The first quaternion of a pair. -/
def fst8 (r : Fin 8 → ℤ) : Fin 4 → ℤ := ![r 0, r 1, r 2, r 3]

/-- The second quaternion of a pair. -/
def snd8 (r : Fin 8 → ℤ) : Fin 4 → ℤ := ![r 4, r 5, r 6, r 7]

/-- The norm-2 vectors of `{(a, b) ∈ 𝓗² : a ≡ b mod (1 + i)𝓗}`, doubled: `(x, 0)` and `(0, x)` with `N(x) = 2`, and the
pairs of units `(u, v)` with `N(u − v)` even (`u ≡ v` modulo the prime of `𝓗` over 2, the elements of even norm). -/
def roots : List (Fin 8 → ℤ) :=
  norm2.map (fun a => pair a 0) ++ norm2.map (pair 0) ++
    units.flatMap (fun u => (units.filter (fun v => decide (nrm (u - v) % 8 = 0))).map (pair u))

/-- The 24 units are distinct, Hurwitz, of norm 1, and closed under multiplication: a group. -/
theorem units_spec :
    units.length = 24 ∧ units.Nodup ∧ (∀ u ∈ units, IsHur u ∧ nrm u = 4) ∧
      ∀ u ∈ units, ∀ v ∈ units, hmul u v ∈ units := by
  decide +kernel

/-- `roots` has 240 distinct vectors; each is a pair of Hurwitz quaternions `(a, b)` with `N(a) + N(b) = 2` and
`N(a − b)` even. -/
theorem roots_spec :
    roots.length = 240 ∧ roots.Nodup ∧
      ∀ r ∈ roots, IsHur (fst8 r) ∧ IsHur (snd8 r) ∧ nrm (fst8 r) + nrm (snd8 r) = 8 ∧
        nrm (fst8 r - snd8 r) % 8 = 0 := by
  decide +kernel

/-! ## These are the roots of `E₈` -/

/-- Eight of the roots, as columns: a basis of simple roots in Bourbaki's order (Mathlib's `CartanMatrix.E₈`). -/
def simpleM : Matrix (Fin 8) (Fin 8) ℤ :=
  !![1, -1, -1, 0, 1, 0, -1, 2;
    -1, -1, 1, 0, 1, 0, -1, 0;
     1, 1, -1, 0, 1, -2, 1, 0;
    -1, 1, 1, 0, -1, 0, -1, 2;
    -1, -1, -1, 2, -1, 0, 1, 0;
    -1, 1, 1, -2, 1, 0, 1, 0;
     1, -1, 1, 0, -1, 0, 1, 0;
     1, 1, -1, 0, -1, 2, -1, 0]

/-- The Gram matrix of the eight columns, in doubled coordinates, is `4 E₈`. -/
theorem simpleM_gram : simpleMᵀ * simpleM = (4 : ℤ) • E₈ := by decide +kernel

/-- Cartan coordinates to doubled `ℍ²` coordinates. -/
def phi (v : Fin 8 → ℤ) : Fin 8 → ℤ := simpleM *ᵥ v

/-- `phi` is an isometry from `(ℤ⁸, E₈)` to `ℍ²` (doubled coordinates scale the form by 4). -/
theorem phi_dot (v w : Fin 8 → ℤ) : phi v ⬝ᵥ phi w = 4 * (v ⬝ᵥ (E₈ *ᵥ w)) := by
  simp only [phi]
  rw [Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose, Matrix.vecMul_vecMul, simpleM_gram,
    ← Matrix.dotProduct_mulVec, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]

/-- The record's 240 roots of `E₈` (Cartan coordinates) go to `roots` under `phi`, one to one. -/
theorem rootList_map_perm : (RH.E8Hodge.rootList.map phi).Perm roots := by decide +kernel

/-- **`E₈` is two Hurwitz quaternions glued modulo the prime over 2.** The image under the isometry `phi` of the roots of
`E₈` (`vᵀ E₈ v = 2`) is exactly the set of pairs `(a, b)` of Hurwitz quaternions with `N(a) + N(b) = 2` and `a ≡ b` modulo
the prime `(1 + i)` of `𝓗` over 2. -/
theorem e8_roots_eq : phi '' {v : Fin 8 → ℤ | v ⬝ᵥ (E₈ *ᵥ v) = 2} = {r | r ∈ roots} := by
  rw [RH.E8Hodge.roots_eq_rootList]
  ext r
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  rw [← rootList_map_perm.mem_iff, List.mem_map]

/-! ## The discrete Hopf fibration `S³ → S⁷ → S⁴` -/

/-- The right action of a unit `w` on `ℍ²`, diagonally: `(a, b) ↦ (a w, b w)`. -/
def act (w : Fin 4 → ℤ) (r : Fin 8 → ℤ) : Fin 8 → ℤ := pair (hmul (fst8 r) w) (hmul (snd8 r) w)

theorem fst8_pair (a b : Fin 4 → ℤ) : fst8 (pair a b) = a := by
  funext i; fin_cases i <;> rfl

theorem snd8_pair (a b : Fin 4 → ℤ) : snd8 (pair a b) = b := by
  funext i; fin_cases i <;> rfl

/-- The action is an action: `(r · w') · w = r · (w' w)`, from the associativity of `ℍ`, for Hurwitz data. -/
theorem act_act {w w' r : _} (hw : IsHur w) (hw' : IsHur w') (ha : IsHur (fst8 r)) (hb : IsHur (snd8 r))
    (ha' : IsHur (hmul (fst8 r) w')) (hb' : IsHur (hmul (snd8 r) w')) (hww : IsHur (hmul w' w)) :
    act w (act w' r) = act (hmul w' w) r := by
  have key : ∀ x : Fin 4 → ℤ, IsHur x → IsHur (hmul x w') → hmul (hmul x w') w = hmul x (hmul w' w) := by
    intro x hx hxw
    apply toQuat_injective
    rw [toQuat_hmul hxw hw, toQuat_hmul hx hw', toQuat_hmul hx hww, toQuat_hmul hw' hw, mul_assoc]
  simp only [act, fst8_pair, snd8_pair, key _ ha ha', key _ hb hb']

/-- Ten roots, one on each fibre: `(1 + i, 0)`, `(0, 1 + i)`, and `(1, r)` for the eight units `r = ±1, ±i, ±j, ±k`
(the units `≡ 1` modulo the prime over 2). -/
def reps : List (Fin 8 → ℤ) :=
  [![2, 2, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 2, 2, 0, 0], ![2, 0, 0, 0, 2, 0, 0, 0], ![2, 0, 0, 0, -2, 0, 0, 0],
   ![2, 0, 0, 0, 0, 2, 0, 0], ![2, 0, 0, 0, 0, -2, 0, 0], ![2, 0, 0, 0, 0, 0, 2, 0], ![2, 0, 0, 0, 0, 0, -2, 0],
   ![2, 0, 0, 0, 0, 0, 0, 2], ![2, 0, 0, 0, 0, 0, 0, -2]]

/-- The fibre through `r₀`: its 24 right translates by the units. -/
def fibre (r₀ : Fin 8 → ℤ) : List (Fin 8 → ℤ) := units.map (fun w => act w r₀)

/-- The quaternionic Hopf map `ℍ² → ℝ ⊕ ℍ`, `(a, b) ↦ (N(a) − N(b), 2 a b̄)`, times 4 (doubled coordinates). It sends the
sphere `N(a) + N(b) = 2` to the 4-sphere of radius 2. -/
def hopf (r : Fin 8 → ℤ) : Fin 5 → ℤ :=
  ![nrm (fst8 r) - nrm (snd8 r), 2 * ham (fst8 r) (conj4 (snd8 r)) 0, 2 * ham (fst8 r) (conj4 (snd8 r)) 1,
    2 * ham (fst8 r) (conj4 (snd8 r)) 2, 2 * ham (fst8 r) (conj4 (snd8 r)) 3]

/-- The ten fibres are each 24 distinct roots, together they are all 240 roots, the Hopf map is constant on each fibre, and
its ten values are the ten vertices `±8 eₖ` of the cross-polytope in `ℤ⁵` (`4 · (±2 eₖ)`, on the 4-sphere of radius 2). -/
theorem fibres_spec :
    reps.length = 10 ∧ (∀ r₀ ∈ reps, (fibre r₀).Nodup) ∧ (reps.flatMap fibre).Perm roots ∧
      (∀ r₀ ∈ reps, ∀ r ∈ fibre r₀, hopf r = hopf r₀) ∧
      reps.map hopf = [![8, 0, 0, 0, 0], ![-8, 0, 0, 0, 0], ![0, 8, 0, 0, 0], ![0, -8, 0, 0, 0], ![0, 0, -8, 0, 0],
        ![0, 0, 8, 0, 0], ![0, 0, 0, -8, 0], ![0, 0, 0, 8, 0], ![0, 0, 0, 0, -8], ![0, 0, 0, 0, 8]] := by
  decide +kernel

/-- The ten representatives are pairs of Hurwitz quaternions. -/
theorem reps_hur : ∀ r₀ ∈ reps, IsHur (fst8 r₀) ∧ IsHur (snd8 r₀) := by decide +kernel

/-- **The Hurwitz units act on the roots of `E₈`.** For every root `r` and unit `w`, `r · w` is a root. From the fibres:
`r = r₀ · w'` on the fibre of a representative, `(r₀ · w') · w = r₀ · (w' w)` (`act_act`), and `w' w` is a unit. -/
theorem act_mem {r : Fin 8 → ℤ} {w : Fin 4 → ℤ} (hr : r ∈ roots) (hw : w ∈ units) : act w r ∈ roots := by
  obtain ⟨-, -, hperm, -, -⟩ := fibres_spec
  obtain ⟨-, -, hunits, hmulU⟩ := units_spec
  obtain ⟨-, -, hroots⟩ := roots_spec
  obtain ⟨r₀, hr₀, hrf⟩ := List.mem_flatMap.mp (hperm.mem_iff.mpr hr)
  obtain ⟨w', hw', rfl⟩ := List.mem_map.mp hrf
  have hfib : act w' r₀ ∈ roots := hperm.mem_iff.mp (List.mem_flatMap.mpr ⟨r₀, hr₀, List.mem_map.mpr ⟨w', hw', rfl⟩⟩)
  obtain ⟨ha', hb', -, -⟩ := hroots _ hfib
  rw [act, fst8_pair] at ha'
  rw [act, snd8_pair] at hb'
  obtain ⟨ha, hb⟩ := reps_hur r₀ hr₀
  rw [act_act (hunits w hw).1 (hunits w' hw').1 ha hb ha' hb' (hunits _ (hmulU w' hw' w hw)).1]
  exact hperm.mem_iff.mp (List.mem_flatMap.mpr ⟨r₀, hr₀, List.mem_map.mpr ⟨_, hmulU w' hw' w hw, rfl⟩⟩)

end RH.HopfE8

#print axioms RH.HopfE8.toQuat_hmul
#print axioms RH.HopfE8.units_spec
#print axioms RH.HopfE8.roots_spec
#print axioms RH.HopfE8.phi_dot
#print axioms RH.HopfE8.e8_roots_eq
#print axioms RH.HopfE8.fibres_spec
#print axioms RH.HopfE8.act_mem
