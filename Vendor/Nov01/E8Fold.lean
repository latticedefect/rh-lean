-- VENDORED from intake/raw/plans_2026-11-01/e8fold/E8Fold.lean@3fa75e06 (whole file; commit 3fa75e06, E8 fold (canonical for gR_golden, goldE8_trace, coxE8_isometry, cartanE8_symm, c6_pow_five)): the module laid out at Gate A as Plans.Nov01.E8Fold, minus the
-- declarations frozen in ['Def_RH_Lattice_E8Fold'], namespaces {'RH.Plans.GoldenDigamma': 'RH.GoldenDigamma', 'RH.Plans.Hammer.WeilCohnElkies': 'RH.Hammer.WeilCohnElkies'} applied, node theorems renamed `_vendored`.
-- Generator: scripts/pipeline/vendor.py unit40. Do not edit; regenerate.
import Mathlib
import Definitions.Def_RH_Lattice_E8Fold

/-!
# The order-5 fold of E₈: 240 roots, 48 pentagons, two golden 4-spaces (E8Fold, 2026-11-01)
Tom: "so order 5 is when the e8 nodes bunch together", "yes can you prove that", "yeah but it should be in the
cubic/hexagonal", "e8 is the static roots, its not the motion, the projection, fold action".

This is the **E₈ → H₄ folding** (Moody–Patera; the Elser–Sloane quasicrystal): a classical fact, here kernel-checked on our
sealed `coxE8` / `goldE8` (`Definitions/Def_RH_Thesis_GoldenFive`; the definitions are copied verbatim, as in the other
intake files).  Three parts:

1. **Static**: the 240 roots as an explicit set (norm 2, closed under the simple reflections, closed under `±`).
2. **Motion**: `C` of order 30; `C⁶` has order 5 (`1 + C⁶ + … + C²⁴ = 0`, no fixed vector, every orbit on ℚ⁸ \ {0} has exactly
   5 points; on the roots: 48 orbits of 5); the crystallographic parts `C⁵` (order 6, 40 hexagons) and `C¹⁰` (order 3,
   80 triangles); `C = C²⁵·C⁶`; `C¹⁵ = −1`.
3. **Fold**: with `G = C⁶ + C²⁴`, `P = G + ½` has `P² = (5/4)·1` and `trace P = 0`; over ℝ the `1/φ`- and `(−φ)`-
   eigenspaces of `G` each have `finrank 4` and are complementary (`golden_split_vendored`); the projection of the roots onto the
   `1/φ`-eigenspace has squared length `1 ± √5/5`, 120 roots each, in ratio `φ²` (`two_shells_vendored`).

Mathlib only; kernel certificates (`decide +kernel`); no `so-rry`. Intake (not built).
-/

open Matrix

namespace RH.Connect.E8Fold

/-! ## Sealed data (verbatim) -/










theorem coxE8_pow_thirty_vendored : coxE8 ^ 30 = 1 := by decide +kernel
theorem goldE8_eq_vendored : goldE8 = coxE8 ^ 6 + coxE8 ^ 24 := by decide +kernel
theorem goldE8_golden_vendored : goldE8 * goldE8 + goldE8 - 1 = 0 := by decide +kernel
theorem cartanE8_symm_vendored : cartanE8ᵀ = cartanE8 := by decide +kernel
theorem coxE8_isometry_vendored : coxE8ᵀ * cartanE8 * coxE8 = cartanE8 := by decide +kernel

/-! # 1. Static

*The set.*  E₈ is the static object: the 240 roots, a finite subset of `ℤ⁸` in the simple-root basis (Gram matrix = the E₈
Cartan matrix).  Nothing moves here; this section only fixes the set and checks it. -/







/-! ### Compact encoding of the root list
A root `v` has all coordinates in `[-6, 6]` (simple-root basis), so it is packed as the Nat `Σᵢ (vᵢ + 6)·13ⁱ`. This is only
a compact way to write the literal below (and to test membership cheaply in the kernel); `decode_enc_vendored` proves the packing is
faithful on the box, and the decoded list is *checked* (norms, simple roots, closure under the simple reflections, count). -/










instance (w : V) : Decidable (InBox w) := by unfold InBox; infer_instance

theorem digit_aux_vendored (a0 a1 a2 a3 a4 a5 a6 a7 : ℕ) (h0 : a0 < 13) (h1 : a1 < 13) (h2 : a2 < 13) (h3 : a3 < 13)
    (h4 : a4 < 13) (h5 : a5 < 13) (h6 : a6 < 13) (h7 : a7 < 13) (c : ℕ)
    (hc : c = a0 + 13 * (a1 + 13 * (a2 + 13 * (a3 + 13 * (a4 + 13 * (a5 + 13 * (a6 + 13 * a7))))))) :
    c % 13 = a0 ∧ c / 13 % 13 = a1 ∧ c / 13 ^ 2 % 13 = a2 ∧ c / 13 ^ 3 % 13 = a3 ∧ c / 13 ^ 4 % 13 = a4 ∧
    c / 13 ^ 5 % 13 = a5 ∧ c / 13 ^ 6 % 13 = a6 ∧ c / 13 ^ 7 % 13 = a7 := by
  have step : ∀ (k x : ℕ), c / 13 ^ k = x → c / 13 ^ (k + 1) = x / 13 := by
    intro k x h; rw [pow_succ, ← Nat.div_div_eq_div_mul, h]
  have e1 : c / 13 ^ 1 = a1 + 13 * (a2 + 13 * (a3 + 13 * (a4 + 13 * (a5 + 13 * (a6 + 13 * a7))))) := by
    rw [pow_one]; omega
  have e2 : c / 13 ^ 2 = a2 + 13 * (a3 + 13 * (a4 + 13 * (a5 + 13 * (a6 + 13 * a7)))) := by
    rw [step 1 _ e1]; omega
  have e3 : c / 13 ^ 3 = a3 + 13 * (a4 + 13 * (a5 + 13 * (a6 + 13 * a7))) := by
    rw [step 2 _ e2]; omega
  have e4 : c / 13 ^ 4 = a4 + 13 * (a5 + 13 * (a6 + 13 * a7)) := by
    rw [step 3 _ e3]; omega
  have e5 : c / 13 ^ 5 = a5 + 13 * (a6 + 13 * a7) := by
    rw [step 4 _ e4]; omega
  have e6 : c / 13 ^ 6 = a6 + 13 * a7 := by
    rw [step 5 _ e5]; omega
  have e7 : c / 13 ^ 7 = a7 := by
    rw [step 6 _ e6]; omega
  rw [pow_one] at e1
  refine ⟨by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [e1]; omega
  · rw [e2]; omega
  · rw [e3]; omega
  · rw [e4]; omega
  · rw [e5]; omega
  · rw [e6]; omega
  · rw [e7]; omega

theorem decode_enc_vendored (w : V) (hb : InBox w) : decode (enc w) = w := by
  unfold InBox at hb
  have h0 := hb 0; have h1 := hb 1; have h2 := hb 2; have h3 := hb 3
  have h4 := hb 4; have h5 := hb 5; have h6 := hb 6; have h7 := hb 7
  have hE : enc w = (w 0 + 6).toNat + 13 * ((w 1 + 6).toNat + 13 * ((w 2 + 6).toNat + 13 * ((w 3 + 6).toNat +
      13 * ((w 4 + 6).toNat + 13 * ((w 5 + 6).toNat + 13 * ((w 6 + 6).toNat + 13 * (w 7 + 6).toNat)))))) := by
    simp [enc, Fin.sum_univ_eight]; ring
  obtain ⟨k0, k1, k2, k3, k4, k5, k6, k7⟩ := digit_aux_vendored (w 0 + 6).toNat (w 1 + 6).toNat (w 2 + 6).toNat
    (w 3 + 6).toNat (w 4 + 6).toNat (w 5 + 6).toNat (w 6 + 6).toNat (w 7 + 6).toNat (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (enc w) hE
  clear hE
  funext i
  fin_cases i
  · show (((enc w / 13 ^ 0) % 13 : ℕ) : ℤ) - 6 = w 0
    rw [pow_zero, Nat.div_one, k0]; omega
  · show (((enc w / 13 ^ 1) % 13 : ℕ) : ℤ) - 6 = w 1
    rw [pow_one, k1]; omega
  · show (((enc w / 13 ^ 2) % 13 : ℕ) : ℤ) - 6 = w 2
    rw [k2]; omega
  · show (((enc w / 13 ^ 3) % 13 : ℕ) : ℤ) - 6 = w 3
    rw [k3]; omega
  · show (((enc w / 13 ^ 4) % 13 : ℕ) : ℤ) - 6 = w 4
    rw [k4]; omega
  · show (((enc w / 13 ^ 5) % 13 : ℕ) : ℤ) - 6 = w 5
    rw [k5]; omega
  · show (((enc w / 13 ^ 6) % 13 : ℕ) : ℤ) - 6 = w 6
    rw [k6]; omega
  · show (((enc w / 13 ^ 7) % 13 : ℕ) : ℤ) - 6 = w 7
    rw [k7]; omega







theorem rootCodes_length_vendored : rootCodes.length = 240 := by decide +kernel
theorem rootCodes_nodup_vendored : rootCodes.Nodup := by decide +kernel
theorem roots_length_vendored : roots.length = 240 := by simp [roots, rootCodes_length_vendored]

theorem enc_decode_roots_vendored : ∀ c ∈ rootCodes, InBox (decode c) ∧ enc (decode c) = c := by decide +kernel

/-- Membership in the root set is a Nat test on the packed code. -/
theorem mem_roots_iff_vendored (w : V) : w ∈ roots ↔ InBox w ∧ enc w ∈ rootCodes := by
  constructor
  · intro h
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 h
    obtain ⟨h1, h2⟩ := enc_decode_roots_vendored c hc
    exact ⟨h1, by rw [h2]; exact hc⟩
  · rintro ⟨hb, hc⟩
    exact List.mem_map.2 ⟨enc w, hc, decode_enc_vendored w hb⟩

theorem roots_nodup_vendored : roots.Nodup := by
  refine rootCodes_nodup_vendored.map_on ?_
  intro x hx y hy h
  rw [← (enc_decode_roots_vendored x hx).2, ← (enc_decode_roots_vendored y hy).2, h]

theorem rootCodes_norm_vendored : ∀ c ∈ rootCodes, ip (decode c) (decode c) = 2 := by decide +kernel

/-- Every root has Gram norm `2`. -/
theorem roots_norm_two_vendored : ∀ v ∈ roots, ip v v = 2 := by
  intro v hv
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hv
  exact rootCodes_norm_vendored c hc

/-- A map that sends every packed root to a packed root preserves the root set (a cheap Nat-level test). -/
theorem roots_map_closed_vendored (f : V → V) (h : ∀ c ∈ rootCodes, InBox (f (decode c)) ∧ enc (f (decode c)) ∈ rootCodes) :
    ∀ v ∈ roots, f v ∈ roots := by
  intro v hv
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hv
  exact (mem_roots_iff_vendored _).2 (h c hc)

/-- The simple roots `e₀ … e₇` are roots. -/
theorem simple_mem_roots_vendored : ∀ i : Fin 8, (fun j => if j = i then (1 : ℤ) else 0) ∈ roots := by
  have : ∀ i : Fin 8, InBox (fun j => if j = i then (1 : ℤ) else 0) ∧
      enc (fun j => if j = i then (1 : ℤ) else 0) ∈ rootCodes := by decide +kernel
  exact fun i => (mem_roots_iff_vendored _).2 (this i)

/-- Closed under every simple reflection `sᵢ v = v − (A v)ᵢ eᵢ`. Together with `simple_mem_roots_vendored` this contains the Weyl
orbit of the simple roots, which is the root system; `roots_length_vendored` is then its classical size `240`. -/
theorem roots_closed_reflections_vendored :
    ∀ i : Fin 8, ∀ v ∈ roots, (v - (cartanE8 *ᵥ v) i • (fun j => if j = i then (1 : ℤ) else 0)) ∈ roots := by
  intro i
  refine roots_map_closed_vendored _ ?_
  revert i
  decide +kernel

/-- Roots come in `±` pairs. -/
theorem roots_neg_closed_vendored : ∀ v ∈ roots, -v ∈ roots :=
  roots_map_closed_vendored _ (by decide +kernel)

/-! # 2. Motion

*The action.*  The Coxeter element `C` (sealed `coxE8`, the product of the eight simple reflections) acts on the static
set as an order-30 motion: `C³⁰ = 1`.  Its powers split the motion into crystallographic and quasicrystalline parts:

* `C¹⁵ = −1`, the half-period, is the antipodal involution (all E₈ exponents are odd);
* `C⁵` has order 6 (hexagonal): `C⁵ + C⁻⁵ = 1`, an integer;
* `C¹⁰` has order 3 (triangular): `C¹⁰ + C⁻¹⁰ = −1`, an integer;
* `C⁶` has order 5 (pentagonal): `1 + C⁶ + C¹² + C¹⁸ + C²⁴ = 0`, and `C⁶ + C⁻⁶ = G` with `G² + G − 1 = 0` brings `φ`;
* `C = C²⁵ · C⁶` (`25 + 6 ≡ 1 mod 30`): the commuting product of the order-6 and order-5 parts, `30 = 6 × 5`.

Orders 3 and 6 are allowed in periodic crystals (crystallographic restriction: the orders `1, 2, 3, 4, 6`), and their
`ζ + ζ⁻¹` are integers, no `φ`.  Order 5 is forbidden in crystals, and it is the one that brings `φ`.  -/

/-- **Half the period is the antipode**: `C¹⁵ = −1` (all E₈ exponents are odd). -/
theorem c15_neg_vendored : coxE8 ^ 15 = -1 := by decide +kernel

/-- Hexagonal part: `C⁵ + C⁻⁵ = C⁵ + C²⁵ = 1` (`ζ + ζ⁻¹ = 1` for a primitive sixth root `ζ`). An integer, no `φ`. -/
theorem c5_sum_vendored : coxE8 ^ 5 + coxE8 ^ 25 = 1 := by decide +kernel

/-- Triangular part: `C¹⁰ + C⁻¹⁰ = C¹⁰ + C²⁰ = −1` (`ζ + ζ⁻¹ = −1` for a primitive cube root `ζ`). An integer, no `φ`. -/
theorem c10_sum_vendored : coxE8 ^ 10 + coxE8 ^ 20 = -1 := by decide +kernel

/-- Pentagonal part: the fifth cyclotomic identity `1 + C⁶ + C¹² + C¹⁸ + C²⁴ = 0`. -/
theorem c6_cyclotomic_vendored : 1 + coxE8 ^ 6 + coxE8 ^ 12 + coxE8 ^ 18 + coxE8 ^ 24 = 0 := by decide +kernel

theorem c6_pow_five_vendored : (coxE8 ^ 6) ^ 5 = 1 := by decide +kernel
theorem c5_pow_six_vendored : (coxE8 ^ 5) ^ 6 = 1 := by decide +kernel
theorem c10_pow_three_vendored : (coxE8 ^ 10) ^ 3 = 1 := by decide +kernel

/-- **The splitting** `C = C²⁵ · C⁶` (`25 + 6 ≡ 1 mod 30`): the order-6 hexagonal part `C²⁵ = (C⁵)⁵` times the order-5
pentagonal part `C⁶`; `30 = 6 × 5`. -/
theorem cox_split_vendored : coxE8 = coxE8 ^ 25 * coxE8 ^ 6 := by decide +kernel
theorem c25_eq_vendored : coxE8 ^ 25 = (coxE8 ^ 5) ^ 5 := by decide +kernel
theorem cox_split_commute_vendored : Commute (coxE8 ^ 25) (coxE8 ^ 6) := (Commute.refl coxE8).pow_pow 25 6


/-! ## The motion acts on the static set -/

/-- `C` permutes the roots (it maps the set to itself; it is invertible, so this is a permutation). -/
theorem roots_cox_closed_vendored : ∀ v ∈ roots, coxE8 *ᵥ v ∈ roots :=
  roots_map_closed_vendored _ (by decide +kernel)







/-- `enc` is injective on roots. -/
theorem enc_injOn_roots_vendored {v w : V} (hv : v ∈ roots) (hw : w ∈ roots) (h : enc v = enc w) : v = w := by
  rw [← decode_enc_vendored v ((mem_roots_iff_vendored v).1 hv).1, ← decode_enc_vendored w ((mem_roots_iff_vendored w).1 hw).1, h]

/-- **Pentagonal (order 5): every `C⁶`-orbit on the 240 roots has 5 distinct elements, and there are 48 orbits.** -/
theorem c6_roots_orbits_vendored :
    (∀ c ∈ rootCodes, ((orbVecs (coxE8 ^ 6) 5 (decode c)).map enc).Nodup) ∧ numOrbits (coxE8 ^ 6) 5 = 48 := by
  decide +kernel

/-- **Hexagonal (order 6): every `C⁵`-orbit has 6 distinct elements; there are 40 hexagons.** -/
theorem c5_roots_orbits_vendored :
    (∀ c ∈ rootCodes, ((orbVecs (coxE8 ^ 5) 6 (decode c)).map enc).Nodup) ∧ numOrbits (coxE8 ^ 5) 6 = 40 := by
  decide +kernel

/-- **Triangular (order 3): every `C¹⁰`-orbit has 3 distinct elements; there are 80 triangles.** -/
theorem c10_roots_orbits_vendored :
    (∀ c ∈ rootCodes, ((orbVecs (coxE8 ^ 10) 3 (decode c)).map enc).Nodup) ∧ numOrbits (coxE8 ^ 10) 3 = 80 := by
  decide +kernel

/-- The antipodal involution `C¹⁵ = −1` pairs the roots: 120 pairs `±v`. -/
theorem c15_roots_orbits_vendored : (∀ c ∈ rootCodes, ((orbVecs (coxE8 ^ 15) 2 (decode c)).map enc).Nodup) ∧
    numOrbits (coxE8 ^ 15) 2 = 120 := by
  decide +kernel

/-! ## The motion over ℚ: no fixed vectors, orbits of full size -/




theorem cQ_pow_vendored (n : ℕ) : cQ ^ n = (Int.castRingHom ℚ).mapMatrix (coxE8 ^ n) := by
  rw [cQ, map_pow]

theorem cQ_pow_thirty_vendored : cQ ^ 30 = 1 := by rw [cQ_pow_vendored, coxE8_pow_thirty_vendored, map_one]
theorem cQ_c15_vendored : cQ ^ 15 = -1 := by rw [cQ_pow_vendored, c15_neg_vendored, map_neg, map_one]
theorem cQ_c5_sum_vendored : cQ ^ 5 + cQ ^ 25 = 1 := by rw [cQ_pow_vendored, cQ_pow_vendored, ← map_add, c5_sum_vendored, map_one]
theorem cQ_c10_sum_vendored : cQ ^ 10 + cQ ^ 20 = -1 := by rw [cQ_pow_vendored, cQ_pow_vendored, ← map_add, c10_sum_vendored, map_neg, map_one]
theorem cQ_c6_cyc_vendored : 1 + cQ ^ 6 + cQ ^ 12 + cQ ^ 18 + cQ ^ 24 = 0 := by
  rw [cQ_pow_vendored 6, cQ_pow_vendored 12, cQ_pow_vendored 18, cQ_pow_vendored 24]
  have := congrArg (Int.castRingHom ℚ).mapMatrix c6_cyclotomic_vendored
  simpa only [map_add, map_one, map_zero] using this

theorem fix_pow_vendored (g : Matrix (Fin 8) (Fin 8) ℚ) (v : Fin 8 → ℚ) (h : g *ᵥ v = v) (k : ℕ) : (g ^ k) *ᵥ v = v := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, ← Matrix.mulVec_mulVec, h, ih]

/-- **No fixed vectors for `C⁶`** (from `1 + C⁶ + … + C²⁴ = 0`: `5v = 0`). -/
theorem c6_no_fixed_vendored (v : Fin 8 → ℚ) (h : (cQ ^ 6) *ᵥ v = v) : v = 0 := by
  have f2 : (cQ ^ 12) *ᵥ v = v := by rw [show (12 : ℕ) = 6 * 2 by norm_num, pow_mul]; exact fix_pow_vendored _ v h 2
  have f3 : (cQ ^ 18) *ᵥ v = v := by rw [show (18 : ℕ) = 6 * 3 by norm_num, pow_mul]; exact fix_pow_vendored _ v h 3
  have f4 : (cQ ^ 24) *ᵥ v = v := by rw [show (24 : ℕ) = 6 * 4 by norm_num, pow_mul]; exact fix_pow_vendored _ v h 4
  have := congrArg (fun M => M *ᵥ v) cQ_c6_cyc_vendored
  simp only [Matrix.add_mulVec, Matrix.one_mulVec, h, f2, f3, f4, Matrix.zero_mulVec] at this
  have h5 : (5 : ℚ) • v = 0 := by rw [← this]; module
  simpa using h5

/-- **No fixed vectors for `C⁵`** (from `C⁵ + C²⁵ = 1`: `2v = v`). -/
theorem c5_no_fixed_vendored (v : Fin 8 → ℚ) (h : (cQ ^ 5) *ᵥ v = v) : v = 0 := by
  have f : (cQ ^ 25) *ᵥ v = v := by rw [show (25 : ℕ) = 5 * 5 by norm_num, pow_mul]; exact fix_pow_vendored _ v h 5
  have := congrArg (fun M => M *ᵥ v) cQ_c5_sum_vendored
  simp only [Matrix.add_mulVec, Matrix.one_mulVec, h, f] at this
  have h5 : v = 0 := by
    have : v + v = v := this
    simpa using this
  exact h5

/-- **No fixed vectors for `C¹⁰`** (from `C¹⁰ + C²⁰ = −1`: `2v = −v`). -/
theorem c10_no_fixed_vendored (v : Fin 8 → ℚ) (h : (cQ ^ 10) *ᵥ v = v) : v = 0 := by
  have f : (cQ ^ 20) *ᵥ v = v := by rw [show (20 : ℕ) = 10 * 2 by norm_num, pow_mul]; exact fix_pow_vendored _ v h 2
  have := congrArg (fun M => M *ᵥ v) cQ_c10_sum_vendored
  simp only [Matrix.add_mulVec, h, f, Matrix.neg_mulVec, Matrix.one_mulVec] at this
  have h5 : (3 : ℚ) • v = 0 := by
    have : v + v = -v := this
    rw [show (3 : ℚ) • v = (v + v) + v by module, this]; simp
  simpa using h5

/-- **`C¹⁵ = −1` has no fixed vectors either.** -/
theorem c15_no_fixed_vendored (v : Fin 8 → ℚ) (h : (cQ ^ 15) *ᵥ v = v) : v = 0 := by
  rw [cQ_c15_vendored, Matrix.neg_mulVec, Matrix.one_mulVec] at h
  have : (2 : ℚ) • v = 0 := by rw [show (2 : ℚ) • v = v - (-v) by module, h]; simp
  simpa using this

/-! ### Orbits of full size -/

theorem fix_gcd_vendored (g : Matrix (Fin 8) (Fin 8) ℚ) (v : Fin 8 → ℚ) (a b : ℕ) (ha : (g ^ a) *ᵥ v = v)
    (hb : (g ^ b) *ᵥ v = v) : (g ^ Nat.gcd a b) *ᵥ v = v := by
  induction a, b using Nat.gcd.induction with
  | H0 n => simpa using hb
  | H1 m n hm ih =>
    rw [Nat.gcd_rec]
    apply ih _ ha
    have hq : (g ^ (m * (n / m))) *ᵥ v = v := by rw [pow_mul]; exact fix_pow_vendored _ v ha _
    have : (g ^ n) *ᵥ v = (g ^ (n % m)) *ᵥ v := by
      conv_lhs => rw [← Nat.mod_add_div n m, pow_add, ← Matrix.mulVec_mulVec, hq]
    rw [← this]; exact hb

/-- If `gⁿ = 1` and no proper divisor power fixes `v`, then the orbit `{gᵏ v}` has exactly `n` elements. -/
theorem orbit_ncard_vendored (g : Matrix (Fin 8) (Fin 8) ℚ) (n : ℕ) (hn : 0 < n) (hg : g ^ n = 1) (v : Fin 8 → ℚ)
    (h : ∀ d, 0 < d → d < n → d ∣ n → (g ^ d) *ᵥ v ≠ v) :
    (Set.range fun k : ℕ => (g ^ k) *ᵥ v).ncard = n := by
  have hgn : (g ^ n) *ᵥ v = v := by rw [hg]; simp
  have hrange : (Set.range fun k : ℕ => (g ^ k) *ᵥ v) = (fun k : ℕ => (g ^ k) *ᵥ v) '' (Finset.range n : Set ℕ) := by
    ext x
    constructor
    · rintro ⟨k, rfl⟩
      refine ⟨k % n, by simpa using Nat.mod_lt k hn, ?_⟩
      show (g ^ (k % n)) *ᵥ v = (g ^ k) *ᵥ v
      conv_rhs => rw [← Nat.mod_add_div k n, pow_add, pow_mul, hg, one_pow, mul_one]
    · rintro ⟨k, -, rfl⟩; exact ⟨k, rfl⟩
  have hinj : Set.InjOn (fun k : ℕ => (g ^ k) *ᵥ v) (Finset.range n : Set ℕ) := by
    intro i hi j hj hij
    simp only [Finset.coe_range, Set.mem_Iio] at hi hj
    have key : ∀ i j : ℕ, i < n → j < n → i < j → (g ^ i) *ᵥ v = (g ^ j) *ᵥ v → False := by
      intro i j hi hj hlt he
      have h1 : (g ^ (j - i)) *ᵥ v = v := by
        have e : (g ^ (n - i + j)) *ᵥ v = (g ^ (n - i + i)) *ᵥ v := by
          rw [pow_add, pow_add, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, he]
        rw [Nat.sub_add_cancel hi.le, hgn] at e
        have e2 : n - i + j = n + (j - i) := by omega
        rw [e2, pow_add, hg, one_mul] at e
        exact e
      have h2 := fix_gcd_vendored g v (j - i) n h1 hgn
      exact h _ (Nat.gcd_pos_of_pos_right _ hn)
        (lt_of_le_of_lt (Nat.gcd_le_left _ (by omega)) (by omega)) (Nat.gcd_dvd_right _ _) h2
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact key i j hi hj hlt hij
    · exact key j i hj hi hlt hij.symm
  rw [hrange, hinj.ncard_image, Set.ncard_coe_finset, Finset.card_range]

/-- **Pentagonal: every nonzero vector has a `C⁶`-orbit of exactly 5 points.** -/
theorem c6_orbit_card_five_vendored (v : Fin 8 → ℚ) (hv : v ≠ 0) :
    (Set.range fun k : ℕ => (cQ ^ (6 * k)) *ᵥ v).ncard = 5 := by
  have := orbit_ncard_vendored (cQ ^ 6) 5 (by norm_num) (by rw [← pow_mul]; exact cQ_pow_thirty_vendored) v ?_
  · simpa [pow_mul] using this
  · intro d hd1 hd2 hd3 hfix
    have : d = 1 := by
      rcases (Nat.dvd_prime (by norm_num : Nat.Prime 5)).1 hd3 with h | h
      · exact h
      · omega
    subst this
    exact hv (c6_no_fixed_vendored v (by simpa using hfix))

/-- **Hexagonal: every nonzero vector has a `C⁵`-orbit of exactly 6 points.** -/
theorem c5_orbit_card_six_vendored (v : Fin 8 → ℚ) (hv : v ≠ 0) :
    (Set.range fun k : ℕ => (cQ ^ (5 * k)) *ᵥ v).ncard = 6 := by
  have := orbit_ncard_vendored (cQ ^ 5) 6 (by norm_num) (by rw [← pow_mul]; exact cQ_pow_thirty_vendored) v ?_
  · simpa [pow_mul] using this
  · intro d hd1 hd2 hd3 hfix
    have hd : d = 1 ∨ d = 2 ∨ d = 3 := by
      interval_cases d <;> simp_all
    rcases hd with rfl | rfl | rfl
    · exact hv (c5_no_fixed_vendored v (by simpa using hfix))
    · exact hv (c10_no_fixed_vendored v (by rw [← pow_mul] at hfix; simpa using hfix))
    · exact hv (c15_no_fixed_vendored v (by rw [← pow_mul] at hfix; simpa using hfix))

/-- **Triangular: every nonzero vector has a `C¹⁰`-orbit of exactly 3 points.** -/
theorem c10_orbit_card_three_vendored (v : Fin 8 → ℚ) (hv : v ≠ 0) :
    (Set.range fun k : ℕ => (cQ ^ (10 * k)) *ᵥ v).ncard = 3 := by
  have := orbit_ncard_vendored (cQ ^ 10) 3 (by norm_num) (by rw [← pow_mul]; exact cQ_pow_thirty_vendored) v ?_
  · simpa [pow_mul] using this
  · intro d hd1 hd2 hd3 hfix
    have : d = 1 := by interval_cases d <;> simp_all
    subst this
    exact hv (c10_no_fixed_vendored v (by simpa using hfix))

/-! # 3. Fold

*The projection.*  The fold is the projection of the static roots along the motion's golden operator
`G = C⁶ + C⁻⁶ = C⁶ + C²⁴`, which satisfies `G² + G − 1 = 0`.  Its two eigenvalues are `1/φ` and `−φ`; the projectors
`E± = (½ ± √5/10)·1 ± (√5/5)·G` onto the two eigenspaces split `ℝ⁸` into two golden 4-dimensional halves (`golden_split_vendored`),
and (if the optional part is reached) the 240 roots fall onto two shells of 120 points with radius ratio `φ`
(`two_shells_vendored`), the two 600-cells of the E₈ → H₄ fold. -/

/-- The trace of the sealed golden operator: `trace G = −4`. -/
theorem goldE8_trace_vendored : goldE8.trace = -4 := by decide +kernel

/-! ### The golden operator over ℚ: `P = G + ½` -/







theorem gQ_golden_vendored : gQ * gQ + gQ - 1 = 0 := by
  have := congrArg (Int.castRingHom ℚ).mapMatrix goldE8_golden_vendored
  simp only [gQ]
  simpa only [map_sub, map_add, map_mul, map_one, map_zero] using this

theorem gQ_trace_vendored : gQ.trace = -4 := by
  have : (goldE8.trace : ℚ) = -4 := by rw [goldE8_trace_vendored]; norm_num
  simpa [gQ, Matrix.trace, Matrix.diag] using this

/-- **`P² = (5/4)·I`**: `G² + G − 1 = 0` is `(G + ½)² = 5/4`. -/
theorem pQ_sq_vendored : pQ * pQ = (5 / 4 : ℚ) • 1 := by
  have h : gQ * gQ = 1 - gQ := by
    have := gQ_golden_vendored
    rw [sub_eq_zero] at this
    rw [eq_sub_iff_add_eq]
    simpa [sub_eq_zero] using gQ_golden_vendored
  have e : pQ * pQ = gQ * gQ + gQ + (1 / 4 : ℚ) • 1 := by
    simp only [pQ, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_smul]
    module
  rw [e, h]; module

/-- **`trace P = 0`**, equivalently `trace G = −4`: the two golden eigenspaces have equal dimension. -/
theorem pQ_trace_vendored : pQ.trace = 0 := by
  simp [pQ, gQ_trace_vendored, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one]
  norm_num

/-! ### The two projectors over ℝ -/

section Real

open Module LinearMap

/-- A projector `E t = (½ + t/10)·1 + (t/5)·x`, for `x² = 1 − x` and `t² = 5`. -/
theorem fold_aux_vendored {A : Type*} [Ring A] [Algebra ℝ A] (x : A) (hx : x * x = 1 - x) (t : ℝ) (ht : t * t = 5) :
    let E := (1 / 2 + t / 10 : ℝ) • (1 : A) + (t / 5 : ℝ) • x
    E * E = E ∧ x * E = ((t - 1) / 2 : ℝ) • E := by
  intro E
  have key : ∀ a b c d : ℝ, ((a • (1 : A) + b • x) * (c • (1 : A) + d • x)) =
      (a * c + b * d) • (1 : A) + (a * d + b * c - b * d) • x := by
    intro a b c d
    have : (a • (1 : A) + b • x) * (c • (1 : A) + d • x) =
        (a * c) • (1 : A) + (a * d) • x + (b * c) • x + (b * d) • (x * x) := by
      simp [add_mul, mul_add, smul_smul, mul_smul_comm, smul_mul_assoc, mul_comm]
      abel
    rw [this, hx]; module
  have key2 : ∀ a b c d : ℝ, (x * (c • (1 : A) + d • x)) = d • (1 : A) + (c - d) • x := by
    intro a b c d
    have : x * (c • (1 : A) + d • x) = c • x + d • (x * x) := by simp [mul_add, mul_smul_comm]
    rw [this, hx]; module
  constructor
  · show (_ + _) * (_ + _) = _
    rw [key]
    congr 1
    · congr 1; linear_combination (1 / 20 : ℝ) * ht
    · congr 1; ring
  · show x * (_ + _) = _
    rw [key2 0 0]
    rw [smul_add, smul_smul, smul_smul]
    congr 1
    · congr 1; linear_combination (-1 / 20 : ℝ) * ht
    · congr 1; linear_combination (-1 / 10 : ℝ) * ht







theorem fG_apply_vendored (v : Fin 8 → ℝ) : fG v = gR *ᵥ v := Matrix.toLinAlgEquiv'_apply gR v

theorem fG_golden_vendored : fG * fG = 1 - fG := by
  have h := congrArg (Int.castRingHom ℝ).mapMatrix goldE8_golden_vendored
  simp only [map_sub, map_add, map_mul, map_one, map_zero] at h
  have h2 := congrArg (Matrix.toLinAlgEquiv' (R := ℝ) (n := Fin 8)) h
  simp only [map_sub, map_add, map_mul, map_one, map_zero] at h2
  have h3 : fG * fG + fG = 1 := by
    have := sub_eq_zero.1 h2
    simpa [fG, gR, sub_eq_zero] using this
  exact eq_sub_of_add_eq h3

theorem fG_trace_vendored : LinearMap.trace ℝ (Fin 8 → ℝ) fG = -4 := by
  have : fG = Matrix.toLin' gR := rfl
  rw [this, Matrix.trace_toLin'_eq]
  have h : (goldE8.trace : ℝ) = -4 := by rw [goldE8_trace_vendored]; norm_num
  simpa [gR, Matrix.trace, Matrix.diag] using h




theorem proj_idem_vendored (t : ℝ) (ht : t * t = 5) : IsIdempotentElem (proj t) := (fold_aux_vendored fG fG_golden_vendored t ht).1

theorem proj_trace_vendored (t : ℝ) : LinearMap.trace ℝ (Fin 8 → ℝ) (proj t) = 4 := by
  simp only [proj, map_add, map_smul, fG_trace_vendored, LinearMap.trace_one, Module.finrank_fin_fun, smul_eq_mul]
  push_cast; ring

/-- **The projector has rank 4** (trace of an idempotent = dimension of its range). -/
theorem proj_finrank_vendored (t : ℝ) (ht : t * t = 5) : Module.finrank ℝ (LinearMap.range (proj t)) = 4 := by
  have hp : LinearMap.IsProj (LinearMap.range (proj t)) (proj t) :=
    (LinearMap.isProj_range_iff_isIdempotentElem _).2 (proj_idem_vendored t ht)
  have := hp.trace
  rw [proj_trace_vendored] at this
  exact_mod_cast this.symm

/-- The eigenspace of `G` for `(t − 1)/2` is the range of the projector (for `t² = 5`). -/
theorem eigenspace_eq_range_vendored (t : ℝ) (ht : t * t = 5) :
    Module.End.eigenspace fG ((t - 1) / 2) = LinearMap.range (proj t) := by
  ext v
  rw [Module.End.mem_eigenspace_iff, LinearMap.mem_range]
  constructor
  · intro h
    refine ⟨v, ?_⟩
    have hc : (1 / 2 + t / 10 : ℝ) + (t / 5) * ((t - 1) / 2) = 1 := by linear_combination (1 / 10 : ℝ) * ht
    calc proj t v = (1 / 2 + t / 10 : ℝ) • v + (t / 5 : ℝ) • fG v := by simp [proj]
      _ = ((1 / 2 + t / 10 : ℝ) + (t / 5) * ((t - 1) / 2)) • v := by rw [h]; module
      _ = v := by rw [hc, one_smul]
  · rintro ⟨w, rfl⟩
    have := (fold_aux_vendored fG fG_golden_vendored t ht).2
    exact LinearMap.congr_fun this w

/-- **Each golden eigenspace of `G` has dimension 4.** -/
theorem finrank_eigenspace_vendored (t : ℝ) (ht : t * t = 5) :
    Module.finrank ℝ (Module.End.eigenspace fG ((t - 1) / 2)) = 4 := by
  rw [eigenspace_eq_range_vendored t ht]; exact proj_finrank_vendored t ht

theorem proj_add_vendored : proj (Real.sqrt 5) + proj (-Real.sqrt 5) = 1 := by
  simp only [proj]
  have : ((1 / 2 + Real.sqrt 5 / 10 : ℝ) • (1 : Module.End ℝ (Fin 8 → ℝ)) + (Real.sqrt 5 / 5 : ℝ) • fG) +
      ((1 / 2 + -Real.sqrt 5 / 10 : ℝ) • (1 : Module.End ℝ (Fin 8 → ℝ)) + (-Real.sqrt 5 / 5 : ℝ) • fG) = 1 := by
    module
  exact this

/-- **The golden split of `ℝ⁸`.** For `1/φ = (√5 − 1)/2` and `−φ = (−√5 − 1)/2` (the two roots of `X² + X − 1`), the
eigenspaces of `G = C⁶ + C²⁴` each have dimension 4 and are complementary: `ℝ⁸ = E_{1/φ} ⊕ E_{−φ}`. -/
theorem golden_split_vendored :
    Module.finrank ℝ (Module.End.eigenspace fG (Real.goldenRatio⁻¹)) = 4 ∧
    Module.finrank ℝ (Module.End.eigenspace fG (-Real.goldenRatio)) = 4 ∧
    IsCompl (Module.End.eigenspace fG (Real.goldenRatio⁻¹)) (Module.End.eigenspace fG (-Real.goldenRatio)) := by
  have h5 : Real.sqrt 5 * Real.sqrt 5 = 5 := Real.mul_self_sqrt (by norm_num)
  have e1 : Real.goldenRatio⁻¹ = (Real.sqrt 5 - 1) / 2 := by
    rw [Real.inv_goldenRatio, Real.goldenConj]; ring
  have e2 : -Real.goldenRatio = (-Real.sqrt 5 - 1) / 2 := by
    rw [Real.goldenRatio]; ring
  have h5' : (-Real.sqrt 5) * (-Real.sqrt 5) = 5 := by rw [neg_mul_neg]; exact h5
  rw [e1, e2]
  refine ⟨finrank_eigenspace_vendored _ h5, finrank_eigenspace_vendored _ h5', ?_⟩
  rw [eigenspace_eq_range_vendored _ h5, eigenspace_eq_range_vendored _ h5']
  have ip := proj_idem_vendored _ h5
  have im := proj_idem_vendored _ h5'
  have hsum := proj_add_vendored
  -- the product of the two projectors vanishes
  have hmul : proj (Real.sqrt 5) * proj (-Real.sqrt 5) = 0 := by
    have : proj (-Real.sqrt 5) = 1 - proj (Real.sqrt 5) := eq_sub_of_add_eq' hsum
    rw [this, mul_sub, mul_one, ip.eq, sub_self]
  have hmul' : proj (-Real.sqrt 5) * proj (Real.sqrt 5) = 0 := by
    have : proj (-Real.sqrt 5) = 1 - proj (Real.sqrt 5) := eq_sub_of_add_eq' hsum
    rw [this, sub_mul, one_mul, ip.eq, sub_self]
  constructor
  · rw [Submodule.disjoint_def]
    rintro v ⟨a, rfl⟩ ⟨b, hb⟩
    calc proj (Real.sqrt 5) a = proj (Real.sqrt 5) (proj (Real.sqrt 5) a) := (LinearMap.congr_fun ip.eq a).symm
      _ = proj (Real.sqrt 5) (proj (-Real.sqrt 5) b) := by rw [hb]
      _ = 0 := LinearMap.congr_fun hmul b
  · rw [codisjoint_iff, Submodule.eq_top_iff']
    intro x
    have hx : proj (Real.sqrt 5) x + proj (-Real.sqrt 5) x = x := by
      simpa using LinearMap.congr_fun hsum x
    rw [← hx]
    exact Submodule.add_mem_sup (LinearMap.mem_range_self _ x) (LinearMap.mem_range_self _ x)

end Real

/-! ### The two shells: lengths of the projected roots -/

section Shells

open Module LinearMap

theorem goldE8_selfadj_vendored : goldE8ᵀ * cartanE8 = cartanE8 * goldE8 := by decide +kernel







theorem gR_selfadj_vendored : gRᵀ * aR = aR * gR := by
  have e : gRᵀ = (Int.castRingHom ℝ).mapMatrix goldE8ᵀ := by ext i j; simp [gR]
  rw [e, gR, aR, ← map_mul, goldE8_selfadj_vendored, map_mul]

/-- `G` is self-adjoint for the E₈ form (it is `C⁶ + C⁻⁶`, a sum of an isometry and its inverse). -/
theorem Bf_gR_left_vendored (x y : Fin 8 → ℝ) : Bf (gR *ᵥ x) y = Bf x (gR *ᵥ y) := by
  unfold Bf
  calc (gR *ᵥ x) ⬝ᵥ (aR *ᵥ y) = (aR *ᵥ y) ⬝ᵥ (gR *ᵥ x) := dotProduct_comm _ _
    _ = ((aR *ᵥ y) ᵥ* gR) ⬝ᵥ x := Matrix.dotProduct_mulVec _ _ _
    _ = (gRᵀ *ᵥ (aR *ᵥ y)) ⬝ᵥ x := by rw [Matrix.mulVec_transpose]
    _ = ((gRᵀ * aR) *ᵥ y) ⬝ᵥ x := by rw [Matrix.mulVec_mulVec]
    _ = ((aR * gR) *ᵥ y) ⬝ᵥ x := by rw [gR_selfadj_vendored]
    _ = (aR *ᵥ (gR *ᵥ y)) ⬝ᵥ x := by rw [← Matrix.mulVec_mulVec]
    _ = x ⬝ᵥ (aR *ᵥ (gR *ᵥ y)) := dotProduct_comm _ _

theorem gR_golden_vendored : gR * gR = 1 - gR := by
  have h := congrArg (Int.castRingHom ℝ).mapMatrix goldE8_golden_vendored
  simp only [map_sub, map_add, map_mul, map_one, map_zero] at h
  have h3 : gR * gR + gR = 1 := by
    have := sub_eq_zero.1 h
    simpa [gR] using this
  exact eq_sub_of_add_eq h3

theorem gR_gR_mulVec_vendored (x : Fin 8 → ℝ) : gR *ᵥ (gR *ᵥ x) = x - gR *ᵥ x := by
  rw [Matrix.mulVec_mulVec, gR_golden_vendored, Matrix.sub_mulVec, Matrix.one_mulVec]

theorem proj_apply_vendored (t : ℝ) (x : Fin 8 → ℝ) : proj t x = (1 / 2 + t / 10 : ℝ) • x + (t / 5 : ℝ) • (gR *ᵥ x) := by
  simp [proj, fG_apply_vendored]

/-- **The projector is B-self-adjoint**, hence the orthogonal projector for the E₈ metric. -/
theorem Bf_proj_left_vendored (t : ℝ) (x y : Fin 8 → ℝ) : Bf (proj t x) y = Bf x (proj t y) := by
  simp only [proj_apply_vendored, Bf, Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, dotProduct_add, smul_dotProduct,
    dotProduct_smul, smul_eq_mul]
  have := Bf_gR_left_vendored x y
  unfold Bf at this
  rw [this]

/-- **Squared length of the projected vector**: `‖E x‖² = a‖x‖² + b⟨x, G x⟩` with `a = ½ + t/10`, `b = t/5`. -/
theorem Bf_proj_self_vendored (t : ℝ) (ht : t * t = 5) (x : Fin 8 → ℝ) :
    Bf (proj t x) (proj t x) = (1 / 2 + t / 10 : ℝ) * Bf x x + (t / 5 : ℝ) * Bf x (gR *ᵥ x) := by
  have h1 := Bf_gR_left_vendored x x
  have h2 := Bf_gR_left_vendored x (gR *ᵥ x)
  rw [gR_gR_mulVec_vendored] at h2
  simp only [Bf, Matrix.mulVec_sub, dotProduct_sub] at h1 h2 ⊢
  simp only [proj_apply_vendored, Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, dotProduct_add, smul_dotProduct,
    dotProduct_smul, smul_eq_mul]
  rw [h2, h1]
  linear_combination ((x ⬝ᵥ (aR *ᵥ x)) / 20 : ℝ) * ht

end Shells

section ShellsRoots

open Module LinearMap




theorem vR_mulVec_vendored (M : Matrix (Fin 8) (Fin 8) ℤ) (v : V) :
    vR (M *ᵥ v) = ((Int.castRingHom ℝ).mapMatrix M) *ᵥ vR v := by
  funext i
  simp [vR, Matrix.mulVec, dotProduct]

theorem Bf_vR_vendored (v w : V) : Bf (vR v) (vR w) = (ip v w : ℝ) := by
  simp only [Bf, ip, aR, ← vR_mulVec_vendored]
  simp [vR, dotProduct]

theorem gR_vR_vendored (v : V) : gR *ᵥ vR v = vR (goldE8 *ᵥ v) := (vR_mulVec_vendored goldE8 v).symm

/-- The shell formula for a root `v`: `‖E v‖² = 1 + ((1 + ⟨v, G v⟩)/5)·√5`. -/
theorem shell_formula_vendored (v : V) (hv : ip v v = 2) :
    Bf (proj (Real.sqrt 5) (vR v)) (proj (Real.sqrt 5) (vR v)) =
      1 + (1 + (ip v (goldE8 *ᵥ v) : ℝ)) / 5 * Real.sqrt 5 := by
  have h5 : Real.sqrt 5 * Real.sqrt 5 = 5 := Real.mul_self_sqrt (by norm_num)
  rw [Bf_proj_self_vendored _ h5, gR_vR_vendored, Bf_vR_vendored, Bf_vR_vendored, hv]
  push_cast
  ring

/-- The possible values of `⟨v, G v⟩` on the roots, each taken 120 times. -/
theorem roots_G_values_vendored : ∀ v ∈ roots, ip v (goldE8 *ᵥ v) = 0 ∨ ip v (goldE8 *ᵥ v) = -2 := by decide +kernel

theorem roots_G_count_zero_vendored : roots.countP (fun v => decide (ip v (goldE8 *ᵥ v) = 0)) = 120 := by decide +kernel
theorem roots_G_count_neg_two_vendored : roots.countP (fun v => decide (ip v (goldE8 *ᵥ v) = -2)) = 120 := by decide +kernel

/-- **The fold onto two shells.** The orthogonal projection of the 240 roots onto the `1/φ`-eigenspace of `G` has squared
length `1 + √5/5` for 120 roots and `1 − √5/5` for the other 120, and the first is `φ²` times the second: two shells of
120 points (the vertex count of a 600-cell) with radius ratio `φ`. -/
theorem two_shells_vendored :
    (∀ v ∈ roots, Bf (proj (Real.sqrt 5) (vR v)) (proj (Real.sqrt 5) (vR v)) = 1 + Real.sqrt 5 / 5 ∨
      Bf (proj (Real.sqrt 5) (vR v)) (proj (Real.sqrt 5) (vR v)) = 1 - Real.sqrt 5 / 5) ∧
    (1 + Real.sqrt 5 / 5 = Real.goldenRatio ^ 2 * (1 - Real.sqrt 5 / 5)) ∧ 0 < 1 - Real.sqrt 5 / 5 := by
  have h5 : Real.sqrt 5 * Real.sqrt 5 = 5 := Real.mul_self_sqrt (by norm_num)
  refine ⟨?_, ?_, ?_⟩
  · intro v hv
    rw [shell_formula_vendored v (roots_norm_two_vendored v hv)]
    rcases roots_G_values_vendored v hv with h | h
    · left; rw [h]; push_cast; ring
    · right; rw [h]; push_cast; ring
  · rw [Real.goldenRatio_sq, Real.goldenRatio]
    linear_combination (1 / 10 : ℝ) * h5
  · have : Real.sqrt 5 < 5 := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    linarith

end ShellsRoots

end RH.Connect.E8Fold
