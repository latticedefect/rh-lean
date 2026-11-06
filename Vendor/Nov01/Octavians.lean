-- VENDORED from intake/raw/plans_2026-11-01/connect_groups/Octavians.lean@3fa75e06 (whole file; commit 3fa75e06, octavians, the 240 E8 roots): the module laid out at Gate A as Plans.Nov01.Octavians, minus the
-- declarations frozen in ['Def_RH_Lattice_Octavians'], namespaces {'RH.Plans.GoldenDigamma': 'RH.GoldenDigamma', 'RH.Plans.Hammer.WeilCohnElkies': 'RH.Hammer.WeilCohnElkies'} applied, node theorems renamed `_vendored`.
-- Generator: scripts/pipeline/vendor.py unit40. Do not edit; regenerate.
import Mathlib
import Definitions.Def_RH_Lattice_Octavians

/-!
# The octonions of the thesis, the 240 unit octavians, and the E₈ Coxeter element (connect_groups, 2026-11-01)
Tom: "we have all the cayley dixon algebra as well", "so not what was copied, what is in the thesis".

**Source.** The thesis's octonion Lean is the 7-dimensional cross product on `Im 𝕆` built from the seven oriented Fano
triples: `new-physics/thesis_final/16_riemann_hypothesis/external/sphere_eversion_s6_2026_09_12/SphereEversion/Global/
OctonionicCrossProduct.lean` (Lean 4.28; bilinear, alternating, orthogonal, Lagrange identity `‖x×y‖² = ‖x‖²‖y‖² − ⟪x,y⟫²`),
used for the S⁶ eversion (`16_riemann_hypothesis/S6_OCTONIONIC_EVERSION_LEAN_2026-09-13.md`); and the integer
dimension tables in `thesis_final/lean/Framework/Substrate/{FanoOctonion,G2AsOctonionAutomorphism,MagicSquareColumn}.lean`,
`Cascade/E8H4GoldenFold.lean` (identities among numerals: `168 = 8·3·7`, `[1,2,4,8]`, `[24,48,120]`, `7·H₄ mod 30`), which
build no algebra. The octavian *ring* appears only in Sage (`11_qm_brandt_arithmetic/sage/78*_octavian*.sage`), not in Lean.

**This file** makes the algebra: `Oct R` with the product `(a, x)(b, y) = (ab − x·y, a y + b x + x × y)` using exactly the
thesis's `cross` (coordinates `x₁..x₇` = its `0..6`), and proves
* `normSq_mul_vendored`: `N(xy) = N(x) N(y)` over any commutative ring (the 8-square identity, from the Lagrange identity);
* the Fano plane of `cross` (7 lines, every pair on one line) and `|Aut| = 168` of its automorphism group (kernel);
* `not_assoc_vendored`: not associative; a quaternion line `{x₁,x₂,x₃}` embeds Mathlib's `ℍ[R]` multiplicatively (`ofQuat_mul_vendored`);
* `Omega`: **240 unit octavians** (doubled coordinates; found by closing `±eᵢ` and `½(1+x₁+x₂+x₄)` under the product):
  all of norm 1 (closure under the product of all 57 600 pairs was verified in Python only: the kernel check exceeds the heartbeat
  limit; Lean proves instead that their `ℤ`-span `L` is a ring, `lattice_ring_vendored`), inner products `2⟨u,v⟩ ∈ ℤ` with distribution `1, 56, 126, 56, 1` for every `u`
  (the E₈ root system), three of the seven quaternion lines carry 24 of them (the Hurwitz units, `2T`), the others 8 (`Q₈`);
* simple roots `b₀..b₇ ∈ Ω` with Gram matrix exactly the E₈ Cartan matrix; every element of `Ω` has integral coordinates; and
  **the Coxeter element `coxE8` permutes `Ω` with every orbit of size exactly 30** (8 orbits).
Mathlib only; kernel certificates; no `so-rry`. Intake (not built).
-/

open Matrix

namespace RH.Connect.Octavians




namespace Oct

section Ring
variable {R : Type*} [CommRing R]













/-- **The eight-square identity**: the norm is multiplicative (the octonions are a composition algebra). -/
theorem normSq_mul_vendored (x y : Oct R) : normSq (mul x y) = normSq x * normSq y := by
  simp only [normSq, mul]; ring

theorem mul_conj_self_vendored (x : Oct R) : mul x (conj x) = ⟨normSq x, 0, 0, 0, 0, 0, 0, 0⟩ := by
  simp only [mul, conj, normSq]; ext <;> simp <;> ring

/-- Alternativity (the weak associativity of 𝕆): `x (x y) = (x x) y`. -/
theorem alternative_left_vendored (x y : Oct R) : mul x (mul x y) = mul (mul x x) y := by
  simp only [mul]; congr 1 <;> ring

end Ring




/-- **Not associative**: `(e₁ e₃) e₄ ≠ e₁ (e₃ e₄)`. -/
theorem not_assoc_vendored : mul (mul (e 1) (e 3)) (e 4) ≠ mul (e 1) (mul (e 3) (e 4)) := by decide +kernel

end Oct




/-! ## The quaternion line `{x₁, x₂, x₃}` is Mathlib's `ℍ[R]` -/




open scoped Quaternion in
/-- The thesis's octonion product restricts to Hamilton's product on that line. -/
theorem ofQuat_mul_vendored {R : Type*} [CommRing R] (p q : ℍ[R]) : ofQuat (p * q) = Oct.mul (ofQuat p) (ofQuat q) := by
  simp only [ofQuat, Oct.mul]; ext <;> simp <;> ring

/-! ## The Fano plane of the cross product -/







/-- Every pair of distinct points lies on exactly one line. -/
theorem fano_pairs_vendored : ∀ i j : Fin 7, i ≠ j → (fanoLines.filter (fun l => i ∈ l ∧ j ∈ l)).length = 1 := by
  decide +kernel




/-- **The product of two imaginary units is `±` the third point of their Fano line.** -/
theorem product_on_lines_vendored : ∀ i j : Fin 7, i ≠ j → ∀ k : Fin 7, thirdPoint i j = some k →
    (Oct.mul (eI i) (eI j) = eI k ∨ Oct.mul (eI i) (eI j) = (eI k).neg) := by
  decide +kernel

/-- `eᵢ² = −1`. -/
theorem eI_sq_vendored : ∀ i : Fin 7, Oct.mul (eI i) (eI i) = (Oct.e 0).neg := by decide +kernel




/-- **`|Aut(Fano)| = 168 = |PSL₂(𝔽₇)| = |GL₃(𝔽₂)|`** — the automorphism group of this Fano plane, counted by kernel. -/
theorem fano_aut_card_vendored :
    (Finset.univ.filter (fun σ : Equiv.Perm (Fin 7) => ∀ l ∈ lineSets, l.map σ.toEmbedding ∈ lineSets)).card = 168 := by
  decide +kernel

/-! ## The 240 unit octavians -/




theorem Omega_length_vendored : Omega.length = 240 := by decide +kernel
theorem Omega_nodup_vendored : Omega.Nodup := by decide +kernel

/-- Every element has doubled norm `4` (norm 1). -/
theorem Omega_norm_vendored : ∀ u ∈ Omega, Oct.normSq u = 4 := by decide +kernel




/-- All pairings are even: `2⟨u,v⟩ ∈ ℤ` (an integral lattice). -/
theorem Omega_integral_vendored : ∀ u ∈ Omega, ∀ v ∈ Omega, Oct.dot u v % 2 = 0 := by decide +kernel




/-- **The E₈ root system**: for every `u`, the pairings `⟨u, v⟩` (in the E₈ normalisation `2⟨,⟩`) take the values
`2, 1, 0, −1, −2` exactly `1, 56, 126, 56, 1` times. -/
theorem Omega_e8_distribution_vendored : ∀ u ∈ Omega,
    [(pairings u).count 2, (pairings u).count 1, (pairings u).count 0, (pairings u).count (-1), (pairings u).count (-2)] =
      [1, 56, 126, 56, 1] := by
  decide +kernel




/-- **Three of the seven quaternion lines carry 24 unit octavians (the Hurwitz units, `2T`), the other four carry 8 (`Q₈`).**
`24 = |2T|` is the automorphism group of the supersingular curve over `𝔽₂` and the Eichler mass `1/24 = (2 − 1)/24`. -/
theorem Omega_quaternion_lines_vendored : fanoLines.map (fun l => (Omega.filter (OnLine l)).length) = [8, 8, 24, 8, 24, 24, 8] := by
  decide +kernel

/-! ## The Coxeter element acts on the 240 units -/


















theorem simple_mem_vendored : ∀ i, simpleRoots i ∈ Omega := by decide +kernel
theorem simple_gram_vendored : ∀ i j, Oct.dot (simpleRoots i) (simpleRoots j) = 2 * cartanE8 i j := by decide +kernel







/-- **Every unit octavian is an integral combination of the simple roots** (the E₈ lattice). -/
theorem coords_roundtrip_vendored : ∀ u ∈ Omega, fromCoords (coords u) = u := by decide +kernel




/-- **The E₈ Coxeter element permutes the 240 unit octavians.** -/
theorem coxAct_mem_vendored : ∀ u ∈ Omega, coxAct u ∈ Omega := by decide +kernel

/-- **Every orbit has size exactly 30 = h** (so there are `240/30 = 8 = rank` orbits). Checked on coordinate vectors with the
matrix powers `C⁶, C¹⁰, C¹⁵, C³⁰`. -/
theorem coxAct_orbits_vendored : ∀ u ∈ Omega,
    (coxE8 ^ 30) *ᵥ coords u = coords u ∧ (coxE8 ^ 6) *ᵥ coords u ≠ coords u ∧ (coxE8 ^ 10) *ᵥ coords u ≠ coords u ∧
      (coxE8 ^ 15) *ᵥ coords u ≠ coords u := by
  decide +kernel

/-- **`L = ℤ`-span of the simple roots is a ring** (the octavian order): every product of two simple roots, halved, is again an
integral combination of the simple roots. By bilinearity `L · L ⊆ L`. -/
theorem lattice_ring_vendored : ∀ i j, ∃ w, halfMul (simpleRoots i) (simpleRoots j) = some w ∧ fromCoords (coords w) = w := by
  have h : ∀ i j : Fin 8, (match halfMul (simpleRoots i) (simpleRoots j) with
      | some w => decide (fromCoords (coords w) = w) | none => false) = true := by decide +kernel
  intro i j
  have h2 := h i j
  cases hm : halfMul (simpleRoots i) (simpleRoots j) with
  | none => rw [hm] at h2; simp at h2
  | some w => rw [hm] at h2; exact ⟨w, rfl, by simpa using h2⟩

end RH.Connect.Octavians
