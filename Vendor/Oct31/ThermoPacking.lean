-- VENDORED from intake/raw/plans_2026-10-31/thermo_47/Packing.lean@029fda21 (whole file; commit 029fda21, finite shell counts): the module laid out at Gate A as Plans.Oct31.ThermoPacking, minus the
-- declarations frozen in ['Def_RH_Lattice_ThermoPacking'], namespaces {'RH.Plans.GoldenDigamma': 'RH.GoldenDigamma', 'RH.Plans.Hammer.WeilCohnElkies': 'RH.Hammer.WeilCohnElkies'} applied, node theorems renamed `_vendored`.
-- Generator: scripts/pipeline/vendor.py unit40. Do not edit; regenerate.
import Mathlib
import Definitions.Def_RH_Lattice_ThermoPacking

/-!
# thermo_47 / Packing: the kissing configuration, the layers, and the hexagonal plane

Tom's packing reading of the jitterbug: cells packed FCC (`A₃ = D₃`), coordination `Z_A = 12` (the cuboctahedron), a
stack of hexagonal `A₂` layers along `[111]`, 6 in-layer + 3 above + 3 below. Everything is finite integer arithmetic.
-/

set_option maxRecDepth 100000

namespace Thermo47

open Real

/-! ### `D₃` (FCC): shells and the kissing configuration -/




theorem mem_cube_vendored (R : ℕ) (a b c : ℤ) :
    (a, b, c) ∈ cube R ↔ -(R : ℤ) ≤ a ∧ a ≤ R ∧ -(R : ℤ) ≤ b ∧ b ≤ R ∧ -(R : ℤ) ≤ c ∧ c ≤ R := by
  unfold cube
  simp only [Finset.mem_image, Finset.mem_product, Finset.mem_range, Prod.exists, Prod.mk.injEq]
  constructor
  · rintro ⟨x, y, z, ⟨hx, hy, hz⟩, rfl, rfl, rfl⟩
    omega
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    exact ⟨(a + R).toNat, (b + R).toNat, (c + R).toNat, ⟨by omega, by omega, by omega⟩, by omega, by omega, by omega⟩











theorem mem_D3shell_vendored (n : ℤ) (hn : n ≤ 15) (v : ℤ × ℤ × ℤ) :
    v ∈ D3shell n ↔ nrm v = n ∧ ssum v % 2 = 0 := by
  obtain ⟨a, b, c⟩ := v
  unfold D3shell
  rw [Finset.mem_filter, mem_cube_vendored]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨?_, h⟩
    have h1 : a ^ 2 + b ^ 2 + c ^ 2 = n := h.1
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> push_cast <;> nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c]

/-- **Theta series of `D₃ = A₃` (shell sizes of `θ = Σ q^{|v|²}`), first terms:** `1 + 12q² + 6q⁴ + 24q⁶ + 12q⁸ + 24q¹⁰ + 8q¹² + 48q¹⁴`. -/
theorem theta_D3_2_vendored : (D3shell 2).card = 12 := by decide +kernel
theorem theta_D3_4_vendored : (D3shell 4).card = 6 := by decide +kernel
theorem theta_D3_6_vendored : (D3shell 6).card = 24 := by decide +kernel
theorem theta_D3_8_vendored : (D3shell 8).card = 12 := by decide +kernel
theorem theta_D3_10_vendored : (D3shell 10).card = 24 := by decide +kernel
theorem theta_D3_12_vendored : (D3shell 12).card = 8 := by decide +kernel
theorem theta_D3_14_vendored : (D3shell 14).card = 48 := by decide +kernel
theorem theta_D3_odd_vendored : (D3shell 1).card = 0 ∧ (D3shell 3).card = 0 ∧ (D3shell 5).card = 0 := by decide +kernel




theorem D3_min_eq_cuboct_vendored : D3shell 2 = cuboct := by decide +kernel
theorem cuboct_card_vendored : cuboct.card = 12 := by decide +kernel

/-- **Kissing configuration.** Distinct minimal vectors have inner product `≤ 1 = |v|²/2`, i.e. angle `≥ 60°`: unit spheres
at the 12 points touch the central sphere and do not overlap (`Z_A = 12`). -/
theorem cuboct_kissing_vendored : ∀ v ∈ cuboct, ∀ w ∈ cuboct, v ≠ w → inner v w ≤ 1 := by decide +kernel

/-- Contacts between neighbours of the central sphere: each vertex of the cuboctahedron touches exactly 4 others
(inner product `1`), the cuboctahedron has `12·4/2 = 24` edges. -/
theorem cuboct_edges_vendored : ((cuboct.product cuboct).filter (fun p => inner p.1 p.2 = 1)).card = 48 := by decide +kernel

/-! ### The layers along `[111]`: 6 in the plane, 3 above, 3 below -/




theorem layers_of_min_vendored :
    (layer 2 0).card = 6 ∧ (layer 2 2).card = 3 ∧ (layer 2 (-2)).card = 3 ∧
    ((D3shell 2).filter (fun v => ssum v ≠ 0 ∧ ssum v ≠ 2 ∧ ssum v ≠ -2)).card = 0 := by
  decide +kernel

/-- **(i) The in-plane share of the kissing number: `K₂/K₃ = 6/12 = 1/2`** (6 contacts in the hexagonal layer, 3 + 3 in the
layers above and below). -/
theorem in_plane_share_vendored : (layer 2 0).card * 2 = (D3shell 2).card ∧ (layer 2 2).card + (layer 2 (-2)).card = (layer 2 0).card := by
  refine ⟨by decide +kernel, by decide +kernel⟩

/-- Layer tables for the next shells (heights `s = Σ vᵢ`): norm 4: `3 + 3` at `s = ±2`; norm 6: `3,6,6,6,3` at
`s = −4,−2,0,2,4`; norm 8: `3,6,3` at `s = −4,0,4`. -/
theorem layer_tables_4_vendored : (layer 4 2).card = 3 ∧ (layer 4 (-2)).card = 3 ∧ (layer 4 0).card = 0 := by decide +kernel
theorem layer_tables_6_vendored : (layer 6 4).card = 3 ∧ (layer 6 2).card = 6 ∧ (layer 6 0).card = 6 ∧ (layer 6 (-2)).card = 6 ∧ (layer 6 (-4)).card = 3 := by decide +kernel
theorem layer_tables_8_vendored : (layer 8 4).card = 3 ∧ (layer 8 0).card = 6 ∧ (layer 8 (-4)).card = 3 := by decide +kernel

/-- The in-layer (planar) norm: `3|v|² − s² = (x−y)² + (y−z)² + (z−x)²`, an integer-valued quadratic form on the layer. -/
theorem planar3_vendored (v : ℤ × ℤ × ℤ) :
    3 * nrm v - (ssum v) ^ 2 = (v.1 - v.2.1) ^ 2 + (v.2.1 - v.2.2) ^ 2 + (v.2.2 - v.1) ^ 2 := by
  simp only [nrm, ssum]; ring

/-- **ABC stacking has period three layers**: translation by `(2,2,2)` (normal to the layers) maps the layer at height `s` to
the layer at height `s + 6` and preserves the planar norm; so the in-plane structure repeats every 3 layers (`s ∈ 2ℤ`). -/
theorem shift_layer_vendored (v : ℤ × ℤ × ℤ) :
    ssum (v.1 + 2, v.2.1 + 2, v.2.2 + 2) = ssum v + 6 ∧
    3 * nrm (v.1 + 2, v.2.1 + 2, v.2.2 + 2) - (ssum (v.1 + 2, v.2.1 + 2, v.2.2 + 2)) ^ 2 = 3 * nrm v - (ssum v) ^ 2 := by
  constructor <;> (simp only [nrm, ssum]; ring)

/-- The plane `Σ vᵢ = 0` is `A₂`: `(a, b) ↦ (a, b, −a−b)` has norm `2 (a² + ab + b²)`. -/
theorem layer0_is_A2_vendored (a b : ℤ) : nrm (a, b, -a - b) = 2 * (a ^ 2 + a * b + b ^ 2) ∧ ssum (a, b, -a - b) = 0 := by
  constructor <;> (simp only [nrm, ssum]; ring)

/-! ### `A₂ = ℤ[ω]`: the hexagonal Epstein form `x² + xy + y²` -/




theorem mem_sqbox_vendored (R : ℕ) (a b : ℤ) : (a, b) ∈ sqbox R ↔ -(R : ℤ) ≤ a ∧ a ≤ R ∧ -(R : ℤ) ≤ b ∧ b ≤ R := by
  unfold sqbox
  simp only [Finset.mem_image, Finset.mem_product, Finset.mem_range, Prod.exists, Prod.mk.injEq]
  constructor
  · rintro ⟨x, y, ⟨hx, hy⟩, rfl, rfl⟩
    omega
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨(a + R).toNat, (b + R).toNat, ⟨by omega, by omega⟩, by omega, by omega⟩







theorem mem_A2shell_vendored (n : ℤ) (hn : n ≤ 13) (p : ℤ × ℤ) : p ∈ A2shell n ↔ Nhex p = n := by
  obtain ⟨a, b⟩ := p
  unfold A2shell
  rw [Finset.mem_filter, mem_sqbox_vendored]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨?_, h⟩
    have h1 : a ^ 2 + a * b + b ^ 2 = n := h
    refine ⟨?_, ?_, ?_, ?_⟩ <;> push_cast <;> nlinarith [sq_nonneg (2 * a + b), sq_nonneg (2 * b + a), sq_nonneg a, sq_nonneg b]




/-- **(ii) Theta series of `A₂`:** `1 + 6q + 6q³ + 6q⁴ + 12q⁷ + 6q⁹ + 6q¹² + 12q¹³ + …` (shells 1, 3, 4, 7, 9, 12, 13), and the
first 13 coefficients agree with `6 Σ_{d | n} χ₋₃(d)` — the coefficients of `6 ζ(s) L(s, χ₋₃)`. -/
theorem theta_A2_1_vendored : (A2shell 1).card = 6 := by decide +kernel
theorem theta_A2_3_vendored : (A2shell 3).card = 6 := by decide +kernel
theorem theta_A2_4_vendored : (A2shell 4).card = 6 := by decide +kernel
theorem theta_A2_7_vendored : (A2shell 7).card = 12 := by decide +kernel
theorem theta_A2_9_vendored : (A2shell 9).card = 6 := by decide +kernel
theorem theta_A2_12_vendored : (A2shell 12).card = 6 := by decide +kernel
theorem theta_A2_13_vendored : (A2shell 13).card = 12 := by decide +kernel
theorem theta_A2_zero_vendored : (A2shell 2).card = 0 ∧ (A2shell 5).card = 0 ∧ (A2shell 6).card = 0 ∧ (A2shell 8).card = 0 := by decide +kernel

theorem theta_A2_dirichlet_vendored :
    ∀ n ∈ Finset.Icc 1 13, ((A2shell n).card : ℤ) = 6 * ∑ d ∈ Nat.divisors n.toNat, chi3 d := by
  decide +kernel








theorem enorm_mul_vendored (z w : ℤ × ℤ) : enorm (emul z w) = enorm z * enorm w := by
  unfold enorm emul; simp only; ring

theorem emul_conj_vendored (z : ℤ × ℤ) : emul z (econj z) = (enorm z, 0) := by
  unfold emul econj enorm; ext <;> simp <;> ring

theorem enorm_nonneg_vendored (z : ℤ × ℤ) : 0 ≤ enorm z := by
  unfold enorm; nlinarith [sq_nonneg (2 * z.1 - z.2), sq_nonneg z.2]

/-- `z` is a unit of `ℤ[ω]` (has an inverse for `emul`) iff `N(z) = 1`. -/
theorem eunit_iff_vendored (z : ℤ × ℤ) : (∃ w, emul z w = (1, 0)) ↔ enorm z = 1 := by
  constructor
  · rintro ⟨w, hw⟩
    have := enorm_mul_vendored z w
    rw [hw] at this
    have h1 : enorm (1, 0) = 1 := by decide
    rw [h1] at this
    exact Int.eq_one_of_mul_eq_one_right (enorm_nonneg_vendored z) this.symm
  · intro h
    refine ⟨econj z, ?_⟩
    rw [emul_conj_vendored, h]




theorem eunits_mem_vendored (z : ℤ × ℤ) : z ∈ eunits ↔ enorm z = 1 := by
  obtain ⟨a, b⟩ := z
  unfold eunits
  rw [Finset.mem_filter, mem_sqbox_vendored]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨?_, h⟩
    have h1 : a ^ 2 - a * b + b ^ 2 = 1 := h
    refine ⟨?_, ?_, ?_, ?_⟩ <;> push_cast <;> nlinarith [sq_nonneg (2 * a - b), sq_nonneg (2 * b - a), sq_nonneg a, sq_nonneg b]

/-- **The unit group of `ℤ[ω]` has 6 elements** (`±1, ±ω, ±ω²`): this is the `6` in `Z_{A₂}(s) = 6 ζ(s) L(s, χ₋₃)`, and equals
the kissing number of `A₂`: `|A2shell 1| = 6`. -/
theorem eunits_card_vendored : eunits.card = 6 := by decide +kernel
theorem units_eq_min_vectors_vendored : eunits.card = (A2shell 1).card := by decide +kernel

/-- The in-plane minimal vectors of `D₃` correspond to the units: `|layer 2 0| = |ℤ[ω]^×| = 6`. -/
theorem layer0_card_eq_units_vendored : (layer 2 0).card = eunits.card := by decide +kernel

/-! ### Other lattices on the jitterbug's path: the square layer and the octahedron -/



theorem square_kissing_vendored : ((sqbox 1).filter (fun p => Nsq p = 1)).card = 4 := by decide +kernel



theorem octahedron_card_vendored : (Z3shell 1).card = 6 ∧ (Z3shell 2).card = 12 ∧ Z3shell 2 = D3shell 2 := by
  decide +kernel

/-! ### The icosahedral stage: a kissing configuration with an irrational Gram matrix -/

section Ico
open Real

/-- Vertices `(0, ±1, ±φ)` (and cyclic permutations). Squared norm `1 + φ² = φ + 2`; neighbours `(0,1,φ)`, `(0,−1,φ)`
have inner product `φ² − 1 = φ`; `(0,1,φ)`, `(1,φ,0)` also have inner product `φ`. -/
theorem ico_norm_vendored : (1 : ℝ) ^ 2 + goldenRatio ^ 2 = goldenRatio + 2 := by rw [goldenRatio_sq]; ring
theorem ico_inner_edge_vendored : (0 : ℝ) * 0 + 1 * (-1) + goldenRatio * goldenRatio = goldenRatio := by
  nlinarith [goldenRatio_sq]
theorem ico_inner_edge'_vendored : (0 : ℝ) * 1 + 1 * goldenRatio + goldenRatio * 0 = goldenRatio := by ring

/-- `cos² (edge angle) = φ² / (φ+2)² = 1/5`: the edge angle is `arccos (1/√5) ≈ 63.43° > 60°`: a kissing configuration
with slack (`2 φ < φ + 2`). -/
theorem ico_cos_sq_vendored : (goldenRatio + 2) ^ 2 = 5 * goldenRatio ^ 2 := by nlinarith [goldenRatio_sq]
theorem ico_slack_vendored : 2 * goldenRatio < goldenRatio + 2 := by linarith [goldenRatio_lt_two]

/-- The Gram matrix of the icosahedron contains an irrational entry, in contrast with the cuboctahedron (all entries in `ℤ`):
the `ℤ`-span of the 12 vertices is not a lattice with a rational quadratic form. -/
theorem ico_inner_irrational_vendored : Irrational goldenRatio := goldenRatio_irrational

end Ico

end Thermo47
