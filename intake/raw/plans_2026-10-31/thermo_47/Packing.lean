import Mathlib

/-!
# thermo_47 / Packing: the kissing configuration, the layers, and the hexagonal plane

Tom's packing reading of the jitterbug: cells packed FCC (`A₃ = D₃`), coordination `Z_A = 12` (the cuboctahedron), a
stack of hexagonal `A₂` layers along `[111]`, 6 in-layer + 3 above + 3 below. Everything is finite integer arithmetic.
-/

set_option maxRecDepth 100000

namespace Thermo47

open Real

/-! ### `D₃` (FCC): shells and the kissing configuration -/

/-- The cube `[-R, R]³`, built from `range` so that it computes. -/
def cube (R : ℕ) : Finset (ℤ × ℤ × ℤ) :=
  ((Finset.range (2 * R + 1)) ×ˢ (Finset.range (2 * R + 1)) ×ˢ (Finset.range (2 * R + 1))).image
    (fun x => ((x.1 : ℤ) - R, (x.2.1 : ℤ) - R, (x.2.2 : ℤ) - R))

theorem mem_cube (R : ℕ) (a b c : ℤ) :
    (a, b, c) ∈ cube R ↔ -(R : ℤ) ≤ a ∧ a ≤ R ∧ -(R : ℤ) ≤ b ∧ b ≤ R ∧ -(R : ℤ) ≤ c ∧ c ≤ R := by
  unfold cube
  simp only [Finset.mem_image, Finset.mem_product, Finset.mem_range, Prod.exists, Prod.mk.injEq]
  constructor
  · rintro ⟨x, y, z, ⟨hx, hy, hz⟩, rfl, rfl, rfl⟩
    omega
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    exact ⟨(a + R).toNat, (b + R).toNat, (c + R).toNat, ⟨by omega, by omega, by omega⟩, by omega, by omega, by omega⟩

def nrm (v : ℤ × ℤ × ℤ) : ℤ := v.1 ^ 2 + v.2.1 ^ 2 + v.2.2 ^ 2
def ssum (v : ℤ × ℤ × ℤ) : ℤ := v.1 + v.2.1 + v.2.2
def inner (v w : ℤ × ℤ × ℤ) : ℤ := v.1 * w.1 + v.2.1 * w.2.1 + v.2.2 * w.2.2

/-- Vectors of `D₃ = {v ∈ ℤ³ : Σ vᵢ even}` of squared norm `n` (searched in `[-3,3]³`, which holds every vector of norm ≤ 15). -/
def D3shell (n : ℤ) : Finset (ℤ × ℤ × ℤ) := (cube 3).filter (fun v => nrm v = n ∧ ssum v % 2 = 0)

theorem mem_D3shell (n : ℤ) (hn : n ≤ 15) (v : ℤ × ℤ × ℤ) :
    v ∈ D3shell n ↔ nrm v = n ∧ ssum v % 2 = 0 := by
  obtain ⟨a, b, c⟩ := v
  unfold D3shell
  rw [Finset.mem_filter, mem_cube]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨?_, h⟩
    have h1 : a ^ 2 + b ^ 2 + c ^ 2 = n := h.1
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> push_cast <;> nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c]

/-- **Theta series of `D₃ = A₃` (shell sizes of `θ = Σ q^{|v|²}`), first terms:** `1 + 12q² + 6q⁴ + 24q⁶ + 12q⁸ + 24q¹⁰ + 8q¹² + 48q¹⁴`. -/
theorem theta_D3_2 : (D3shell 2).card = 12 := by decide +kernel
theorem theta_D3_4 : (D3shell 4).card = 6 := by decide +kernel
theorem theta_D3_6 : (D3shell 6).card = 24 := by decide +kernel
theorem theta_D3_8 : (D3shell 8).card = 12 := by decide +kernel
theorem theta_D3_10 : (D3shell 10).card = 24 := by decide +kernel
theorem theta_D3_12 : (D3shell 12).card = 8 := by decide +kernel
theorem theta_D3_14 : (D3shell 14).card = 48 := by decide +kernel
theorem theta_D3_odd : (D3shell 1).card = 0 ∧ (D3shell 3).card = 0 ∧ (D3shell 5).card = 0 := by decide +kernel

/-- The 12 minimal vectors of `D₃` are exactly `±eᵢ ± eⱼ`, the vertices of the cuboctahedron. -/
def cuboct : Finset (ℤ × ℤ × ℤ) :=
  {(1, 1, 0), (1, -1, 0), (-1, 1, 0), (-1, -1, 0), (1, 0, 1), (1, 0, -1), (-1, 0, 1), (-1, 0, -1),
   (0, 1, 1), (0, 1, -1), (0, -1, 1), (0, -1, -1)}

theorem D3_min_eq_cuboct : D3shell 2 = cuboct := by decide +kernel
theorem cuboct_card : cuboct.card = 12 := by decide +kernel

/-- **Kissing configuration.** Distinct minimal vectors have inner product `≤ 1 = |v|²/2`, i.e. angle `≥ 60°`: unit spheres
at the 12 points touch the central sphere and do not overlap (`Z_A = 12`). -/
theorem cuboct_kissing : ∀ v ∈ cuboct, ∀ w ∈ cuboct, v ≠ w → inner v w ≤ 1 := by decide +kernel

/-- Contacts between neighbours of the central sphere: each vertex of the cuboctahedron touches exactly 4 others
(inner product `1`), the cuboctahedron has `12·4/2 = 24` edges. -/
theorem cuboct_edges : ((cuboct.product cuboct).filter (fun p => inner p.1 p.2 = 1)).card = 48 := by decide +kernel

/-! ### The layers along `[111]`: 6 in the plane, 3 above, 3 below -/

def layer (n s : ℤ) : Finset (ℤ × ℤ × ℤ) := (D3shell n).filter (fun v => ssum v = s)

theorem layers_of_min :
    (layer 2 0).card = 6 ∧ (layer 2 2).card = 3 ∧ (layer 2 (-2)).card = 3 ∧
    ((D3shell 2).filter (fun v => ssum v ≠ 0 ∧ ssum v ≠ 2 ∧ ssum v ≠ -2)).card = 0 := by
  decide +kernel

/-- **(i) The in-plane share of the kissing number: `K₂/K₃ = 6/12 = 1/2`** (6 contacts in the hexagonal layer, 3 + 3 in the
layers above and below). -/
theorem in_plane_share : (layer 2 0).card * 2 = (D3shell 2).card ∧ (layer 2 2).card + (layer 2 (-2)).card = (layer 2 0).card := by
  refine ⟨by decide +kernel, by decide +kernel⟩

/-- Layer tables for the next shells (heights `s = Σ vᵢ`): norm 4: `3 + 3` at `s = ±2`; norm 6: `3,6,6,6,3` at
`s = −4,−2,0,2,4`; norm 8: `3,6,3` at `s = −4,0,4`. -/
theorem layer_tables_4 : (layer 4 2).card = 3 ∧ (layer 4 (-2)).card = 3 ∧ (layer 4 0).card = 0 := by decide +kernel
theorem layer_tables_6 : (layer 6 4).card = 3 ∧ (layer 6 2).card = 6 ∧ (layer 6 0).card = 6 ∧ (layer 6 (-2)).card = 6 ∧ (layer 6 (-4)).card = 3 := by decide +kernel
theorem layer_tables_8 : (layer 8 4).card = 3 ∧ (layer 8 0).card = 6 ∧ (layer 8 (-4)).card = 3 := by decide +kernel

/-- The in-layer (planar) norm: `3|v|² − s² = (x−y)² + (y−z)² + (z−x)²`, an integer-valued quadratic form on the layer. -/
theorem planar3 (v : ℤ × ℤ × ℤ) :
    3 * nrm v - (ssum v) ^ 2 = (v.1 - v.2.1) ^ 2 + (v.2.1 - v.2.2) ^ 2 + (v.2.2 - v.1) ^ 2 := by
  simp only [nrm, ssum]; ring

/-- **ABC stacking has period three layers**: translation by `(2,2,2)` (normal to the layers) maps the layer at height `s` to
the layer at height `s + 6` and preserves the planar norm; so the in-plane structure repeats every 3 layers (`s ∈ 2ℤ`). -/
theorem shift_layer (v : ℤ × ℤ × ℤ) :
    ssum (v.1 + 2, v.2.1 + 2, v.2.2 + 2) = ssum v + 6 ∧
    3 * nrm (v.1 + 2, v.2.1 + 2, v.2.2 + 2) - (ssum (v.1 + 2, v.2.1 + 2, v.2.2 + 2)) ^ 2 = 3 * nrm v - (ssum v) ^ 2 := by
  constructor <;> (simp only [nrm, ssum]; ring)

/-- The plane `Σ vᵢ = 0` is `A₂`: `(a, b) ↦ (a, b, −a−b)` has norm `2 (a² + ab + b²)`. -/
theorem layer0_is_A2 (a b : ℤ) : nrm (a, b, -a - b) = 2 * (a ^ 2 + a * b + b ^ 2) ∧ ssum (a, b, -a - b) = 0 := by
  constructor <;> (simp only [nrm, ssum]; ring)

/-! ### `A₂ = ℤ[ω]`: the hexagonal Epstein form `x² + xy + y²` -/

def sqbox (R : ℕ) : Finset (ℤ × ℤ) :=
  ((Finset.range (2 * R + 1)) ×ˢ (Finset.range (2 * R + 1))).image (fun x => ((x.1 : ℤ) - R, (x.2 : ℤ) - R))

theorem mem_sqbox (R : ℕ) (a b : ℤ) : (a, b) ∈ sqbox R ↔ -(R : ℤ) ≤ a ∧ a ≤ R ∧ -(R : ℤ) ≤ b ∧ b ≤ R := by
  unfold sqbox
  simp only [Finset.mem_image, Finset.mem_product, Finset.mem_range, Prod.exists, Prod.mk.injEq]
  constructor
  · rintro ⟨x, y, ⟨hx, hy⟩, rfl, rfl⟩
    omega
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨(a + R).toNat, (b + R).toNat, ⟨by omega, by omega⟩, by omega, by omega⟩

/-- The Eisenstein/hexagonal norm form (the receipt's `Q₁`). -/
def Nhex (p : ℤ × ℤ) : ℤ := p.1 ^ 2 + p.1 * p.2 + p.2 ^ 2

def A2shell (n : ℤ) : Finset (ℤ × ℤ) := (sqbox 4).filter (fun p => Nhex p = n)

theorem mem_A2shell (n : ℤ) (hn : n ≤ 13) (p : ℤ × ℤ) : p ∈ A2shell n ↔ Nhex p = n := by
  obtain ⟨a, b⟩ := p
  unfold A2shell
  rw [Finset.mem_filter, mem_sqbox]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨?_, h⟩
    have h1 : a ^ 2 + a * b + b ^ 2 = n := h
    refine ⟨?_, ?_, ?_, ?_⟩ <;> push_cast <;> nlinarith [sq_nonneg (2 * a + b), sq_nonneg (2 * b + a), sq_nonneg a, sq_nonneg b]

/-- Dirichlet character mod 3. -/
def chi3 (d : ℕ) : ℤ := if d % 3 = 0 then 0 else if d % 3 = 1 then 1 else -1

/-- **(ii) Theta series of `A₂`:** `1 + 6q + 6q³ + 6q⁴ + 12q⁷ + 6q⁹ + 6q¹² + 12q¹³ + …` (shells 1, 3, 4, 7, 9, 12, 13), and the
first 13 coefficients agree with `6 Σ_{d | n} χ₋₃(d)` — the coefficients of `6 ζ(s) L(s, χ₋₃)`. -/
theorem theta_A2_1 : (A2shell 1).card = 6 := by decide +kernel
theorem theta_A2_3 : (A2shell 3).card = 6 := by decide +kernel
theorem theta_A2_4 : (A2shell 4).card = 6 := by decide +kernel
theorem theta_A2_7 : (A2shell 7).card = 12 := by decide +kernel
theorem theta_A2_9 : (A2shell 9).card = 6 := by decide +kernel
theorem theta_A2_12 : (A2shell 12).card = 6 := by decide +kernel
theorem theta_A2_13 : (A2shell 13).card = 12 := by decide +kernel
theorem theta_A2_zero : (A2shell 2).card = 0 ∧ (A2shell 5).card = 0 ∧ (A2shell 6).card = 0 ∧ (A2shell 8).card = 0 := by decide +kernel

theorem theta_A2_dirichlet :
    ∀ n ∈ Finset.Icc 1 13, ((A2shell n).card : ℤ) = 6 * ∑ d ∈ Nat.divisors n.toNat, chi3 d := by
  decide +kernel

/-- Eisenstein integers `x + yω` (`ω² = −1 − ω`) as pairs. -/
def emul (z w : ℤ × ℤ) : ℤ × ℤ := (z.1 * w.1 - z.2 * w.2, z.1 * w.2 + z.2 * w.1 - z.2 * w.2)
def econj (z : ℤ × ℤ) : ℤ × ℤ := (z.1 - z.2, -z.2)
def enorm (z : ℤ × ℤ) : ℤ := z.1 ^ 2 - z.1 * z.2 + z.2 ^ 2

theorem enorm_mul (z w : ℤ × ℤ) : enorm (emul z w) = enorm z * enorm w := by
  unfold enorm emul; simp only; ring

theorem emul_conj (z : ℤ × ℤ) : emul z (econj z) = (enorm z, 0) := by
  unfold emul econj enorm; ext <;> simp <;> ring

theorem enorm_nonneg (z : ℤ × ℤ) : 0 ≤ enorm z := by
  unfold enorm; nlinarith [sq_nonneg (2 * z.1 - z.2), sq_nonneg z.2]

/-- `z` is a unit of `ℤ[ω]` (has an inverse for `emul`) iff `N(z) = 1`. -/
theorem eunit_iff (z : ℤ × ℤ) : (∃ w, emul z w = (1, 0)) ↔ enorm z = 1 := by
  constructor
  · rintro ⟨w, hw⟩
    have := enorm_mul z w
    rw [hw] at this
    have h1 : enorm (1, 0) = 1 := by decide
    rw [h1] at this
    exact Int.eq_one_of_mul_eq_one_right (enorm_nonneg z) this.symm
  · intro h
    refine ⟨econj z, ?_⟩
    rw [emul_conj, h]

def eunits : Finset (ℤ × ℤ) := (sqbox 2).filter (fun z => enorm z = 1)

theorem eunits_mem (z : ℤ × ℤ) : z ∈ eunits ↔ enorm z = 1 := by
  obtain ⟨a, b⟩ := z
  unfold eunits
  rw [Finset.mem_filter, mem_sqbox]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨?_, h⟩
    have h1 : a ^ 2 - a * b + b ^ 2 = 1 := h
    refine ⟨?_, ?_, ?_, ?_⟩ <;> push_cast <;> nlinarith [sq_nonneg (2 * a - b), sq_nonneg (2 * b - a), sq_nonneg a, sq_nonneg b]

/-- **The unit group of `ℤ[ω]` has 6 elements** (`±1, ±ω, ±ω²`): this is the `6` in `Z_{A₂}(s) = 6 ζ(s) L(s, χ₋₃)`, and equals
the kissing number of `A₂`: `|A2shell 1| = 6`. -/
theorem eunits_card : eunits.card = 6 := by decide +kernel
theorem units_eq_min_vectors : eunits.card = (A2shell 1).card := by decide +kernel

/-- The in-plane minimal vectors of `D₃` correspond to the units: `|layer 2 0| = |ℤ[ω]^×| = 6`. -/
theorem layer0_card_eq_units : (layer 2 0).card = eunits.card := by decide +kernel

/-! ### Other lattices on the jitterbug's path: the square layer and the octahedron -/

/-- The square lattice's kissing number is 4 (receipt `r_Q(1) = 4` for `t ≠ 1`), the hexagonal's is 6: the kissing number moves
(4 → 6) while the functional-equation centre of the Epstein zeta of any rank-2 lattice stays at `1/2`. -/
def Nsq (p : ℤ × ℤ) : ℤ := p.1 ^ 2 + p.2 ^ 2
theorem square_kissing : ((sqbox 1).filter (fun p => Nsq p = 1)).card = 4 := by decide +kernel

/-- The octahedron: the 6 vectors `±eᵢ` (norm 1 in `ℤ³`). Each doubled gives 12 points, the collapsed cuboctahedron. -/
def Z3shell (n : ℤ) : Finset (ℤ × ℤ × ℤ) := (cube 3).filter (fun v => nrm v = n)
theorem octahedron_card : (Z3shell 1).card = 6 ∧ (Z3shell 2).card = 12 ∧ Z3shell 2 = D3shell 2 := by
  decide +kernel

/-! ### The icosahedral stage: a kissing configuration with an irrational Gram matrix -/

section Ico
open Real

/-- Vertices `(0, ±1, ±φ)` (and cyclic permutations). Squared norm `1 + φ² = φ + 2`; neighbours `(0,1,φ)`, `(0,−1,φ)`
have inner product `φ² − 1 = φ`; `(0,1,φ)`, `(1,φ,0)` also have inner product `φ`. -/
theorem ico_norm : (1 : ℝ) ^ 2 + goldenRatio ^ 2 = goldenRatio + 2 := by rw [goldenRatio_sq]; ring
theorem ico_inner_edge : (0 : ℝ) * 0 + 1 * (-1) + goldenRatio * goldenRatio = goldenRatio := by
  nlinarith [goldenRatio_sq]
theorem ico_inner_edge' : (0 : ℝ) * 1 + 1 * goldenRatio + goldenRatio * 0 = goldenRatio := by ring

/-- `cos² (edge angle) = φ² / (φ+2)² = 1/5`: the edge angle is `arccos (1/√5) ≈ 63.43° > 60°`: a kissing configuration
with slack (`2 φ < φ + 2`). -/
theorem ico_cos_sq : (goldenRatio + 2) ^ 2 = 5 * goldenRatio ^ 2 := by nlinarith [goldenRatio_sq]
theorem ico_slack : 2 * goldenRatio < goldenRatio + 2 := by linarith [goldenRatio_lt_two]

/-- The Gram matrix of the icosahedron contains an irrational entry, in contrast with the cuboctahedron (all entries in `ℤ`):
the `ℤ`-span of the 12 vertices is not a lattice with a rational quadratic form. -/
theorem ico_inner_irrational : Irrational goldenRatio := goldenRatio_irrational

end Ico

end Thermo47
