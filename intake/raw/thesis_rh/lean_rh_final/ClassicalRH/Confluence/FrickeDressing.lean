import ClassicalRH.Confluence.QuaternaryTheta
import ClassicalRH.Confluence.FrickeWitness
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.NumberTheory.DirichletCharacter.Basic
import Mathlib.Tactic.NormNum.Prime

/-!
# `FrickeDressing` — the level-167 dressing of the quaternary theta engine

The statements wave of `fricke_dressing_spec.md`, written against the
tree's own objects after the gates closed: the analytic engine is
`QuaternaryTheta.thetaSeries4_transform_S` (proved, no unimodularity);
the arithmetic input is `FrickeWitness`'s fifteen kernel certificates
(receipts 132–134: every ideal class Fricke-self-similar, witnesses in
SL(4,ℤ) with ternary entries). This module states the dressing:

* `smulLattice` — the scaled lattice `c·L` (the spec's dilation carrier);
* `thetaSeries4_dilation` — `Θ_{c·L}(τ) = Θ_L(c²τ)`, pure term
  reindexing (`‖c·x‖² = c²‖x‖²`);
* `thetaSeries4_dilation_nat` — the `c = √N` instance;
* `thetaSeries4_transform_fricke_pre` — **the Fricke pre-form**:
  `Θ_L(−1/(Nτ)) = (N²/covol L)·(τ/i)²·Θ_{√N·L*}(τ)` — the S-transform
  evaluated at `Nτ` composed with the dilation; NO new Poisson content;
* `IsSelfSimilitudeGram` — the similitude Prop in the shape receipt 132
  DECIDED (Gram equivalence with an explicit GL(4,ℤ) witness — the
  submodule-equality variant `IsSelfSimilitudeSub` is recorded as a
  definition but asserted nowhere: it is coordinate-dependent and
  STRONGER than what the gate verified);
* `brandt_class_self_similitude` — all fifteen classes satisfy the Gram
  Prop, BY the FrickeWitness certificates (kernel arithmetic, no search);
* `chi167` — the level's quadratic character (Legendre symbol at 167),
  from Mathlib's character stack;
* `frickeInvolution` — the matrix `W_N = [[0, −1], [N, 0]]` in GL(2,ℝ).

DELIBERATELY ABSENT (per the spec's honest pricing, to keep the tree at
zero sorries): the Nebentypus transformation law and the Fricke-slash
bridge — the two genuinely hard lemmas; they get their own module when
we choose to pay for them. Statements fixed by the ledger; fillers
adjust name resolution only, reported verbatim.
-/

namespace ClassicalRH.Confluence.FrickeDressing

noncomputable section

open ClassicalRH.Confluence.QuaternaryTheta ClassicalRH.Confluence.FrickeWitness SchwartzMap

local notation "ℝ⁴" => EuclideanSpace ℝ (Fin 4)

/-! ## §1. The scaled lattice and the dilation identity -/

/-- The scaled lattice `c·L` as a ℤ-submodule (the image of `L` under
scalar multiplication by `c` — the spec's `smulLattice`). -/
def smulLattice (c : ℝ) (L : Submodule ℤ ℝ⁴) : Submodule ℤ ℝ⁴ :=
  L.map (DistribSMul.toLinearMap ℤ ℝ⁴ c)

/-- **The dilation identity** — pure term reindexing: `‖c·x‖² = c²‖x‖²`
under the bijection `x ↦ c·x`, so `Θ_{c·L}(τ) = Θ_L(c²τ)`. -/
theorem thetaSeries4_dilation (c : ℝ) (hc : c ≠ 0) (L : Submodule ℤ ℝ⁴)
    (τ : ℂ) :
    thetaSeries4 (smulLattice c L) τ = thetaSeries4 L (((c : ℂ) ^ 2) * τ) := by
  set f : ℝ⁴ →ₗ[ℤ] ℝ⁴ := DistribSMul.toLinearMap ℤ ℝ⁴ c with hf_def
  have hf_inj : Function.Injective f := by
    intro x y hxy
    have hxy' : c • x = c • y := hxy
    exact smul_right_injective ℝ⁴ hc hxy'
  let e : L ≃ₗ[ℤ] smulLattice c L := Submodule.equivMapOfInjective f hf_inj L
  unfold thetaSeries4
  rw [← Equiv.tsum_eq e.toEquiv (fun z : smulLattice c L => thetaTerm4 (smulLattice c L) τ z)]
  refine tsum_congr (fun x => ?_)
  simp only [LinearEquiv.coe_toEquiv]
  have hcoe : ((e x : ℝ⁴) : ℝ⁴) = c • (x : ℝ⁴) :=
    Submodule.coe_equivMapOfInjective_apply f hf_inj L x
  have hnormsq : (‖(e x : ℝ⁴)‖ : ℝ) ^ 2 = c ^ 2 * ‖(x : ℝ⁴)‖ ^ 2 := by
    rw [hcoe, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  unfold thetaTerm4
  have hexp : ((Real.pi : ℂ) * Complex.I * ((‖(e x : ℝ⁴)‖ ^ 2 : ℝ) : ℂ) * τ) =
      (Real.pi : ℂ) * Complex.I * ((‖(x : ℝ⁴)‖ ^ 2 : ℝ) : ℂ) * (((c : ℂ) ^ 2) * τ) := by
    rw [show ((‖(e x : ℝ⁴)‖ ^ 2 : ℝ) : ℂ) = ((c ^ 2 * ‖(x : ℝ⁴)‖ ^ 2 : ℝ) : ℂ) by
      exact_mod_cast congrArg (Complex.ofReal) hnormsq]
    push_cast
    ring
  rw [hexp]

/-- The `c = √N` instance: `Θ_{√N·L}(τ) = Θ_L(Nτ)`. -/
theorem thetaSeries4_dilation_nat (N : ℕ) (hN : 0 < N)
    (L : Submodule ℤ ℝ⁴) (τ : ℂ) :
    thetaSeries4 (smulLattice (Real.sqrt N) L) τ =
      thetaSeries4 L ((N : ℂ) * τ) := by
  have hc : Real.sqrt N ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by exact_mod_cast hN))
  have hsq : ((Real.sqrt N : ℝ) : ℂ) ^ 2 = (N : ℂ) := by
    have hsq' : (Real.sqrt N : ℝ) ^ 2 = (N : ℝ) := Real.sq_sqrt (by positivity)
    exact_mod_cast hsq'
  rw [thetaSeries4_dilation (Real.sqrt N) hc L τ, hsq]

/-! ## §2. The Fricke pre-form -/

/-- **The Fricke pre-form**: the S-transform (proved, `QuaternaryTheta`)
evaluated at `Nτ`, composed with the dilation — the level-`N` functional
equation BEFORE the self-similitude identification:
`Θ_L(−1/(Nτ)) = (N²/covol L)·(τ/i)²·Θ_{√N·L*}(τ)`. -/
theorem thetaSeries4_transform_fricke_pre (N : ℕ) (hN : 0 < N)
    (L : Submodule ℤ ℝ⁴) [DiscreteTopology L] [IsZLattice ℝ L]
    [DiscreteTopology (dualLattice (d := 4) L)]
    [IsZLattice ℝ (dualLattice (d := 4) L)]
    {τ : ℂ} (hτ : 0 < τ.im) :
    thetaSeries4 L (-1 / ((N : ℂ) * τ)) =
      ((N : ℂ) ^ 2 / ZLattice.covolume L MeasureTheory.volume) *
        (τ / Complex.I) ^ (2 : ℕ) *
        thetaSeries4 (smulLattice (Real.sqrt N) (dualLattice (d := 4) L)) τ := by
  have hNτ_im : 0 < ((N : ℂ) * τ).im := by
    have himeq : ((N : ℂ) * τ).im = (N : ℝ) * τ.im := by
      simp [Complex.mul_im]
    rw [himeq]
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    exact mul_pos hNpos hτ
  have hS := thetaSeries4_transform_S (L := L) (τ := (N : ℂ) * τ) hNτ_im
  have hdil := (thetaSeries4_dilation_nat N hN (dualLattice (d := 4) L) τ).symm
  rw [hS, hdil]
  ring

/-! ## §3. Self-similitude — the shape the gate decided (receipts 132–134) -/

/-- **The Gram-level self-similitude Prop** — the shape receipt 132
decided: a Gram `G` is `N`-self-similar when the rescaled dual `D`
(certified by `G·D = N·1`) is the SAME form in a new integral frame
(`Uᵀ·D·U = G` with `U` a unit). This is what the Sage gate verified on
all 15 classes; the witnesses are ternary SL(4,ℤ) matrices. -/
def IsSelfSimilitudeGram (G : Matrix (Fin 4) (Fin 4) ℤ) (N : ℤ) : Prop :=
  ∃ D U : Matrix (Fin 4) (Fin 4) ℤ,
    G * D = N • (1 : Matrix (Fin 4) (Fin 4) ℤ) ∧
    U.transpose * D * U = G ∧ IsUnit U.det

/-- The submodule-equality variant (`√N·L* = L`) from the spec's first
draft — RECORDED, ASSERTED NOWHERE: it is coordinate-dependent and
strictly stronger than the Gram form the gate verified. -/
def IsSelfSimilitudeSub (L : Submodule ℤ ℝ⁴) (N : ℕ) : Prop :=
  smulLattice (Real.sqrt N) (dualLattice (d := 4) L) = L

/-- The fifteen Brandt class Grams, indexed (receipt 134's transcription). -/
def brandtGram : Fin 15 → Matrix (Fin 4) (Fin 4) ℤ :=
  ![G0, G1, G2, G3, G4, G5, G6, G7, G8, G9, G10, G11, G12, G13, G14]

/-- **Every ideal class at level 167 is Fricke-self-similar** — the
arithmetic half of the level-167 functional equation, discharged by the
fifteen kernel certificates (no search, ternary witnesses). -/
theorem brandt_class_self_similitude :
    ∀ j : Fin 15, IsSelfSimilitudeGram (brandtGram j) 167 := by
  have mkwit : ∀ (G D U : Matrix (Fin 4) (Fin 4) ℤ),
      G * D = (167 : ℤ) • (1 : Matrix (Fin 4) (Fin 4) ℤ) →
      U.transpose * D * U = G → U.det = 1 → IsSelfSimilitudeGram G 167 := by
    intro G D U h1 h2 h3
    exact ⟨D, U, h1, h2, by rw [h3]; exact isUnit_one⟩
  intro j
  fin_cases j <;> simp only [brandtGram] <;>
    [exact mkwit G0 D0 U0 cert0.1 cert0.2.1 cert0.2.2;
     exact mkwit G1 D1 U1 cert1.1 cert1.2.1 cert1.2.2;
     exact mkwit G2 D2 U2 cert2.1 cert2.2.1 cert2.2.2;
     exact mkwit G3 D3 U3 cert3.1 cert3.2.1 cert3.2.2;
     exact mkwit G4 D4 U4 cert4.1 cert4.2.1 cert4.2.2;
     exact mkwit G5 D5 U5 cert5.1 cert5.2.1 cert5.2.2;
     exact mkwit G6 D6 U6 cert6.1 cert6.2.1 cert6.2.2;
     exact mkwit G7 D7 U7 cert7.1 cert7.2.1 cert7.2.2;
     exact mkwit G8 D8 U8 cert8.1 cert8.2.1 cert8.2.2;
     exact mkwit G9 D9 U9 cert9.1 cert9.2.1 cert9.2.2;
     exact mkwit G10 D10 U10 cert10.1 cert10.2.1 cert10.2.2;
     exact mkwit G11 D11 U11 cert11.1 cert11.2.1 cert11.2.2;
     exact mkwit G12 D12 U12 cert12.1 cert12.2.1 cert12.2.2;
     exact mkwit G13 D13 U13 cert13.1 cert13.2.1 cert13.2.2;
     exact mkwit G14 D14 U14 cert14.1 cert14.2.1 cert14.2.2]

/-! ## §4. The character and the involution (Mathlib stack, defs only) -/

instance fact_prime_167 : Fact (Nat.Prime 167) := ⟨by norm_num⟩

/-- **The level's quadratic character** χ₁₆₇ (the Legendre symbol at 167),
assembled from Mathlib's character stack per the spec's cost revision. -/
def chi167 : MulChar (ZMod 167) ℂ :=
  (quadraticChar (ZMod 167)).ringHomComp (Int.castRingHom ℂ)

/-- **The Fricke involution matrix** `W_N = [[0, −1], [N, 0]]` as an
element of GL(2,ℝ) (det = N ≠ 0) — the slash target for the eventual
hard lemmas. -/
def frickeInvolution (N : ℝ) (hN : N ≠ 0) :
    Matrix.GeneralLinearGroup (Fin 2) ℝ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![0, -1; N, 0] (by
    simp [Matrix.det_fin_two_of]
    exact hN)

end

end ClassicalRH.Confluence.FrickeDressing
