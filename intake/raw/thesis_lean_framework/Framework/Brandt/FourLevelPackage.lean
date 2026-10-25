import Framework.Bedrock.Constants
import Mathlib.Data.Nat.Prime.Basic

/-!
# `FourLevelPackage` — the four-level Brandt prime package and its typed wiring

## The claim

The framework has a **four-level prime package**

  `{167, 197, 263, 349}`

with class numbers

  `{H(167), H(197), H(263), H(349)} = {15, 17, 23, 29}`

corresponding, respectively, to the four "levels" of the cascade:

| level    | prime | class number | reading                              |
|----------|-------|--------------|--------------------------------------|
| vacuum   | 167   | 15           | supersingular curve count = dim SU(4) adjoint |
| electron | 197   | 17           | electron φ-depth saturation; m₅ of E₈ |
| muon     | 263   | 23           | muon-level count; m₇ of E₈           |
| tau      | 349   | 29           | tau-level count; m₈ of E₈            |

The four class numbers `{15, 17, 23, 29}` are **arithmetic facts**
(decidable Brandt-matrix outputs — verified by Sage; see `class_number_263`
in `Framework/Substrate/KerrOrbitStructure.lean` and the `BrandtDet*`
files). The three **matter-level** class numbers `{17, 23, 29}` form the
last three E₈ Coxeter exponents — the cascade's "matter" levels.

The E₈ Coxeter exponents in order are

  `(m₁, m₂, m₃, m₄, m₅, m₆, m₇, m₈) = (1, 7, 11, 13, 17, 19, 23, 29)`.

So `m₅ = 17 = H(197)` (electron), `m₇ = 23 = H(263)` (muon), `m₈ = 29 =
H(349)` (tau): the **matter-level class numbers are E₈ Coxeter exponents
in slots 5, 7, 8**. Slots 6 and 8 (= m₆ = 19, m₈ = 29) and the spacing
`23 − 17 = 6 = Z_B`, `29 − 17 = 12 = Z_A` are the framework's signature
arithmetic — see `Framework/YangMills/QEDLoopCoefficients.lean`.

## What this file provides

1. An inductive type `FrameworkLevel := vacuum | electron | muon | tau`.
2. A typed function `primeOf : FrameworkLevel → Nat`
   that returns `{167, 197, 263, 349}` respectively.
3. A typed function `classNumber : FrameworkLevel → Nat`
   that returns `{15, 17, 23, 29}` respectively (decidable equalities).
4. Primality witnesses for all four primes.
5. The cross-link `classNumber electron = E_8_Coxeter_exp 5` and the
   muon/tau analogues, each proven by `decide`.

## Tier discipline

- Inductive type + primeOf/classNumber as `def`s on a finite type: pure
  enumeration. `decide` discharges everything.
- The E₈ Coxeter exponent function `E_8_Coxeter_exp : Fin 8 → Nat` is a
  definition; its values are the standard E₈ exponents (classical fact;
  Bourbaki, Plates I-IX).
- "These class numbers are the Brandt matrix outputs at these primes":
  **computation-grade** (Sage-verified; partially attested in
  `Framework/Brandt/BrandtDet167.lean` and friends).
- "The matter-level class numbers fall on E₈ Coxeter exponents": observed
  numerical coincidence, here proven as `decide` equalities — the
  *structural* explanation (why these exponents and not others) lives in
  `Framework/Brandt/CoxeterFrobenius.lean` and the orbit-b ↔ E₈ bridge.
-/

namespace Framework.Brandt

open Framework.Constants

/-! ## i. The four-level inductive type -/

/-- The four cascade levels — vacuum, plus the three charged leptons. -/
inductive FrameworkLevel
  | vacuum
  | electron
  | muon
  | tau
  deriving DecidableEq, Repr

namespace FrameworkLevel

/-- The level prime: the four-level Brandt package `{167, 197, 263, 349}`. -/
def primeOf : FrameworkLevel → Nat
  | vacuum   => 167
  | electron => 197
  | muon     => 263
  | tau      => 349

/-- The class number of `B₂(primeOf L)`. The values `{15, 17, 23, 29}`
    are Sage-verified Brandt outputs; here they are encoded as a typed
    function on the finite type. -/
def classNumber : FrameworkLevel → Nat
  | vacuum   => 15
  | electron => 17
  | muon     => 23
  | tau      => 29

/-! ## ii. Direct value lemmas (sanity checks, all by `decide`) -/

@[simp] theorem primeOf_vacuum   : primeOf vacuum   = 167 := rfl
@[simp] theorem primeOf_electron : primeOf electron = 197 := rfl
@[simp] theorem primeOf_muon     : primeOf muon     = 263 := rfl
@[simp] theorem primeOf_tau      : primeOf tau      = 349 := rfl

@[simp] theorem classNumber_vacuum   : classNumber vacuum   = 15 := rfl
@[simp] theorem classNumber_electron : classNumber electron = 17 := rfl
@[simp] theorem classNumber_muon     : classNumber muon     = 23 := rfl
@[simp] theorem classNumber_tau      : classNumber tau      = 29 := rfl

/-! ## iii. Primality of all four level primes (by `native_decide`) -/

theorem prime_167 : Nat.Prime 167 := by native_decide
theorem prime_197 : Nat.Prime 197 := by native_decide
theorem prime_263 : Nat.Prime 263 := by native_decide
theorem prime_349 : Nat.Prime 349 := by native_decide

/-- All four level primes are prime — packaged uniformly over the type. -/
theorem primeOf_isPrime (L : FrameworkLevel) : Nat.Prime (primeOf L) := by
  cases L
  · exact prime_167
  · exact prime_197
  · exact prime_263
  · exact prime_349

/-! ## iv. Connection to the Bedrock constants

The vacuum class number `H(167) = 15` is the bedrock constant `H_167`;
the electron class number `H(197) = 17` is `H_197`. -/

theorem classNumber_vacuum_eq_H_167 :
    classNumber vacuum = Framework.Constants.H_167 := rfl

theorem classNumber_electron_eq_H_197 :
    classNumber electron = Framework.Constants.H_197 := rfl

/-! ## v. The E₈ Coxeter exponents

`E_8_Coxeter_exp : Fin 8 → Nat` returns the standard E₈ exponents in
order `(1, 7, 11, 13, 17, 19, 23, 29)` (Bourbaki, Plate VII). The
indexing is 0-based: `E_8_Coxeter_exp 0 = m₁ = 1`, `E_8_Coxeter_exp 4 =
m₅ = 17`, etc. -/

def E_8_Coxeter_exp : Fin 8 → Nat
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 7
  | ⟨2, _⟩ => 11
  | ⟨3, _⟩ => 13
  | ⟨4, _⟩ => 17
  | ⟨5, _⟩ => 19
  | ⟨6, _⟩ => 23
  | ⟨7, _⟩ => 29

/-- The Coxeter exponents sum to `h · rank / 2 = 30 · 8 / 2 = 120`
    (a classical Coxeter-group identity). -/
theorem E_8_Coxeter_exp_sum :
    (Finset.univ.sum (fun i : Fin 8 => E_8_Coxeter_exp i)) = 120 := by
  decide

/-- The Coxeter number `h(E₈) = 30` recovered as `m_i + m_{9-i}` for any
    pair (i.e. `m₁ + m₈ = 1 + 29 = 30`, etc.). The framework reading: the
    duality involution on exponents is the Coxeter element's order. -/
theorem E_8_Coxeter_pair_1_8 :
    E_8_Coxeter_exp ⟨0, by decide⟩ + E_8_Coxeter_exp ⟨7, by decide⟩ = 30 := by
  decide

theorem E_8_Coxeter_pair_2_7 :
    E_8_Coxeter_exp ⟨1, by decide⟩ + E_8_Coxeter_exp ⟨6, by decide⟩ = 30 := by
  decide

theorem E_8_Coxeter_pair_3_6 :
    E_8_Coxeter_exp ⟨2, by decide⟩ + E_8_Coxeter_exp ⟨5, by decide⟩ = 30 := by
  decide

theorem E_8_Coxeter_pair_4_5 :
    E_8_Coxeter_exp ⟨3, by decide⟩ + E_8_Coxeter_exp ⟨4, by decide⟩ = 30 := by
  decide

/-! ## vi. THE CROSS-LINK — matter class numbers ARE E₈ exponents

These are the headline identities. They are integer equalities, all
discharged by `decide`. The *meaning* of the coincidence (why slots 5,
7, 8 specifically) is identification-grade and explained in the module
docstring. -/

/-- **electron — m₅**: `H(197) = 17 = E_8_Coxeter_exp 4` (0-indexed
    so `Fin 8` slot `4` = m₅). The electron's class number IS the 5th E₈
    Coxeter exponent. -/
theorem classNumber_electron_eq_E8_m5 :
    classNumber electron = E_8_Coxeter_exp ⟨4, by decide⟩ := by decide

/-- **muon — m₇**: `H(263) = 23 = E_8_Coxeter_exp 6` = m₇. -/
theorem classNumber_muon_eq_E8_m7 :
    classNumber muon = E_8_Coxeter_exp ⟨6, by decide⟩ := by decide

/-- **tau — m₈**: `H(349) = 29 = E_8_Coxeter_exp 7` = m₈ (the largest
    E₈ Coxeter exponent). The tau level prime saturates the cascade —
    its class number is the maximum E₈ exponent. -/
theorem classNumber_tau_eq_E8_m8 :
    classNumber tau = E_8_Coxeter_exp ⟨7, by decide⟩ := by decide

/-- The vacuum class number `H(167) = 15` is **not** an E₈ Coxeter
    exponent (the exponents are `{1, 7, 11, 13, 17, 19, 23, 29}`).
    Stated negatively: the vacuum level is structurally distinct from
    the three matter levels, exactly because it carries the
    supersingular geometry without the matter charge. -/
theorem classNumber_vacuum_not_E8_exp :
    ∀ i : Fin 8, classNumber vacuum ≠ E_8_Coxeter_exp i := by decide

/-! ## vii. Matter-level structural identities

The lepton class-number spacings encode the FCC kissing/backbone
integers `Z_A = 12` and `Z_B = 6`. See
`Framework/YangMills/QEDLoopCoefficients.lean` §C₃→tau, C₄→muon. -/

/-- `H(349) − H(197) = 29 − 17 = 12 = Z_A` (the tau-to-electron spacing
    equals the FCC kissing number). -/
theorem tau_minus_electron_eq_Z_A :
    classNumber tau - classNumber electron = Framework.Constants.Z_A := by decide

/-- `H(263) − H(197) = 23 − 17 = 6 = Z_B` (the muon-to-electron spacing
    equals the backbone integer). -/
theorem muon_minus_electron_eq_Z_B :
    classNumber muon - classNumber electron = Framework.Constants.Z_B := by decide

/-- `H(349) − H(263) = 29 − 23 = 6 = Z_B` (the tau-to-muon spacing also
    equals `Z_B` — the two upper-lepton steps share the backbone
    integer). -/
theorem tau_minus_muon_eq_Z_B :
    classNumber tau - classNumber muon = Framework.Constants.Z_B := by decide

end FrameworkLevel

end Framework.Brandt
