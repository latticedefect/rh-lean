import MixedProfile
import PhysicalLifts

/-! Prime 0.1 vector semantics on the original radical coordinates.
The syntax tree preserves both multiplication kinds and every parenthesis.
The rational evaluator is exact; the real evaluator independently interprets
the same constructors in the actual physical coordinate algebra.
-/
namespace PrimeLang
open DesertOctavian

/-- Original integer lattice coefficients, converted to physical coordinates. -/
def latticeQ (c : VecZ) : VecQ := fun i => (latticeVec c i : ℚ) / 12

inductive Expr where
  | literal (v : VecQ)
  | lattice (c : VecZ)
  | add (a b : Expr)
  | scale (q : ℚ) (a : Expr)
  | oct (a b : Expr)
  | field (a b : Expr)
  | octConj (a : Expr)
  | fieldConj (a : Expr)

def Expr.evalQ : Expr → VecQ
  | .literal v => v
  | .lattice c => latticeQ c
  | .add a b => a.evalQ + b.evalQ
  | .scale q a => q • a.evalQ
  | .oct a b => star a.evalQ b.evalQ
  | .field a b => fieldMul a.evalQ b.evalQ
  | .octConj a => DesertOctavian.octConj a.evalQ
  | .fieldConj a => DesertOctavian.fieldConj a.evalQ

noncomputable def Expr.evalR : Expr → VecR
  | .literal v => castQ v
  | .lattice c => physicalVec (latticeVec c)
  | .add a b => a.evalR + b.evalR
  | .scale q a => (q : ℝ) • a.evalR
  | .oct a b => star a.evalR b.evalR
  | .field a b => fieldMul a.evalR b.evalR
  | .octConj a => DesertOctavian.octConj a.evalR
  | .fieldConj a => DesertOctavian.fieldConj a.evalR

theorem latticeQ_cast (c : VecZ) :
    physicalVec (latticeVec c) = castQ (latticeQ c) := by
  funext i
  simp [physicalVec, castZ, castQ, latticeQ, div_eq_mul_inv, mul_comm]

theorem castQ_add (u v : VecQ) : castQ u + castQ v = castQ (u + v) := by
  funext i
  simp [castQ]

theorem castQ_scale (q : ℚ) (u : VecQ) :
    (q : ℝ) • castQ u = castQ (q • u) := by
  funext i
  simp [castQ]

theorem octConj_ratCast (u : VecQ) :
    DesertOctavian.octConj (castQ u) = castQ (DesertOctavian.octConj u) := by
  funext i
  fin_cases i <;> simp [DesertOctavian.octConj, castQ]

theorem fieldConj_ratCast (u : VecQ) :
    DesertOctavian.fieldConj (castQ u) = castQ (DesertOctavian.fieldConj u) := by
  funext i
  fin_cases i <;> simp [DesertOctavian.fieldConj, castQ]

/-- Agreement for every syntax tree, with no reassociation hypothesis. -/
theorem Expr.evalR_eq_castQ (e : Expr) : e.evalR = castQ e.evalQ := by
  induction e with
  | literal v => rfl
  | lattice c => exact latticeQ_cast c
  | add a b ha hb =>
      simpa only [Expr.evalR, Expr.evalQ, ha, hb] using castQ_add a.evalQ b.evalQ
  | scale q a ha =>
      simpa only [Expr.evalR, Expr.evalQ, ha] using castQ_scale q a.evalQ
  | oct a b ha hb =>
      simpa only [Expr.evalR, Expr.evalQ, ha, hb] using star_ratCast a.evalQ b.evalQ
  | field a b ha hb =>
      simpa only [Expr.evalR, Expr.evalQ, ha, hb] using fieldMul_ratCast a.evalQ b.evalQ
  | octConj a ha =>
      simpa only [Expr.evalR, Expr.evalQ, ha] using octConj_ratCast a.evalQ
  | fieldConj a ha =>
      simpa only [Expr.evalR, Expr.evalQ, ha] using fieldConj_ratCast a.evalQ

theorem normSq_evalQ_oct (a b : Expr) :
    normSq (Expr.oct a b).evalQ = normSq a.evalQ * normSq b.evalQ :=
  normSq_star a.evalQ b.evalQ

theorem normSq_evalR (e : Expr) :
    normSq e.evalR = ((normSq e.evalQ : ℚ) : ℝ) := by
  rw [e.evalR_eq_castQ]
  exact normSq_ratCast e.evalQ

/-- x acts first and z acts second. Division uses the rational field convention;
the actual rotation bridge below requires both factor norms to be positive. -/
def profile9 (x z y : VecQ) : ℚ :=
  9 * fieldNormPoly (star z (star x y)) / (normSq z ^ 4 * normSq x ^ 4)

/-- This is the actual normalized two-rotation readout, not a new profile model. -/
theorem profile9_cast (x z y : VecQ)
    (hx : 0 < normSq x) (hz : 0 < normSq z) :
    (profile9 x z y : ℝ) =
      9 * fieldNormPoly (leftRotate (castQ z) (leftRotate (castQ x) (castQ y))) := by
  have hxr : 0 < normSq (castQ x) := by
    change 0 < normR (castQ x)
    rw [normSq_ratCast]
    exact_mod_cast hx
  have hzr : 0 < normSq (castQ z) := by
    change 0 < normR (castQ z)
    rw [normSq_ratCast]
    exact_mod_cast hz
  rw [fieldNormPoly_two_rotations _ _ _ hxr hzr]
  change (profile9 x z y : ℝ) =
    9 * (fieldNormR (starR (castQ z) (starR (castQ x) (castQ y))) /
      (normR (castQ z) ^ 4 * normR (castQ x) ^ 4))
  rw [DesertOctavian.star_ratCast, DesertOctavian.star_ratCast, fieldNormPoly_ratCast,
    normSq_ratCast, normSq_ratCast]
  simp only [profile9, Rat.cast_div, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_pow]
  ring

/-- Retained paths keep their name, sign, weight and full ordered syntax tree. -/
structure SignedPath where
  name : String
  positive : Bool
  weight : ℚ
  expr : Expr

/-- Height and integer cutoff are distinct data; neither is inferred from roots. -/
structure Context where
  height : ℚ
  cutoff : ℕ

end PrimeLang
