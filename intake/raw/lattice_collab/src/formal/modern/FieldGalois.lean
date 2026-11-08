import FieldEmbedding
import NegativeCore

namespace DesertOctavian.V150
open V149 V146

theorem placeReal_galoisMap (e d k : Bool) (y : VecR) :
    placeReal (true, true) (galoisMap e d k y) = placeReal (e, d) y := by
  cases e <;> cases d <;> cases k <;>
    simp [placeReal, placeA, placeB, galoisMap, galoisSign]

theorem placeImag_galoisMap (e d k : Bool) (y : VecR) :
    placeImag (true, true) (galoisMap e d k y) =
      galoisSign k * placeImag (e, d) y := by
  cases e <;> cases d <;> cases k <;>
    simp [placeImag, placeA, placeB, galoisMap, galoisSign] <;> ring

theorem galoisMap_castQ (e d k : Bool) (x : VecQ) :
    galoisMap e d k (castQ x) = castQ (galoisMap e d k x) := by
  funext i
  fin_cases i <;> cases e <;> cases d <;> cases k <;>
    simp [galoisMap, galoisSign, castQ]

/-- The actual fixed-multiplier Galois composition is continuous on all real inputs. -/
theorem continuous_fieldGalois (a : VecR) (e d k : Bool) :
    Continuous (fun y : VecR => fieldMul a (galoisMap e d k y)) := by
  apply continuous_pi
  intro i
  fin_cases i <;>
    simp only [fieldMul, galoisMap, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> fun_prop

theorem fieldGalois_castQ (a x : VecQ) (e d k : Bool) :
    fieldMul (castQ a) (galoisMap e d k (castQ x)) =
      castQ (fieldMul a (galoisMap e d k x)) := by
  rw [galoisMap_castQ, fieldMul_ratCast]

end DesertOctavian.V150
