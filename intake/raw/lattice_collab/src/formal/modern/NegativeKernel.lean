import NegativeCore

namespace DesertOctavian.V146
open V134 V138 V133
variable {R : Type*} [CommRing R]

private def kernelWeight : Fin 8 → R := ![1,2,3,6,1,2,3,6]
private def kernelBasis (n : Fin 8) : Fin 8 → R := fun j => if j = n then 1 else 0

private def alphaMatrix (d k : Bool) (s t : R) (a : Fin 8 → R) : Fin 8 → Fin 8 → R :=
  match d, k with

  | false, false => ![![2*(-(a 0)*t + (a 4)*s), 4*(-(a 1)*t + (a 5)*s), -6*((a 2)*t + (a 6)*s), -12*((a 3)*t + (a 7)*s), 2*((a 0)*s + (a 4)*t), 4*((a 1)*s + (a 5)*t), -6*((a 2)*s - (a 6)*t), -12*((a 3)*s - (a 7)*t)], ![2*(-(a 1)*t + (a 5)*s), 2*(-(a 0)*t + (a 4)*s), -6*((a 3)*t + (a 7)*s), -6*((a 2)*t + (a 6)*s), 2*((a 1)*s + (a 5)*t), 2*((a 0)*s + (a 4)*t), -6*((a 3)*s - (a 7)*t), -6*((a 2)*s - (a 6)*t)], ![2*(-(a 2)*t + (a 6)*s), 4*(-(a 3)*t + (a 7)*s), -2*((a 0)*t + (a 4)*s), -4*((a 1)*t + (a 5)*s), 2*((a 2)*s + (a 6)*t), 4*((a 3)*s + (a 7)*t), -2*((a 0)*s - (a 4)*t), -4*((a 1)*s - (a 5)*t)], ![2*(-(a 3)*t + (a 7)*s), 2*(-(a 2)*t + (a 6)*s), -2*((a 1)*t + (a 5)*s), -2*((a 0)*t + (a 4)*s), 2*((a 3)*s + (a 7)*t), 2*((a 2)*s + (a 6)*t), -2*((a 1)*s - (a 5)*t), -2*((a 0)*s - (a 4)*t)], ![-2*((a 0)*s + (a 4)*t), -4*((a 1)*s + (a 5)*t), 6*((a 2)*s - (a 6)*t), 12*((a 3)*s - (a 7)*t), 2*(-(a 0)*t + (a 4)*s), 4*(-(a 1)*t + (a 5)*s), -6*((a 2)*t + (a 6)*s), -12*((a 3)*t + (a 7)*s)], ![-2*((a 1)*s + (a 5)*t), -2*((a 0)*s + (a 4)*t), 6*((a 3)*s - (a 7)*t), 6*((a 2)*s - (a 6)*t), 2*(-(a 1)*t + (a 5)*s), 2*(-(a 0)*t + (a 4)*s), -6*((a 3)*t + (a 7)*s), -6*((a 2)*t + (a 6)*s)], ![-2*((a 2)*s + (a 6)*t), -4*((a 3)*s + (a 7)*t), 2*((a 0)*s - (a 4)*t), 4*((a 1)*s - (a 5)*t), 2*(-(a 2)*t + (a 6)*s), 4*(-(a 3)*t + (a 7)*s), -2*((a 0)*t + (a 4)*s), -4*((a 1)*t + (a 5)*s)], ![-2*((a 3)*s + (a 7)*t), -2*((a 2)*s + (a 6)*t), 2*((a 1)*s - (a 5)*t), 2*((a 0)*s - (a 4)*t), 2*(-(a 3)*t + (a 7)*s), 2*(-(a 2)*t + (a 6)*s), -2*((a 1)*t + (a 5)*s), -2*((a 0)*t + (a 4)*s)]]

  | false, true => ![![-2*((a 0)*t + (a 4)*s), -4*((a 1)*t + (a 5)*s), 6*(-(a 2)*t + (a 6)*s), 12*(-(a 3)*t + (a 7)*s), 2*((a 0)*s - (a 4)*t), 4*((a 1)*s - (a 5)*t), -6*((a 2)*s + (a 6)*t), -12*((a 3)*s + (a 7)*t)], ![-2*((a 1)*t + (a 5)*s), -2*((a 0)*t + (a 4)*s), 6*(-(a 3)*t + (a 7)*s), 6*(-(a 2)*t + (a 6)*s), 2*((a 1)*s - (a 5)*t), 2*((a 0)*s - (a 4)*t), -6*((a 3)*s + (a 7)*t), -6*((a 2)*s + (a 6)*t)], ![-2*((a 2)*t + (a 6)*s), -4*((a 3)*t + (a 7)*s), 2*(-(a 0)*t + (a 4)*s), 4*(-(a 1)*t + (a 5)*s), 2*((a 2)*s - (a 6)*t), 4*((a 3)*s - (a 7)*t), -2*((a 0)*s + (a 4)*t), -4*((a 1)*s + (a 5)*t)], ![-2*((a 3)*t + (a 7)*s), -2*((a 2)*t + (a 6)*s), 2*(-(a 1)*t + (a 5)*s), 2*(-(a 0)*t + (a 4)*s), 2*((a 3)*s - (a 7)*t), 2*((a 2)*s - (a 6)*t), -2*((a 1)*s + (a 5)*t), -2*((a 0)*s + (a 4)*t)], ![2*((a 0)*s - (a 4)*t), 4*((a 1)*s - (a 5)*t), -6*((a 2)*s + (a 6)*t), -12*((a 3)*s + (a 7)*t), 2*((a 0)*t + (a 4)*s), 4*((a 1)*t + (a 5)*s), -6*(-(a 2)*t + (a 6)*s), -12*(-(a 3)*t + (a 7)*s)], ![2*((a 1)*s - (a 5)*t), 2*((a 0)*s - (a 4)*t), -6*((a 3)*s + (a 7)*t), -6*((a 2)*s + (a 6)*t), 2*((a 1)*t + (a 5)*s), 2*((a 0)*t + (a 4)*s), -6*(-(a 3)*t + (a 7)*s), -6*(-(a 2)*t + (a 6)*s)], ![2*((a 2)*s - (a 6)*t), 4*((a 3)*s - (a 7)*t), -2*((a 0)*s + (a 4)*t), -4*((a 1)*s + (a 5)*t), 2*((a 2)*t + (a 6)*s), 4*((a 3)*t + (a 7)*s), -2*(-(a 0)*t + (a 4)*s), -4*(-(a 1)*t + (a 5)*s)], ![2*((a 3)*s - (a 7)*t), 2*((a 2)*s - (a 6)*t), -2*((a 1)*s + (a 5)*t), -2*((a 0)*s + (a 4)*t), 2*((a 3)*t + (a 7)*s), 2*((a 2)*t + (a 6)*s), -2*(-(a 1)*t + (a 5)*s), -2*(-(a 0)*t + (a 4)*s)]]

  | true, false => ![![2*(-(a 0)*t + (a 4)*s), 4*(-(a 1)*t + (a 5)*s), 6*((a 2)*t + (a 6)*s), 12*((a 3)*t + (a 7)*s), 2*((a 0)*s + (a 4)*t), 4*((a 1)*s + (a 5)*t), 6*((a 2)*s - (a 6)*t), 12*((a 3)*s - (a 7)*t)], ![2*(-(a 1)*t + (a 5)*s), 2*(-(a 0)*t + (a 4)*s), 6*((a 3)*t + (a 7)*s), 6*((a 2)*t + (a 6)*s), 2*((a 1)*s + (a 5)*t), 2*((a 0)*s + (a 4)*t), 6*((a 3)*s - (a 7)*t), 6*((a 2)*s - (a 6)*t)], ![2*(-(a 2)*t + (a 6)*s), 4*(-(a 3)*t + (a 7)*s), 2*((a 0)*t + (a 4)*s), 4*((a 1)*t + (a 5)*s), 2*((a 2)*s + (a 6)*t), 4*((a 3)*s + (a 7)*t), 2*((a 0)*s - (a 4)*t), 4*((a 1)*s - (a 5)*t)], ![2*(-(a 3)*t + (a 7)*s), 2*(-(a 2)*t + (a 6)*s), 2*((a 1)*t + (a 5)*s), 2*((a 0)*t + (a 4)*s), 2*((a 3)*s + (a 7)*t), 2*((a 2)*s + (a 6)*t), 2*((a 1)*s - (a 5)*t), 2*((a 0)*s - (a 4)*t)], ![-2*((a 0)*s + (a 4)*t), -4*((a 1)*s + (a 5)*t), -6*((a 2)*s - (a 6)*t), -12*((a 3)*s - (a 7)*t), 2*(-(a 0)*t + (a 4)*s), 4*(-(a 1)*t + (a 5)*s), 6*((a 2)*t + (a 6)*s), 12*((a 3)*t + (a 7)*s)], ![-2*((a 1)*s + (a 5)*t), -2*((a 0)*s + (a 4)*t), -6*((a 3)*s - (a 7)*t), -6*((a 2)*s - (a 6)*t), 2*(-(a 1)*t + (a 5)*s), 2*(-(a 0)*t + (a 4)*s), 6*((a 3)*t + (a 7)*s), 6*((a 2)*t + (a 6)*s)], ![-2*((a 2)*s + (a 6)*t), -4*((a 3)*s + (a 7)*t), -2*((a 0)*s - (a 4)*t), -4*((a 1)*s - (a 5)*t), 2*(-(a 2)*t + (a 6)*s), 4*(-(a 3)*t + (a 7)*s), 2*((a 0)*t + (a 4)*s), 4*((a 1)*t + (a 5)*s)], ![-2*((a 3)*s + (a 7)*t), -2*((a 2)*s + (a 6)*t), -2*((a 1)*s - (a 5)*t), -2*((a 0)*s - (a 4)*t), 2*(-(a 3)*t + (a 7)*s), 2*(-(a 2)*t + (a 6)*s), 2*((a 1)*t + (a 5)*s), 2*((a 0)*t + (a 4)*s)]]

  | true, true => ![![-2*((a 0)*t + (a 4)*s), -4*((a 1)*t + (a 5)*s), -6*(-(a 2)*t + (a 6)*s), -12*(-(a 3)*t + (a 7)*s), 2*((a 0)*s - (a 4)*t), 4*((a 1)*s - (a 5)*t), 6*((a 2)*s + (a 6)*t), 12*((a 3)*s + (a 7)*t)], ![-2*((a 1)*t + (a 5)*s), -2*((a 0)*t + (a 4)*s), -6*(-(a 3)*t + (a 7)*s), -6*(-(a 2)*t + (a 6)*s), 2*((a 1)*s - (a 5)*t), 2*((a 0)*s - (a 4)*t), 6*((a 3)*s + (a 7)*t), 6*((a 2)*s + (a 6)*t)], ![-2*((a 2)*t + (a 6)*s), -4*((a 3)*t + (a 7)*s), -2*(-(a 0)*t + (a 4)*s), -4*(-(a 1)*t + (a 5)*s), 2*((a 2)*s - (a 6)*t), 4*((a 3)*s - (a 7)*t), 2*((a 0)*s + (a 4)*t), 4*((a 1)*s + (a 5)*t)], ![-2*((a 3)*t + (a 7)*s), -2*((a 2)*t + (a 6)*s), -2*(-(a 1)*t + (a 5)*s), -2*(-(a 0)*t + (a 4)*s), 2*((a 3)*s - (a 7)*t), 2*((a 2)*s - (a 6)*t), 2*((a 1)*s + (a 5)*t), 2*((a 0)*s + (a 4)*t)], ![2*((a 0)*s - (a 4)*t), 4*((a 1)*s - (a 5)*t), 6*((a 2)*s + (a 6)*t), 12*((a 3)*s + (a 7)*t), 2*((a 0)*t + (a 4)*s), 4*((a 1)*t + (a 5)*s), 6*(-(a 2)*t + (a 6)*s), 12*(-(a 3)*t + (a 7)*s)], ![2*((a 1)*s - (a 5)*t), 2*((a 0)*s - (a 4)*t), 6*((a 3)*s + (a 7)*t), 6*((a 2)*s + (a 6)*t), 2*((a 1)*t + (a 5)*s), 2*((a 0)*t + (a 4)*s), 6*(-(a 3)*t + (a 7)*s), 6*(-(a 2)*t + (a 6)*s)], ![2*((a 2)*s - (a 6)*t), 4*((a 3)*s - (a 7)*t), 2*((a 0)*s + (a 4)*t), 4*((a 1)*s + (a 5)*t), 2*((a 2)*t + (a 6)*s), 4*((a 3)*t + (a 7)*s), 2*(-(a 0)*t + (a 4)*s), 4*(-(a 1)*t + (a 5)*s)], ![2*((a 3)*s - (a 7)*t), 2*((a 2)*s - (a 6)*t), 2*((a 1)*s + (a 5)*t), 2*((a 0)*s + (a 4)*t), 2*((a 3)*t + (a 7)*s), 2*((a 2)*t + (a 6)*s), 2*(-(a 1)*t + (a 5)*s), 2*(-(a 0)*t + (a 4)*s)]]

private def alphaDefect (d k : Bool) (s t : R) (a : Fin 8 → R) : Fin 8 → Fin 8 → R :=
  match d, k with

  | false, false => ![![0, (-8) * (t*a 1) + (8) * (s*a 5), (-12) * (t*a 2), (-24) * (t*a 3), 0, 0, (-12) * (s*a 2), (-24) * (s*a 3)], ![(-8) * (t*a 1) + (8) * (s*a 5), 0, (-24) * (t*a 3), (-24) * (t*a 2), 0, 0, (-24) * (s*a 3), (-24) * (s*a 2)], ![(-12) * (t*a 2), (-24) * (t*a 3), (-24) * (s*a 4), (-24) * (t*a 1) + (-24) * (s*a 5), (12) * (s*a 2), (24) * (s*a 3), 0, 0], ![(-24) * (t*a 3), (-24) * (t*a 2), (-24) * (t*a 1) + (-24) * (s*a 5), (-48) * (s*a 4), (24) * (s*a 3), (24) * (s*a 2), 0, 0], ![0, 0, (12) * (s*a 2), (24) * (s*a 3), 0, (-8) * (t*a 1) + (8) * (s*a 5), (-12) * (t*a 2), (-24) * (t*a 3)], ![0, 0, (24) * (s*a 3), (24) * (s*a 2), (-8) * (t*a 1) + (8) * (s*a 5), 0, (-24) * (t*a 3), (-24) * (t*a 2)], ![(-12) * (s*a 2), (-24) * (s*a 3), 0, 0, (-12) * (t*a 2), (-24) * (t*a 3), (-24) * (s*a 4), (-24) * (t*a 1) + (-24) * (s*a 5)], ![(-24) * (s*a 3), (-24) * (s*a 2), 0, 0, (-24) * (t*a 3), (-24) * (t*a 2), (-24) * (t*a 1) + (-24) * (s*a 5), (-48) * (s*a 4)]]

  | false, true => ![![0, (-8) * (t*a 1) + (-8) * (s*a 5), (-12) * (t*a 2), (-24) * (t*a 3), (4) * (s*a 0) + (-4) * (t*a 4), (8) * (s*a 1) + (-8) * (t*a 5), (-12) * (t*a 6), (-24) * (t*a 7)], ![(-8) * (t*a 1) + (-8) * (s*a 5), 0, (-24) * (t*a 3), (-24) * (t*a 2), (8) * (s*a 1) + (-8) * (t*a 5), (8) * (s*a 0) + (-8) * (t*a 4), (-24) * (t*a 7), (-24) * (t*a 6)], ![(-12) * (t*a 2), (-24) * (t*a 3), (24) * (s*a 4), (-24) * (t*a 1) + (24) * (s*a 5), (-12) * (t*a 6), (-24) * (t*a 7), (-12) * (s*a 0) + (-12) * (t*a 4), (-24) * (s*a 1) + (-24) * (t*a 5)], ![(-24) * (t*a 3), (-24) * (t*a 2), (-24) * (t*a 1) + (24) * (s*a 5), (48) * (s*a 4), (-24) * (t*a 7), (-24) * (t*a 6), (-24) * (s*a 1) + (-24) * (t*a 5), (-24) * (s*a 0) + (-24) * (t*a 4)], ![(4) * (s*a 0) + (-4) * (t*a 4), (8) * (s*a 1) + (-8) * (t*a 5), (-12) * (t*a 6), (-24) * (t*a 7), (8) * (t*a 0) + (8) * (s*a 4), (8) * (t*a 1) + (8) * (s*a 5), (12) * (t*a 2), (24) * (t*a 3)], ![(8) * (s*a 1) + (-8) * (t*a 5), (8) * (s*a 0) + (-8) * (t*a 4), (-24) * (t*a 7), (-24) * (t*a 6), (8) * (t*a 1) + (8) * (s*a 5), (16) * (t*a 0) + (16) * (s*a 4), (24) * (t*a 3), (24) * (t*a 2)], ![(-12) * (t*a 6), (-24) * (t*a 7), (-12) * (s*a 0) + (-12) * (t*a 4), (-24) * (s*a 1) + (-24) * (t*a 5), (12) * (t*a 2), (24) * (t*a 3), (24) * (t*a 0), (24) * (t*a 1) + (-24) * (s*a 5)], ![(-24) * (t*a 7), (-24) * (t*a 6), (-24) * (s*a 1) + (-24) * (t*a 5), (-24) * (s*a 0) + (-24) * (t*a 4), (24) * (t*a 3), (24) * (t*a 2), (24) * (t*a 1) + (-24) * (s*a 5), (48) * (t*a 0)]]

  | true, false => ![![0, (-8) * (t*a 1) + (8) * (s*a 5), (12) * (s*a 6), (24) * (s*a 7), 0, 0, (-12) * (t*a 6), (-24) * (t*a 7)], ![(-8) * (t*a 1) + (8) * (s*a 5), 0, (24) * (s*a 7), (24) * (s*a 6), 0, 0, (-24) * (t*a 7), (-24) * (t*a 6)], ![(12) * (s*a 6), (24) * (s*a 7), (24) * (t*a 0), (24) * (t*a 1) + (24) * (s*a 5), (12) * (t*a 6), (24) * (t*a 7), 0, 0], ![(24) * (s*a 7), (24) * (s*a 6), (24) * (t*a 1) + (24) * (s*a 5), (48) * (t*a 0), (24) * (t*a 7), (24) * (t*a 6), 0, 0], ![0, 0, (12) * (t*a 6), (24) * (t*a 7), 0, (-8) * (t*a 1) + (8) * (s*a 5), (12) * (s*a 6), (24) * (s*a 7)], ![0, 0, (24) * (t*a 7), (24) * (t*a 6), (-8) * (t*a 1) + (8) * (s*a 5), 0, (24) * (s*a 7), (24) * (s*a 6)], ![(-12) * (t*a 6), (-24) * (t*a 7), 0, 0, (12) * (s*a 6), (24) * (s*a 7), (24) * (t*a 0), (24) * (t*a 1) + (24) * (s*a 5)], ![(-24) * (t*a 7), (-24) * (t*a 6), 0, 0, (24) * (s*a 7), (24) * (s*a 6), (24) * (t*a 1) + (24) * (s*a 5), (48) * (t*a 0)]]

  | true, true => ![![0, (-8) * (t*a 1) + (-8) * (s*a 5), (-12) * (s*a 6), (-24) * (s*a 7), (4) * (s*a 0) + (-4) * (t*a 4), (8) * (s*a 1) + (-8) * (t*a 5), (12) * (s*a 2), (24) * (s*a 3)], ![(-8) * (t*a 1) + (-8) * (s*a 5), 0, (-24) * (s*a 7), (-24) * (s*a 6), (8) * (s*a 1) + (-8) * (t*a 5), (8) * (s*a 0) + (-8) * (t*a 4), (24) * (s*a 3), (24) * (s*a 2)], ![(-12) * (s*a 6), (-24) * (s*a 7), (24) * (t*a 0), (24) * (t*a 1) + (-24) * (s*a 5), (12) * (s*a 2), (24) * (s*a 3), (12) * (s*a 0) + (12) * (t*a 4), (24) * (s*a 1) + (24) * (t*a 5)], ![(-24) * (s*a 7), (-24) * (s*a 6), (24) * (t*a 1) + (-24) * (s*a 5), (48) * (t*a 0), (24) * (s*a 3), (24) * (s*a 2), (24) * (s*a 1) + (24) * (t*a 5), (24) * (s*a 0) + (24) * (t*a 4)], ![(4) * (s*a 0) + (-4) * (t*a 4), (8) * (s*a 1) + (-8) * (t*a 5), (12) * (s*a 2), (24) * (s*a 3), (8) * (t*a 0) + (8) * (s*a 4), (8) * (t*a 1) + (8) * (s*a 5), (12) * (s*a 6), (24) * (s*a 7)], ![(8) * (s*a 1) + (-8) * (t*a 5), (8) * (s*a 0) + (-8) * (t*a 4), (24) * (s*a 3), (24) * (s*a 2), (8) * (t*a 1) + (8) * (s*a 5), (16) * (t*a 0) + (16) * (s*a 4), (24) * (s*a 7), (24) * (s*a 6)], ![(12) * (s*a 2), (24) * (s*a 3), (12) * (s*a 0) + (12) * (t*a 4), (24) * (s*a 1) + (24) * (t*a 5), (12) * (s*a 6), (24) * (s*a 7), (24) * (s*a 4), (-24) * (t*a 1) + (24) * (s*a 5)], ![(24) * (s*a 3), (24) * (s*a 2), (24) * (s*a 1) + (24) * (t*a 5), (24) * (s*a 0) + (24) * (t*a 4), (24) * (s*a 7), (24) * (s*a 6), (-24) * (t*a 1) + (24) * (s*a 5), (48) * (s*a 4)]]

private def alphaSym (d k : Bool) (s t : R) (a : Fin 8 → R) (i j : Fin 8) : R :=
  alphaDefect d k s t a i j +
    if i = j then kernelWeight i * (-4*t*a 0 - 4*s*galoisSign k*a 4) else 0

private theorem fin8_sum (f : Fin 8 → R) :
    ∑ i, f i = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 := by
  simp [Fin.sum_univ_succ]
  ring

private def alphaCore (d k : Bool) (s t : R) (a v : Fin 8 → R) : Fin 8 → R :=
  fun i => ∑ j, alphaMatrix d k s t a i j * v j

private theorem alpha_core_0 (d k : Bool) (s t : R) (a v : Fin 8 → R) :
    alphaOperator d k s t a v 0 = alphaCore d k s t a v 0 := by
  cases d <;> cases k <;>
    simp [alphaCore, alphaMatrix, alphaOperator, galoisMap, galoisSign, fieldMul, h,
      fin8_sum, Pi.add_apply, smul_eq_mul] <;> ring

private theorem alpha_core_1 (d k : Bool) (s t : R) (a v : Fin 8 → R) :
    alphaOperator d k s t a v 1 = alphaCore d k s t a v 1 := by
  cases d <;> cases k <;>
    simp [alphaCore, alphaMatrix, alphaOperator, galoisMap, galoisSign, fieldMul, h,
      fin8_sum, Pi.add_apply, smul_eq_mul] <;> ring

private theorem alpha_core_2 (d k : Bool) (s t : R) (a v : Fin 8 → R) :
    alphaOperator d k s t a v 2 = alphaCore d k s t a v 2 := by
  cases d <;> cases k <;>
    simp [alphaCore, alphaMatrix, alphaOperator, galoisMap, galoisSign, fieldMul, h,
      fin8_sum, Pi.add_apply, smul_eq_mul] <;> ring

private theorem alpha_core_3 (d k : Bool) (s t : R) (a v : Fin 8 → R) :
    alphaOperator d k s t a v 3 = alphaCore d k s t a v 3 := by
  cases d <;> cases k <;>
    simp [alphaCore, alphaMatrix, alphaOperator, galoisMap, galoisSign, fieldMul, h,
      fin8_sum, Pi.add_apply, smul_eq_mul] <;> ring

private theorem alpha_core_4 (d k : Bool) (s t : R) (a v : Fin 8 → R) :
    alphaOperator d k s t a v 4 = alphaCore d k s t a v 4 := by
  cases d <;> cases k <;>
    simp [alphaCore, alphaMatrix, alphaOperator, galoisMap, galoisSign, fieldMul, h,
      fin8_sum, Pi.add_apply, smul_eq_mul] <;> ring

private theorem alpha_core_5 (d k : Bool) (s t : R) (a v : Fin 8 → R) :
    alphaOperator d k s t a v 5 = alphaCore d k s t a v 5 := by
  cases d <;> cases k <;>
    simp [alphaCore, alphaMatrix, alphaOperator, galoisMap, galoisSign, fieldMul, h,
      fin8_sum, Pi.add_apply, smul_eq_mul] <;> ring

private theorem alpha_core_6 (d k : Bool) (s t : R) (a v : Fin 8 → R) :
    alphaOperator d k s t a v 6 = alphaCore d k s t a v 6 := by
  cases d <;> cases k <;>
    simp [alphaCore, alphaMatrix, alphaOperator, galoisMap, galoisSign, fieldMul, h,
      fin8_sum, Pi.add_apply, smul_eq_mul] <;> ring

private theorem alpha_core_7 (d k : Bool) (s t : R) (a v : Fin 8 → R) :
    alphaOperator d k s t a v 7 = alphaCore d k s t a v 7 := by
  cases d <;> cases k <;>
    simp [alphaCore, alphaMatrix, alphaOperator, galoisMap, galoisSign, fieldMul, h,
      fin8_sum, Pi.add_apply, smul_eq_mul] <;> ring

private theorem alphaOperator_eq_core (d k : Bool) (s t : R) (a v : Fin 8 → R) :
    alphaOperator d k s t a v = alphaCore d k s t a v := by
  funext i
  fin_cases i

  · exact alpha_core_0 d k s t a v

  · exact alpha_core_1 d k s t a v

  · exact alpha_core_2 d k s t a v

  · exact alpha_core_3 d k s t a v

  · exact alpha_core_4 d k s t a v

  · exact alpha_core_5 d k s t a v

  · exact alpha_core_6 d k s t a v

  · exact alpha_core_7 d k s t a v

private theorem matrix_sym_false_false_0 (s t : R) (a : Fin 8 → R) (j : Fin 8) :
    kernelWeight 0 * alphaMatrix false false s t a 0 j +
      kernelWeight j * alphaMatrix false false s t a j 0 = alphaSym false false s t a 0 j := by
  fin_cases j <;> simp [kernelWeight, alphaMatrix, alphaSym, alphaDefect, galoisSign] <;> ring

private theorem matrix_sym_false_false_1 (s t : R) (a : Fin 8 → R) (j : Fin 8) :
    kernelWeight 1 * alphaMatrix false false s t a 1 j +
      kernelWeight j * alphaMatrix false false s t a j 1 = alphaSym false false s t a 1 j := by
  fin_cases j <;> simp [kernelWeight, alphaMatrix, alphaSym, alphaDefect, galoisSign] <;> ring

private theorem matrix_sym_false_false_2 (s t : R) (a : Fin 8 → R) (j : Fin 8) :
    kernelWeight 2 * alphaMatrix false false s t a 2 j +
      kernelWeight j * alphaMatrix false false s t a j 2 = alphaSym false false s t a 2 j := by
  fin_cases j <;> simp [kernelWeight, alphaMatrix, alphaSym, alphaDefect, galoisSign] <;> ring

private theorem matrix_sym_false_false_3 (s t : R) (a : Fin 8 → R) (j : Fin 8) :
    kernelWeight 3 * alphaMatrix false false s t a 3 j +
      kernelWeight j * alphaMatrix false false s t a j 3 = alphaSym false false s t a 3 j := by
  fin_cases j <;> simp [kernelWeight, alphaMatrix, alphaSym, alphaDefect, galoisSign] <;> ring

private theorem matrix_sym_false_false_4 (s t : R) (a : Fin 8 → R) (j : Fin 8) :
    kernelWeight 4 * alphaMatrix false false s t a 4 j +
      kernelWeight j * alphaMatrix false false s t a j 4 = alphaSym false false s t a 4 j := by
  fin_cases j <;> simp [kernelWeight, alphaMatrix, alphaSym, alphaDefect, galoisSign] <;> ring

private theorem matrix_sym_false_false_5 (s t : R) (a : Fin 8 → R) (j : Fin 8) :
    kernelWeight 5 * alphaMatrix false false s t a 5 j +
      kernelWeight j * alphaMatrix false false s t a j 5 = alphaSym false false s t a 5 j := by
  fin_cases j <;> simp [kernelWeight, alphaMatrix, alphaSym, alphaDefect, galoisSign] <;> ring

private theorem matrix_sym_false_false_6 (s t : R) (a : Fin 8 → R) (j : Fin 8) :
    kernelWeight 6 * alphaMatrix false false s t a 6 j +
      kernelWeight j * alphaMatrix false false s t a j 6 = alphaSym false false s t a 6 j := by
  fin_cases j <;> simp [kernelWeight, alphaMatrix, alphaSym, alphaDefect, galoisSign] <;> ring

private theorem matrix_sym_false_false_7 (s t : R) (a : Fin 8 → R) (j : Fin 8) :
    kernelWeight 7 * alphaMatrix false false s t a 7 j +
      kernelWeight j * alphaMatrix false false s t a j 7 = alphaSym false false s t a 7 j := by
  fin_cases j <;> simp [kernelWeight, alphaMatrix, alphaSym, alphaDefect, galoisSign] <;> ring

private theorem matrix_sym_false_true_0 (s t : R) (a : Fin 8 → R) (j : Fin 8) :
    kernelWeight 0 * alphaMatrix false true s t a 0 j +
      kernelWeight j * alphaMatrix false true s t a j 0 = alphaSym false true s t a 0 j := by
  fin_cases j <;> simp [kernelWeight, alphaMatrix, alphaSym, alphaDefect, galoisSign] <;> ring

private theorem matrix_sym_false_true_1 (s t : R) (a : Fin 8 → R) (j : Fin 8) :
    kernelWeight 1 * alphaMatrix false true s t a 1 j +
      kernelWeight j * alphaMatrix false true s t a j 1 = alphaSym false true s t a 1 j := by
  fin_cases j <;> simp [kernelWeight, alphaMatrix, alphaSym, alphaDefect, galoisSign] <;> ring

private theorem matrix_sym_false_true_2 (s t : R) (a : Fin 8 → R) (j : Fin 8) :
    kernelWeight 2 * alphaMatrix false true s t a 2 j +
      kernelWeight j * alphaMatrix false true s t a j 2 = alphaSym false true s t a 2 j := by
  fin_cases j <;> simp [kernelWeight, alphaMatrix, alphaSym, alphaDefect, galoisSign] <;> ring

private theorem matrix_sym_false_true_3 (s t : R) (a : Fin 8 → R) (j : Fin 8) :
    kernelWeight 3 * alphaMatrix false true s t a 3 j +
      kernelWeight j * alphaMatrix false true s t a j 3 = alphaSym false true s t a 3 j := by
  fin_cases j <;> simp [kernelWeight, alphaMatrix, alphaSym, alphaDefect, galoisSign] <;> ring

private theorem matrix_sym_false_true_4 (s t : R) (a : Fin 8 → R) (j : Fin 8) :
    kernelWeight 4 * alphaMatrix false true s t a 4 j +
      kernelWeight j * alphaMatrix false true s t a j 4 = alphaSym false true s t a 4 j := by
  fin_cases j <;> simp [kernelWeight, alphaMatrix, alphaSym, alphaDefect, galoisSign] <;> ring

private theorem matrix_sym_false_true_5 (s t : R) (a : Fin 8 → R) (j : Fin 8) :
    kernelWeight 5 * alphaMatrix false true s t a 5 j +
      kernelWeight j * alphaMatrix false true s t a j 5 = alphaSym false true s t a 5 j := by
  fin_cases j <;> simp [kernelWeight, alphaMatrix, alphaSym, alphaDefect, galoisSign] <;> ring

private theorem matrix_sym_false_true_6 (s t : R) (a : Fin 8 → R) (j : Fin 8) :
    kernelWeight 6 * alphaMatrix false true s t a 6 j +
      kernelWeight j * alphaMatrix false true s t a j 6 = alphaSym false true s t a 6 j := by
  fin_cases j <;> simp [kernelWeight, alphaMatrix, alphaSym, alphaDefect, galoisSign] <;> ring

private theorem matrix_sym_false_true_7 (s t : R) (a : Fin 8 → R) (j : Fin 8) :
    kernelWeight 7 * alphaMatrix false true s t a 7 j +
      kernelWeight j * alphaMatrix false true s t a j 7 = alphaSym false true s t a 7 j := by
  fin_cases j <;> simp [kernelWeight, alphaMatrix, alphaSym, alphaDefect, galoisSign] <;> ring

private theorem matrix_sym_true_false_0 (s t : R) (a : Fin 8 → R) (j : Fin 8) :
    kernelWeight 0 * alphaMatrix true false s t a 0 j +
      kernelWeight j * alphaMatrix true false s t a j 0 = alphaSym true false s t a 0 j := by
  fin_cases j <;> simp [kernelWeight, alphaMatrix, alphaSym, alphaDefect, galoisSign] <;> ring

private theorem matrix_sym_true_false_1 (s t : R) (a : Fin 8 → R) (j : Fin 8) :
    kernelWeight 1 * alphaMatrix true false s t a 1 j +
      kernelWeight j * alphaMatrix true false s t a j 1 = alphaSym true false s t a 1 j := by
  fin_cases j <;> simp [kernelWeight, alphaMatrix, alphaSym, alphaDefect, galoisSign] <;> ring

private theorem matrix_sym_true_false_2 (s t : R) (a : Fin 8 → R) (j : Fin 8) :
    kernelWeight 2 * alphaMatrix true false s t a 2 j +
      kernelWeight j * alphaMatrix true false s t a j 2 = alphaSym true false s t a 2 j := by
  fin_cases j <;> simp [kernelWeight, alphaMatrix, alphaSym, alphaDefect, galoisSign] <;> ring

private theorem matrix_sym_true_false_3 (s t : R) (a : Fin 8 → R) (j : Fin 8) :
    kernelWeight 3 * alphaMatrix true false s t a 3 j +
      kernelWeight j * alphaMatrix true false s t a j 3 = alphaSym true false s t a 3 j := by
  fin_cases j <;> simp [kernelWeight, alphaMatrix, alphaSym, alphaDefect, galoisSign] <;> ring

private theorem matrix_sym_true_false_4 (s t : R) (a : Fin 8 → R) (j : Fin 8) :
    kernelWeight 4 * alphaMatrix true false s t a 4 j +
      kernelWeight j * alphaMatrix true false s t a j 4 = alphaSym true false s t a 4 j := by
  fin_cases j <;> simp [kernelWeight, alphaMatrix, alphaSym, alphaDefect, galoisSign] <;> ring

private theorem matrix_sym_true_false_5 (s t : R) (a : Fin 8 → R) (j : Fin 8) :
    kernelWeight 5 * alphaMatrix true false s t a 5 j +
      kernelWeight j * alphaMatrix true false s t a j 5 = alphaSym true false s t a 5 j := by
  fin_cases j <;> simp [kernelWeight, alphaMatrix, alphaSym, alphaDefect, galoisSign] <;> ring

private theorem matrix_sym_true_false_6 (s t : R) (a : Fin 8 → R) (j : Fin 8) :
    kernelWeight 6 * alphaMatrix true false s t a 6 j +
      kernelWeight j * alphaMatrix true false s t a j 6 = alphaSym true false s t a 6 j := by
  fin_cases j <;> simp [kernelWeight, alphaMatrix, alphaSym, alphaDefect, galoisSign] <;> ring

private theorem matrix_sym_true_false_7 (s t : R) (a : Fin 8 → R) (j : Fin 8) :
    kernelWeight 7 * alphaMatrix true false s t a 7 j +
      kernelWeight j * alphaMatrix true false s t a j 7 = alphaSym true false s t a 7 j := by
  fin_cases j <;> simp [kernelWeight, alphaMatrix, alphaSym, alphaDefect, galoisSign] <;> ring

private theorem matrix_sym_true_true_0 (s t : R) (a : Fin 8 → R) (j : Fin 8) :
    kernelWeight 0 * alphaMatrix true true s t a 0 j +
      kernelWeight j * alphaMatrix true true s t a j 0 = alphaSym true true s t a 0 j := by
  fin_cases j <;> simp [kernelWeight, alphaMatrix, alphaSym, alphaDefect, galoisSign] <;> ring

private theorem matrix_sym_true_true_1 (s t : R) (a : Fin 8 → R) (j : Fin 8) :
    kernelWeight 1 * alphaMatrix true true s t a 1 j +
      kernelWeight j * alphaMatrix true true s t a j 1 = alphaSym true true s t a 1 j := by
  fin_cases j <;> simp [kernelWeight, alphaMatrix, alphaSym, alphaDefect, galoisSign] <;> ring

private theorem matrix_sym_true_true_2 (s t : R) (a : Fin 8 → R) (j : Fin 8) :
    kernelWeight 2 * alphaMatrix true true s t a 2 j +
      kernelWeight j * alphaMatrix true true s t a j 2 = alphaSym true true s t a 2 j := by
  fin_cases j <;> simp [kernelWeight, alphaMatrix, alphaSym, alphaDefect, galoisSign] <;> ring

private theorem matrix_sym_true_true_3 (s t : R) (a : Fin 8 → R) (j : Fin 8) :
    kernelWeight 3 * alphaMatrix true true s t a 3 j +
      kernelWeight j * alphaMatrix true true s t a j 3 = alphaSym true true s t a 3 j := by
  fin_cases j <;> simp [kernelWeight, alphaMatrix, alphaSym, alphaDefect, galoisSign] <;> ring

private theorem matrix_sym_true_true_4 (s t : R) (a : Fin 8 → R) (j : Fin 8) :
    kernelWeight 4 * alphaMatrix true true s t a 4 j +
      kernelWeight j * alphaMatrix true true s t a j 4 = alphaSym true true s t a 4 j := by
  fin_cases j <;> simp [kernelWeight, alphaMatrix, alphaSym, alphaDefect, galoisSign] <;> ring

private theorem matrix_sym_true_true_5 (s t : R) (a : Fin 8 → R) (j : Fin 8) :
    kernelWeight 5 * alphaMatrix true true s t a 5 j +
      kernelWeight j * alphaMatrix true true s t a j 5 = alphaSym true true s t a 5 j := by
  fin_cases j <;> simp [kernelWeight, alphaMatrix, alphaSym, alphaDefect, galoisSign] <;> ring

private theorem matrix_sym_true_true_6 (s t : R) (a : Fin 8 → R) (j : Fin 8) :
    kernelWeight 6 * alphaMatrix true true s t a 6 j +
      kernelWeight j * alphaMatrix true true s t a j 6 = alphaSym true true s t a 6 j := by
  fin_cases j <;> simp [kernelWeight, alphaMatrix, alphaSym, alphaDefect, galoisSign] <;> ring

private theorem matrix_sym_true_true_7 (s t : R) (a : Fin 8 → R) (j : Fin 8) :
    kernelWeight 7 * alphaMatrix true true s t a 7 j +
      kernelWeight j * alphaMatrix true true s t a j 7 = alphaSym true true s t a 7 j := by
  fin_cases j <;> simp [kernelWeight, alphaMatrix, alphaSym, alphaDefect, galoisSign] <;> ring

private theorem matrix_sym (d k : Bool) (s t : R) (a : Fin 8 → R) (i j : Fin 8) :
    kernelWeight i * alphaMatrix d k s t a i j +
      kernelWeight j * alphaMatrix d k s t a j i = alphaSym d k s t a i j := by
  cases d <;> cases k <;> fin_cases i

  · exact matrix_sym_false_false_0 s t a j

  · exact matrix_sym_false_false_1 s t a j

  · exact matrix_sym_false_false_2 s t a j

  · exact matrix_sym_false_false_3 s t a j

  · exact matrix_sym_false_false_4 s t a j

  · exact matrix_sym_false_false_5 s t a j

  · exact matrix_sym_false_false_6 s t a j

  · exact matrix_sym_false_false_7 s t a j

  · exact matrix_sym_false_true_0 s t a j

  · exact matrix_sym_false_true_1 s t a j

  · exact matrix_sym_false_true_2 s t a j

  · exact matrix_sym_false_true_3 s t a j

  · exact matrix_sym_false_true_4 s t a j

  · exact matrix_sym_false_true_5 s t a j

  · exact matrix_sym_false_true_6 s t a j

  · exact matrix_sym_false_true_7 s t a j

  · exact matrix_sym_true_false_0 s t a j

  · exact matrix_sym_true_false_1 s t a j

  · exact matrix_sym_true_false_2 s t a j

  · exact matrix_sym_true_false_3 s t a j

  · exact matrix_sym_true_false_4 s t a j

  · exact matrix_sym_true_false_5 s t a j

  · exact matrix_sym_true_false_6 s t a j

  · exact matrix_sym_true_false_7 s t a j

  · exact matrix_sym_true_true_0 s t a j

  · exact matrix_sym_true_true_1 s t a j

  · exact matrix_sym_true_true_2 s t a j

  · exact matrix_sym_true_true_3 s t a j

  · exact matrix_sym_true_true_4 s t a j

  · exact matrix_sym_true_true_5 s t a j

  · exact matrix_sym_true_true_6 s t a j

  · exact matrix_sym_true_true_7 s t a j

private theorem inner_sum (v z : Fin 8 → R) :
    weightedInner v z = ∑ i, kernelWeight i * v i * z i := by
  simp [weightedInner,kernelWeight,Fin.sum_univ_succ]
  ring

private theorem core_symmetric_formula (d k : Bool) (s t : R) (a v z : Fin 8 → R) :
    weightedInner (alphaCore d k s t a v) z + weightedInner v (alphaCore d k s t a z) =
      ∑ i, ∑ j, v i * z j * alphaSym d k s t a i j := by
  simp only [inner_sum,alphaCore,Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm (f := fun i j => kernelWeight i * (alphaMatrix d k s t a i j * v j) * z i)]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  rw [← matrix_sym]
  ring

private theorem core_basis (d k : Bool) (s t : R) (a : Fin 8 → R) (i j : Fin 8) :
    weightedInner (alphaCore d k s t a (kernelBasis i)) (kernelBasis j) +
      weightedInner (kernelBasis i) (alphaCore d k s t a (kernelBasis j)) =
      alphaSym d k s t a i j := by
  rw [core_symmetric_formula]
  simp [kernelBasis]

private theorem defect_zero_false_false (s t : R) (a : Fin 8 → R)
    (hf : negativeConstraints false false s t a) (i j : Fin 8) :
    alphaDefect false false s t a i j = 0 := by
  rcases hf with ⟨h0,h1,h2,h3,h4,h5,h6⟩
  simp only [alphaDefect, h0,h1,h2,h3,h4,h5,h6, mul_zero, add_zero]
  fin_cases i <;> fin_cases j <;> norm_num

private theorem defect_zero_false_true (s t : R) (a : Fin 8 → R)
    (hf : negativeConstraints false true s t a) (i j : Fin 8) :
    alphaDefect false true s t a i j = 0 := by
  rcases hf with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11⟩
  simp only [alphaDefect, h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11, mul_zero, add_zero]
  fin_cases i <;> fin_cases j <;> norm_num

private theorem defect_zero_true_false (s t : R) (a : Fin 8 → R)
    (hf : negativeConstraints true false s t a) (i j : Fin 8) :
    alphaDefect true false s t a i j = 0 := by
  rcases hf with ⟨h0,h1,h2,h3,h4,h5,h6⟩
  simp only [alphaDefect, h0,h1,h2,h3,h4,h5,h6, mul_zero, add_zero]
  fin_cases i <;> fin_cases j <;> norm_num

private theorem defect_zero_true_true (s t : R) (a : Fin 8 → R)
    (hf : negativeConstraints true true s t a) (i j : Fin 8) :
    alphaDefect true true s t a i j = 0 := by
  rcases hf with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11⟩
  simp only [alphaDefect, h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11, mul_zero, add_zero]
  fin_cases i <;> fin_cases j <;> norm_num

private theorem defect_zero (d k : Bool) (s t : R) (a : Fin 8 → R)
    (hf : negativeConstraints d k s t a) (i j : Fin 8) : alphaDefect d k s t a i j = 0 := by
  cases d <;> cases k
  · exact defect_zero_false_false s t a hf i j
  · exact defect_zero_false_true s t a hf i j
  · exact defect_zero_true_false s t a hf i j
  · exact defect_zero_true_true s t a hf i j

/-- The scalar part is retained; the negative components need not be skew. -/
theorem alpha_scalar_formula (d k : Bool) (s t : R) (a v z : Fin 8 → R)
    (hf : negativeConstraints d k s t a) :
    weightedInner (alphaOperator d k s t a v) z +
      weightedInner v (alphaOperator d k s t a z) =
      (-4*t*a 0 - 4*s*galoisSign k*a 4) * weightedInner v z := by
  rw [alphaOperator_eq_core,alphaOperator_eq_core,core_symmetric_formula]
  simp only [alphaSym,defect_zero d k s t a hf,zero_add]
  simp [mul_ite,Fin.sum_univ_succ,kernelWeight,weightedInner]
  ring

section Field
variable {K : Type*} [Field K] [CharZero K]

private theorem alpha_necessary_false_false (s t : K) (a : Fin 8 → K)
    (hs : ScalarSymmetric (alphaOperator false false s t a)) :
    negativeConstraints false false s t a := by
  rcases hs with ⟨c,hc⟩

  have h0 := hc (kernelBasis 0) (kernelBasis 0)

  have h1 := hc (kernelBasis 0) (kernelBasis 1)

  have h2 := hc (kernelBasis 0) (kernelBasis 2)

  have h3 := hc (kernelBasis 0) (kernelBasis 3)

  have h6 := hc (kernelBasis 0) (kernelBasis 6)

  have h7 := hc (kernelBasis 0) (kernelBasis 7)

  have h18 := hc (kernelBasis 2) (kernelBasis 2)

  have h19 := hc (kernelBasis 2) (kernelBasis 3)

  simp only [alphaOperator_eq_core,core_basis] at h0 h1 h2 h3 h6 h7 h18 h19

  change (0) + (1 * (-4*t*a 0 - 4*s*galoisSign false*a 4)) = c * weightedInner (kernelBasis 0) (kernelBasis 0) at h0

  change ((-8) * (t*a 1) + (8) * (s*a 5)) + (0) = c * weightedInner (kernelBasis 0) (kernelBasis 1) at h1

  change ((-12) * (t*a 2)) + (0) = c * weightedInner (kernelBasis 0) (kernelBasis 2) at h2

  change ((-24) * (t*a 3)) + (0) = c * weightedInner (kernelBasis 0) (kernelBasis 3) at h3

  change ((-12) * (s*a 2)) + (0) = c * weightedInner (kernelBasis 0) (kernelBasis 6) at h6

  change ((-24) * (s*a 3)) + (0) = c * weightedInner (kernelBasis 0) (kernelBasis 7) at h7

  change ((-24) * (s*a 4)) + (3 * (-4*t*a 0 - 4*s*galoisSign false*a 4)) = c * weightedInner (kernelBasis 2) (kernelBasis 2) at h18

  change ((-24) * (t*a 1) + (-24) * (s*a 5)) + (0) = c * weightedInner (kernelBasis 2) (kernelBasis 3) at h19

  norm_num [galoisSign, weightedInner, kernelBasis, Fin.ext_iff] at h0 h1 h2 h3 h6 h7 h18 h19

  change s*a 4=0 ∧ t*a 1=0 ∧ s*a 5=0 ∧ s*a 2=0 ∧ t*a 2=0 ∧ s*a 3=0 ∧ t*a 3=0

  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩

  · linear_combination ((-1/24 : K)) * h18 + ((1/8 : K)) * h0

  · linear_combination ((-1/16 : K)) * h1 + ((-1/48 : K)) * h19

  · linear_combination ((1/16 : K)) * h1 + ((-1/48 : K)) * h19

  · exact mul_eq_zero.mpr h6

  · exact mul_eq_zero.mpr h2

  · exact mul_eq_zero.mpr h7

  · exact mul_eq_zero.mpr h3

private theorem alpha_necessary_false_true (s t : K) (a : Fin 8 → K)
    (hs : ScalarSymmetric (alphaOperator false true s t a)) :
    negativeConstraints false true s t a := by
  rcases hs with ⟨c,hc⟩

  have h0 := hc (kernelBasis 0) (kernelBasis 0)

  have h1 := hc (kernelBasis 0) (kernelBasis 1)

  have h2 := hc (kernelBasis 0) (kernelBasis 2)

  have h3 := hc (kernelBasis 0) (kernelBasis 3)

  have h4 := hc (kernelBasis 0) (kernelBasis 4)

  have h5 := hc (kernelBasis 0) (kernelBasis 5)

  have h6 := hc (kernelBasis 0) (kernelBasis 6)

  have h7 := hc (kernelBasis 0) (kernelBasis 7)

  have h18 := hc (kernelBasis 2) (kernelBasis 2)

  have h19 := hc (kernelBasis 2) (kernelBasis 3)

  have h22 := hc (kernelBasis 2) (kernelBasis 6)

  have h23 := hc (kernelBasis 2) (kernelBasis 7)

  have h36 := hc (kernelBasis 4) (kernelBasis 4)

  simp only [alphaOperator_eq_core,core_basis] at h0 h1 h2 h3 h4 h5 h6 h7 h18 h19 h22 h23 h36

  change (0) + (1 * (-4*t*a 0 - 4*s*galoisSign true*a 4)) = c * weightedInner (kernelBasis 0) (kernelBasis 0) at h0

  change ((-8) * (t*a 1) + (-8) * (s*a 5)) + (0) = c * weightedInner (kernelBasis 0) (kernelBasis 1) at h1

  change ((-12) * (t*a 2)) + (0) = c * weightedInner (kernelBasis 0) (kernelBasis 2) at h2

  change ((-24) * (t*a 3)) + (0) = c * weightedInner (kernelBasis 0) (kernelBasis 3) at h3

  change ((4) * (s*a 0) + (-4) * (t*a 4)) + (0) = c * weightedInner (kernelBasis 0) (kernelBasis 4) at h4

  change ((8) * (s*a 1) + (-8) * (t*a 5)) + (0) = c * weightedInner (kernelBasis 0) (kernelBasis 5) at h5

  change ((-12) * (t*a 6)) + (0) = c * weightedInner (kernelBasis 0) (kernelBasis 6) at h6

  change ((-24) * (t*a 7)) + (0) = c * weightedInner (kernelBasis 0) (kernelBasis 7) at h7

  change ((24) * (s*a 4)) + (3 * (-4*t*a 0 - 4*s*galoisSign true*a 4)) = c * weightedInner (kernelBasis 2) (kernelBasis 2) at h18

  change ((-24) * (t*a 1) + (24) * (s*a 5)) + (0) = c * weightedInner (kernelBasis 2) (kernelBasis 3) at h19

  change ((-12) * (s*a 0) + (-12) * (t*a 4)) + (0) = c * weightedInner (kernelBasis 2) (kernelBasis 6) at h22

  change ((-24) * (s*a 1) + (-24) * (t*a 5)) + (0) = c * weightedInner (kernelBasis 2) (kernelBasis 7) at h23

  change ((8) * (t*a 0) + (8) * (s*a 4)) + (1 * (-4*t*a 0 - 4*s*galoisSign true*a 4)) = c * weightedInner (kernelBasis 4) (kernelBasis 4) at h36

  norm_num [galoisSign, weightedInner, kernelBasis, Fin.ext_iff] at h0 h1 h2 h3 h4 h5 h6 h7 h18 h19 h22 h23 h36

  change s*a 0=0 ∧ t*a 0=0 ∧ s*a 1=0 ∧ t*a 1=0 ∧ s*a 4=0 ∧ t*a 4=0 ∧ s*a 5=0 ∧ t*a 5=0 ∧ t*a 2=0 ∧ t*a 3=0 ∧ t*a 6=0 ∧ t*a 7=0

  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩

  · linear_combination ((1/8 : K)) * h4 + ((-1/24 : K)) * h22

  · linear_combination ((-1/24 : K)) * h18 + ((1/8 : K)) * h36

  · linear_combination ((1/16 : K)) * h5 + ((-1/48 : K)) * h23

  · linear_combination ((-1/16 : K)) * h1 + ((-1/48 : K)) * h19

  · linear_combination ((1/24 : K)) * h18 + ((-1/8 : K)) * h0

  · linear_combination ((-1/8 : K)) * h4 + ((-1/24 : K)) * h22

  · linear_combination ((-1/16 : K)) * h1 + ((1/48 : K)) * h19

  · linear_combination ((-1/16 : K)) * h5 + ((-1/48 : K)) * h23

  · exact mul_eq_zero.mpr h2

  · exact mul_eq_zero.mpr h3

  · exact mul_eq_zero.mpr h6

  · exact mul_eq_zero.mpr h7

private theorem alpha_necessary_true_false (s t : K) (a : Fin 8 → K)
    (hs : ScalarSymmetric (alphaOperator true false s t a)) :
    negativeConstraints true false s t a := by
  rcases hs with ⟨c,hc⟩

  have h0 := hc (kernelBasis 0) (kernelBasis 0)

  have h1 := hc (kernelBasis 0) (kernelBasis 1)

  have h2 := hc (kernelBasis 0) (kernelBasis 2)

  have h3 := hc (kernelBasis 0) (kernelBasis 3)

  have h6 := hc (kernelBasis 0) (kernelBasis 6)

  have h7 := hc (kernelBasis 0) (kernelBasis 7)

  have h18 := hc (kernelBasis 2) (kernelBasis 2)

  have h19 := hc (kernelBasis 2) (kernelBasis 3)

  simp only [alphaOperator_eq_core,core_basis] at h0 h1 h2 h3 h6 h7 h18 h19

  change (0) + (1 * (-4*t*a 0 - 4*s*galoisSign false*a 4)) = c * weightedInner (kernelBasis 0) (kernelBasis 0) at h0

  change ((-8) * (t*a 1) + (8) * (s*a 5)) + (0) = c * weightedInner (kernelBasis 0) (kernelBasis 1) at h1

  change ((12) * (s*a 6)) + (0) = c * weightedInner (kernelBasis 0) (kernelBasis 2) at h2

  change ((24) * (s*a 7)) + (0) = c * weightedInner (kernelBasis 0) (kernelBasis 3) at h3

  change ((-12) * (t*a 6)) + (0) = c * weightedInner (kernelBasis 0) (kernelBasis 6) at h6

  change ((-24) * (t*a 7)) + (0) = c * weightedInner (kernelBasis 0) (kernelBasis 7) at h7

  change ((24) * (t*a 0)) + (3 * (-4*t*a 0 - 4*s*galoisSign false*a 4)) = c * weightedInner (kernelBasis 2) (kernelBasis 2) at h18

  change ((24) * (t*a 1) + (24) * (s*a 5)) + (0) = c * weightedInner (kernelBasis 2) (kernelBasis 3) at h19

  norm_num [galoisSign, weightedInner, kernelBasis, Fin.ext_iff] at h0 h1 h2 h3 h6 h7 h18 h19

  change t*a 0=0 ∧ t*a 1=0 ∧ s*a 5=0 ∧ s*a 6=0 ∧ t*a 6=0 ∧ s*a 7=0 ∧ t*a 7=0

  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩

  · linear_combination ((1/24 : K)) * h18 + ((-1/8 : K)) * h0

  · linear_combination ((-1/16 : K)) * h1 + ((1/48 : K)) * h19

  · linear_combination ((1/16 : K)) * h1 + ((1/48 : K)) * h19

  · exact mul_eq_zero.mpr h2

  · exact mul_eq_zero.mpr h6

  · exact mul_eq_zero.mpr h3

  · exact mul_eq_zero.mpr h7

private theorem alpha_necessary_true_true (s t : K) (a : Fin 8 → K)
    (hs : ScalarSymmetric (alphaOperator true true s t a)) :
    negativeConstraints true true s t a := by
  rcases hs with ⟨c,hc⟩

  have h0 := hc (kernelBasis 0) (kernelBasis 0)

  have h1 := hc (kernelBasis 0) (kernelBasis 1)

  have h2 := hc (kernelBasis 0) (kernelBasis 2)

  have h3 := hc (kernelBasis 0) (kernelBasis 3)

  have h4 := hc (kernelBasis 0) (kernelBasis 4)

  have h5 := hc (kernelBasis 0) (kernelBasis 5)

  have h6 := hc (kernelBasis 0) (kernelBasis 6)

  have h7 := hc (kernelBasis 0) (kernelBasis 7)

  have h18 := hc (kernelBasis 2) (kernelBasis 2)

  have h19 := hc (kernelBasis 2) (kernelBasis 3)

  have h22 := hc (kernelBasis 2) (kernelBasis 6)

  have h23 := hc (kernelBasis 2) (kernelBasis 7)

  have h36 := hc (kernelBasis 4) (kernelBasis 4)

  simp only [alphaOperator_eq_core,core_basis] at h0 h1 h2 h3 h4 h5 h6 h7 h18 h19 h22 h23 h36

  change (0) + (1 * (-4*t*a 0 - 4*s*galoisSign true*a 4)) = c * weightedInner (kernelBasis 0) (kernelBasis 0) at h0

  change ((-8) * (t*a 1) + (-8) * (s*a 5)) + (0) = c * weightedInner (kernelBasis 0) (kernelBasis 1) at h1

  change ((-12) * (s*a 6)) + (0) = c * weightedInner (kernelBasis 0) (kernelBasis 2) at h2

  change ((-24) * (s*a 7)) + (0) = c * weightedInner (kernelBasis 0) (kernelBasis 3) at h3

  change ((4) * (s*a 0) + (-4) * (t*a 4)) + (0) = c * weightedInner (kernelBasis 0) (kernelBasis 4) at h4

  change ((8) * (s*a 1) + (-8) * (t*a 5)) + (0) = c * weightedInner (kernelBasis 0) (kernelBasis 5) at h5

  change ((12) * (s*a 2)) + (0) = c * weightedInner (kernelBasis 0) (kernelBasis 6) at h6

  change ((24) * (s*a 3)) + (0) = c * weightedInner (kernelBasis 0) (kernelBasis 7) at h7

  change ((24) * (t*a 0)) + (3 * (-4*t*a 0 - 4*s*galoisSign true*a 4)) = c * weightedInner (kernelBasis 2) (kernelBasis 2) at h18

  change ((24) * (t*a 1) + (-24) * (s*a 5)) + (0) = c * weightedInner (kernelBasis 2) (kernelBasis 3) at h19

  change ((12) * (s*a 0) + (12) * (t*a 4)) + (0) = c * weightedInner (kernelBasis 2) (kernelBasis 6) at h22

  change ((24) * (s*a 1) + (24) * (t*a 5)) + (0) = c * weightedInner (kernelBasis 2) (kernelBasis 7) at h23

  change ((8) * (t*a 0) + (8) * (s*a 4)) + (1 * (-4*t*a 0 - 4*s*galoisSign true*a 4)) = c * weightedInner (kernelBasis 4) (kernelBasis 4) at h36

  norm_num [galoisSign, weightedInner, kernelBasis, Fin.ext_iff] at h0 h1 h2 h3 h4 h5 h6 h7 h18 h19 h22 h23 h36

  change s*a 0=0 ∧ t*a 0=0 ∧ s*a 1=0 ∧ t*a 1=0 ∧ s*a 4=0 ∧ t*a 4=0 ∧ s*a 5=0 ∧ t*a 5=0 ∧ s*a 2=0 ∧ s*a 3=0 ∧ s*a 6=0 ∧ s*a 7=0

  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩

  · linear_combination ((1/8 : K)) * h4 + ((1/24 : K)) * h22

  · linear_combination ((1/24 : K)) * h18 + ((-1/8 : K)) * h0

  · linear_combination ((1/16 : K)) * h5 + ((1/48 : K)) * h23

  · linear_combination ((-1/16 : K)) * h1 + ((1/48 : K)) * h19

  · linear_combination ((-1/24 : K)) * h18 + ((1/8 : K)) * h36

  · linear_combination ((-1/8 : K)) * h4 + ((1/24 : K)) * h22

  · linear_combination ((-1/16 : K)) * h1 + ((-1/48 : K)) * h19

  · linear_combination ((-1/16 : K)) * h5 + ((1/48 : K)) * h23

  · exact mul_eq_zero.mpr h6

  · exact mul_eq_zero.mpr h7

  · exact mul_eq_zero.mpr h2

  · exact mul_eq_zero.mpr h3

/-- Complete division-free criterion for all four signs and every s,t. -/
theorem alpha_scalar_iff_constraints (d k : Bool) (s t : K) (a : Fin 8 → K) :
    ScalarSymmetric (alphaOperator d k s t a) ↔ negativeConstraints d k s t a := by
  constructor
  · intro hs
    cases d <;> cases k
    · exact alpha_necessary_false_false s t a hs
    · exact alpha_necessary_false_true s t a hs
    · exact alpha_necessary_true_false s t a hs
    · exact alpha_necessary_true_true s t a hs
  · intro hf
    exact ⟨-4*t*a 0 - 4*s*galoisSign k*a 4, fun v z => alpha_scalar_formula d k s t a v z hf⟩

end Field
end DesertOctavian.V146
