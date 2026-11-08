import LatticeIntegral
import LatticeClosure

namespace DesertOctavian

abbrev Vec3 := Fin 8 → ZMod 3

def residueN (c : Vec3) : ZMod 3 :=
  1 * c 0 ^ 2 +
  -2 * c 0 * c 2 +
  8 * c 0 * c 3 +
  3 * c 0 * c 6 +
  1 * c 1 ^ 2 +
  -4 * c 1 * c 2 +
  -2 * c 1 * c 5 +
  3 * c 1 * c 7 +
  7 * c 2 ^ 2 +
  -16 * c 2 * c 3 +
  1 * c 2 * c 4 +
  4 * c 2 * c 5 +
  -4 * c 2 * c 6 +
  -8 * c 2 * c 7 +
  31 * c 3 ^ 2 +
  1 * c 3 * c 5 +
  16 * c 3 * c 6 +
  6 * c 3 * c 7 +
  1 * c 4 ^ 2 +
  2 * c 5 ^ 2 +
  -6 * c 5 * c 7 +
  3 * c 6 ^ 2 +
  6 * c 7 ^ 2


def residueQ (c : Vec3) : ZMod 3 :=
  2 * c 0 * c 1 +
  -4 * c 0 * c 2 +
  3 * c 0 * c 3 +
  -3 * c 0 * c 5 +
  6 * c 0 * c 7 +
  -2 * c 1 * c 2 +
  8 * c 1 * c 3 +
  -1 * c 1 * c 4 +
  3 * c 1 * c 6 +
  4 * c 2 ^ 2 +
  -21 * c 2 * c 3 +
  5 * c 2 * c 5 +
  -8 * c 2 * c 6 +
  -8 * c 2 * c 7 +
  16 * c 3 ^ 2 +
  8 * c 3 * c 4 +
  -16 * c 3 * c 5 +
  6 * c 3 * c 6 +
  32 * c 3 * c 7 +
  2 * c 4 * c 5 +
  -6 * c 5 * c 6 +
  12 * c 6 * c 7


def residueC (c : Vec3) : ZMod 3 :=
  2 * c 0 * c 2 +
  3 * c 0 * c 4 +
  5 * c 1 * c 3 +
  3 * c 1 * c 5 +
  -3 * c 1 * c 7 +
  -2 * c 2 ^ 2 +
  -8 * c 2 * c 3 +
  -4 * c 2 * c 4 +
  -4 * c 2 * c 5 +
  3 * c 2 * c 6 +
  12 * c 3 ^ 2 +
  16 * c 3 * c 4 +
  -9 * c 3 * c 5 +
  24 * c 3 * c 7 +
  6 * c 4 * c 6 +
  -3 * c 5 ^ 2 +
  6 * c 5 * c 7


def residueE (c : Vec3) : ZMod 3 :=
  1 * c 0 * c 1 +
  -5 * c 0 * c 3 +
  -3 * c 0 * c 5 +
  3 * c 0 * c 7 +
  -3 * c 1 * c 2 +
  8 * c 1 * c 3 +
  -2 * c 1 * c 4 +
  3 * c 1 * c 6 +
  4 * c 2 ^ 2 +
  -4 * c 2 * c 3 +
  4 * c 2 * c 4 +
  6 * c 2 * c 5 +
  -4 * c 2 * c 6 +
  -7 * c 2 * c 7 +
  -24 * c 3 ^ 2 +
  1 * c 3 * c 4 +
  -16 * c 3 * c 5 +
  -9 * c 3 * c 6 +
  16 * c 3 * c 7 +
  4 * c 4 * c 5 +
  -6 * c 4 * c 7 +
  -6 * c 5 * c 6 +
  6 * c 6 * c 7


def coefficientBasis (j : Fin 8) : VecZ := fun i => if i = j then 1 else 0

def residueProduct (c d : Vec3) : Vec3 :=
  fun a => ∑ i : Fin 8, ∑ j : Fin 8, c i * d j * (Generations.octC i j a : ZMod 3)


def residueNorm (c : Vec3) : ZMod 3 := c 0 ^ 2 + c 1 ^ 2 + c 2 ^ 2 + c 3 ^ 2 + c 4 ^ 2 + 2 * c 5 ^ 2 + c 0 * c 2 + 2 * c 0 * c 3 + 2 * c 1 * c 2 + c 1 * c 5 + 2 * c 2 * c 3 + c 2 * c 4 + c 2 * c 5 + 2 * c 2 * c 6 + c 2 * c 7 + c 3 * c 5 + c 3 * c 6


def basisQ0 (c : Vec3) : ZMod 3 := c 2 ^ 2 + c 3 ^ 2 + 2 * c 0 * c 1 + 2 * c 0 * c 2 + 2 * c 1 * c 2 + 2 * c 1 * c 3 + 2 * c 1 * c 4 + c 2 * c 3 + 2 * c 2 * c 4 + c 2 * c 6 + c 2 * c 7 + 2 * c 3 * c 5 + 2 * c 3 * c 7 + 2 * c 4 * c 5


def basisC0 (c : Vec3) : ZMod 3 := 2 * c 2 ^ 2 + 2 * c 0 * c 2 + 2 * c 1 * c 3 + 2 * c 2 * c 4 + 2 * c 2 * c 5 + c 3 * c 4


def basisE0 (c : Vec3) : ZMod 3 := c 0 * c 1 + c 0 * c 3 + 2 * c 1 * c 2 + 2 * c 1 * c 3 + c 1 * c 4 + c 2 * c 3 + 2 * c 2 * c 4 + 2 * c 2 * c 5 + 2 * c 2 * c 6 + 2 * c 2 * c 7 + 2 * c 3 * c 5 + c 3 * c 7 + c 4 * c 5


def basisQ1 (c : Vec3) : ZMod 3 := 2 * c 2 ^ 2 + 2 * c 3 ^ 2 + c 0 * c 1 + c 0 * c 2 + c 0 * c 3 + c 0 * c 5 + 2 * c 1 * c 2 + c 1 * c 3 + 2 * c 1 * c 4 + c 2 * c 3 + c 2 * c 4 + 2 * c 2 * c 5 + 2 * c 2 * c 6 + 2 * c 2 * c 7 + 2 * c 3 * c 4 + c 3 * c 5 + c 3 * c 7


def basisC1 (c : Vec3) : ZMod 3 := c 2 ^ 2 + 2 * c 3 ^ 2 + 2 * c 0 * c 2 + 2 * c 1 * c 3 + c 2 * c 4 + c 2 * c 5 + 2 * c 3 * c 4 + 2 * c 3 * c 5


def basisE1 (c : Vec3) : ZMod 3 := 2 * c 2 ^ 2 + c 3 ^ 2 + 2 * c 0 * c 1 + c 0 * c 3 + 2 * c 0 * c 5 + c 1 * c 3 + c 1 * c 4 + 2 * c 2 * c 5 + c 2 * c 6 + c 2 * c 7 + c 3 * c 4 + 2 * c 3 * c 5 + 2 * c 3 * c 7


def basisQ2 (c : Vec3) : ZMod 3 := c 1 ^ 2 + 2 * c 3 ^ 2 + c 4 ^ 2 + c 0 * c 2 + c 0 * c 4 + 2 * c 0 * c 5 + c 0 * c 6 + 2 * c 0 * c 7 + c 1 * c 2 + c 1 * c 3 + c 1 * c 4 + c 1 * c 6 + 2 * c 1 * c 7 + c 2 * c 3 + 2 * c 2 * c 6 + c 2 * c 7 + c 3 * c 6 + 2 * c 4 * c 6 + c 5 * c 6 + 2 * c 5 * c 7 + c 6 * c 7


def basisC2 (c : Vec3) : ZMod 3 := c 0 ^ 2 + c 1 ^ 2 + 2 * c 3 ^ 2 + 2 * c 4 ^ 2 + c 5 ^ 2 + c 0 * c 1 + c 0 * c 2 + 2 * c 0 * c 3 + 2 * c 1 * c 4 + c 1 * c 5 + c 1 * c 6 + c 2 * c 4 + c 2 * c 5 + c 3 * c 5 + 2 * c 3 * c 6 + c 4 * c 6 + c 5 * c 6


def basisE2 (c : Vec3) : ZMod 3 := c 0 ^ 2 + 2 * c 1 ^ 2 + c 5 ^ 2 + 2 * c 0 * c 3 + c 0 * c 5 + c 0 * c 7 + 2 * c 1 * c 5 + c 1 * c 6 + c 1 * c 7 + c 2 * c 3 + 2 * c 2 * c 4 + 2 * c 2 * c 5 + c 2 * c 6 + 2 * c 2 * c 7 + 2 * c 3 * c 4 + c 3 * c 5 + 2 * c 4 * c 5 + c 4 * c 6 + 2 * c 5 * c 6 + c 5 * c 7 + 2 * c 6 * c 7


def basisQ3 (c : Vec3) : ZMod 3 := c 0 ^ 2 + 2 * c 1 ^ 2 + c 4 ^ 2 + c 0 * c 1 + c 0 * c 4 + 2 * c 0 * c 5 + c 0 * c 7 + 2 * c 1 * c 2 + 2 * c 1 * c 3 + 2 * c 1 * c 4 + c 1 * c 5 + 2 * c 1 * c 6 + 2 * c 2 * c 3 + c 2 * c 4 + c 2 * c 6 + 2 * c 3 * c 4 + 2 * c 3 * c 5 + 2 * c 3 * c 7 + 2 * c 4 * c 6 + 2 * c 5 * c 6 + 2 * c 5 * c 7 + 2 * c 6 * c 7


def basisC3 (c : Vec3) : ZMod 3 := 2 * c 1 ^ 2 + 2 * c 2 ^ 2 + c 0 * c 2 + c 1 * c 2 + c 1 * c 3 + c 1 * c 4 + c 1 * c 6 + c 2 * c 4 + 2 * c 2 * c 5 + 2 * c 3 * c 4 + 2 * c 4 * c 6


def basisE3 (c : Vec3) : ZMod 3 := c 0 ^ 2 + c 1 ^ 2 + c 2 ^ 2 + c 4 ^ 2 + 2 * c 5 ^ 2 + 2 * c 0 * c 1 + 2 * c 0 * c 3 + 2 * c 0 * c 4 + 2 * c 0 * c 6 + 2 * c 0 * c 7 + c 1 * c 2 + 2 * c 1 * c 3 + 2 * c 1 * c 5 + 2 * c 1 * c 6 + 2 * c 2 * c 3 + c 2 * c 4 + c 3 * c 4 + 2 * c 3 * c 5 + c 3 * c 7 + c 4 * c 6 + 2 * c 5 * c 6 + c 5 * c 7 + c 6 * c 7


def basisQ4 (c : Vec3) : ZMod 3 := c 2 ^ 2 + c 3 ^ 2 + c 0 * c 1 + 2 * c 0 * c 2 + 2 * c 1 * c 2 + 2 * c 1 * c 3 + c 1 * c 4 + c 2 * c 3 + c 2 * c 6 + c 2 * c 7 + c 3 * c 4 + 2 * c 3 * c 5 + 2 * c 3 * c 7 + c 4 * c 5


def basisC4 (c : Vec3) : ZMod 3 := c 2 ^ 2 + 2 * c 0 * c 2 + c 1 * c 3 + 2 * c 2 * c 4 + c 2 * c 5 + c 3 * c 4


def basisE4 (c : Vec3) : ZMod 3 := c 2 ^ 2 + c 3 ^ 2 + 2 * c 0 * c 1 + c 0 * c 3 + 2 * c 1 * c 4 + c 2 * c 4 + c 2 * c 5 + 2 * c 2 * c 6 + 2 * c 2 * c 7 + 2 * c 3 * c 4 + c 3 * c 7 + 2 * c 4 * c 5


def basisQ5 (c : Vec3) : ZMod 3 := c 3 ^ 2 + c 0 * c 1 + c 0 * c 2 + c 0 * c 3 + c 1 * c 2 + 2 * c 1 * c 3 + c 1 * c 4 + 2 * c 2 * c 3 + c 2 * c 6 + c 2 * c 7 + c 3 * c 4 + 2 * c 3 * c 5 + 2 * c 3 * c 7 + c 4 * c 5


def basisC5 (c : Vec3) : ZMod 3 := c 0 * c 2 + 2 * c 1 * c 2 + 2 * c 1 * c 3 + 2 * c 2 * c 4 + c 2 * c 5 + c 3 * c 4


def basisE5 (c : Vec3) : ZMod 3 := 2 * c 2 ^ 2 + 2 * c 0 * c 1 + c 0 * c 2 + 2 * c 1 * c 2 + 2 * c 1 * c 3 + 2 * c 1 * c 4 + 2 * c 2 * c 3 + 2 * c 2 * c 4 + 2 * c 2 * c 5 + 2 * c 2 * c 6 + 2 * c 2 * c 7 + 2 * c 3 * c 4 + 2 * c 3 * c 5 + c 3 * c 7 + 2 * c 4 * c 5


def basisQ6 (c : Vec3) : ZMod 3 := 2 * c 2 ^ 2 + c 2 * c 3


def basisC6 (_c : Vec3) : ZMod 3 := 0


def basisE6 (c : Vec3) : ZMod 3 := c 2 ^ 2 + 2 * c 2 * c 3


def basisQ7 (c : Vec3) : ZMod 3 := 2 * c 2 ^ 2 + c 2 * c 3


def basisC7 (_c : Vec3) : ZMod 3 := 0


def basisE7 (c : Vec3) : ZMod 3 := c 2 ^ 2 + 2 * c 2 * c 3


def residueTests (c : Vec3) : Prop :=
  residueNorm c = 0 ∧
  basisQ0 c = 0 ∧
  basisC0 c = 0 ∧
  basisE0 c = 0 ∧
  basisQ1 c = 0 ∧
  basisC1 c = 0 ∧
  basisE1 c = 0 ∧
  basisQ2 c = 0 ∧
  basisC2 c = 0 ∧
  basisE2 c = 0 ∧
  basisQ3 c = 0 ∧
  basisC3 c = 0 ∧
  basisE3 c = 0 ∧
  basisQ4 c = 0 ∧
  basisC4 c = 0 ∧
  basisE4 c = 0 ∧
  basisQ5 c = 0 ∧
  basisC5 c = 0 ∧
  basisE5 c = 0 ∧
  basisQ6 c = 0 ∧
  basisC6 c = 0 ∧
  basisE6 c = 0 ∧
  basisQ7 c = 0 ∧
  basisC7 c = 0 ∧
  basisE7 c = 0

def sevenResidues (c : Vec3) : Prop :=
  c = ![0, 0, 0, 0, 0, 0, 0, 0] ∨
  c = ![0, 0, 0, 0, 0, 0, 1, 0] ∨
  c = ![0, 0, 0, 0, 0, 0, 2, 0] ∨
  c = ![0, 0, 0, 0, 0, 0, 0, 1] ∨
  c = ![0, 0, 0, 0, 0, 0, 0, 2] ∨
  c = ![0, 0, 0, 1, 0, 2, 1, 2] ∨
  c = ![0, 0, 0, 2, 0, 1, 2, 1]


end DesertOctavian
