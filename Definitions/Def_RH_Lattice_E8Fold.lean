-- GENERATED definitions from intake/raw/plans_2026-11-01/e8fold/E8Fold.lean@3fa75e06 (whole file; commit 3fa75e06, E8 fold (canonical for gR_golden, goldE8_trace, coxE8_isometry, cartanE8_symm, c6_pow_five)) :: RH.Connect.E8Fold.coxE8, RH.Connect.E8Fold.goldE8, RH.Connect.E8Fold.cartanE8, RH.Connect.E8Fold.V, RH.Connect.E8Fold.ip, RH.Connect.E8Fold.decode, RH.Connect.E8Fold.enc, RH.Connect.E8Fold.InBox, RH.Connect.E8Fold.rootCodes, RH.Connect.E8Fold.roots, RH.Connect.E8Fold.orbVecs, RH.Connect.E8Fold.numOrbits, RH.Connect.E8Fold.cQ, RH.Connect.E8Fold.gQ, RH.Connect.E8Fold.pQ, RH.Connect.E8Fold.gR, RH.Connect.E8Fold.fG, RH.Connect.E8Fold.proj, RH.Connect.E8Fold.aR, RH.Connect.E8Fold.Bf, RH.Connect.E8Fold.vR
-- (intake copy intake/raw/plans_2026-11-01/e8fold/E8Fold.lean; laid out at the pin as module Plans.Nov01.E8Fold = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit40 (Stage 2 spans; namespaces `RH.Plans.GoldenDigamma` -> `RH.GoldenDigamma`, `RH.Plans.Hammer.WeilCohnElkies` -> `RH.Hammer.WeilCohnElkies`).
-- Do not edit; frozen at Gate A.
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.Algebra.Equiv
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Algebra.Group.Action.Pi
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.GroupWithZero.Action.Defs
import Mathlib.Algebra.GroupWithZero.Action.Pi
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Algebra.Ring.Rat
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.FunLike.Equiv
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Diagonal
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.GroupTheory.GroupAction.Ring
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Logic.Equiv.Defs
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Convert
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Set
import Mathlib.Tactic.SimpRw

namespace RH.Connect.E8Fold

section
open Matrix

/-- The E₈ Coxeter element in the simple-root basis (verbatim from `GoldenFive`). -/
def coxE8 : Matrix (Fin 8) (Fin 8) ℤ := !![0, 1, 0, 0, 0, 0, 0, -1; 0, 0, 1, 0, 0, 0, 0, -1; 1, 1, 0, 0, 0, 0, 0, -1;
  0, 1, 1, 0, 0, 0, 0, -1; 0, 0, 0, 1, 0, 0, 0, -1; 0, 0, 0, 0, 1, 0, 0, -1; 0, 0, 0, 0, 0, 1, 0, -1;
  0, 0, 0, 0, 0, 0, 1, -1]

end

end RH.Connect.E8Fold

namespace RH.Connect.E8Fold

section
open Matrix

/-- `C⁶ + C⁻⁶ = C⁶ + C²⁴` (verbatim from `GoldenFive`). -/
def goldE8 : Matrix (Fin 8) (Fin 8) ℤ := !![0, 0, 0, 0, 1, -1, 0, 0; 0, -1, 0, 1, 0, 0, 0, -1; 0, 0, 0, 0, 1, 0, -1, 0;
  0, 0, 0, 0, 1, 0, 0, -1; 0, -1, 0, 1, 0, 0, 0, 0; -1, -1, 0, 1, 1, -1, 0, 0; 0, -1, -1, 1, 1, 0, -1, 0;
  0, -1, 0, 0, 1, 0, 0, -1]

end

end RH.Connect.E8Fold

namespace RH.Connect.E8Fold

section
open Matrix

/-- The E₈ Cartan matrix (Gram matrix of the simple roots; verbatim from `E8Arithmetic`). -/
def cartanE8 : Matrix (Fin 8) (Fin 8) ℤ := !![2, 0, -1, 0, 0, 0, 0, 0; 0, 2, 0, -1, 0, 0, 0, 0; -1, 0, 2, -1, 0, 0, 0, 0;
  0, -1, -1, 2, -1, 0, 0, 0; 0, 0, 0, -1, 2, -1, 0, 0; 0, 0, 0, 0, -1, 2, -1, 0; 0, 0, 0, 0, 0, -1, 2, -1;
  0, 0, 0, 0, 0, 0, -1, 2]

end

end RH.Connect.E8Fold

namespace RH.Connect.E8Fold

section
open Matrix

/-- Integer vectors in the simple-root basis. -/
abbrev V := Fin 8 → ℤ

end

end RH.Connect.E8Fold

namespace RH.Connect.E8Fold

section
open Matrix

/-- The E₈ Gram form `⟨v, w⟩ = vᵀ A w` in the simple-root basis. -/
def ip (v w : V) : ℤ := v ⬝ᵥ (cartanE8 *ᵥ w)

end

end RH.Connect.E8Fold

namespace RH.Connect.E8Fold

section
open Matrix

/-- Unpack: digit `i` of `c` in base 13, minus 6. -/
def decode (c : ℕ) : V := fun i => (((c / 13 ^ (i : ℕ)) % 13 : ℕ) : ℤ) - 6

end

end RH.Connect.E8Fold

namespace RH.Connect.E8Fold

section
open Matrix

/-- Pack: `Σᵢ (vᵢ + 6)·13ⁱ`. -/
def enc (v : V) : ℕ := ∑ i : Fin 8, (v i + 6).toNat * 13 ^ (i : ℕ)

end

end RH.Connect.E8Fold

namespace RH.Connect.E8Fold

section
open Matrix

/-- The box `[-6, 6]⁸`. -/
def InBox (w : V) : Prop := ∀ i, -6 ≤ w i ∧ w i ≤ 6

end

end RH.Connect.E8Fold

namespace RH.Connect.E8Fold

section
open Matrix

/-- The 240 roots of E₈ in the simple-root basis: the Weyl orbit of the eight simple roots under the simple reflections
`sᵢ v = v − (A v)ᵢ eᵢ` (`A` the Cartan matrix above), packed as described (generated by a closure script, then
verified below). -/
def rootCodes : List ℕ := [
  266246023, 328994540, 333821349, 334192642, 334221203, 334223400,
  334223569, 334223413, 334223582, 334225779, 334254340, 334625633,
  339452442, 402200959, 334223570, 334223583, 334225780, 334254341,
  334625634, 339452443, 402200960, 334225949, 334254510, 334625803,
  339452612, 402201129, 334256707, 334628000, 339454809, 402203326,
  334656561, 339483370, 402231887, 339854663, 402603180, 407429989,
  334256720, 334628013, 339454822, 402203339, 334656574, 339483383,
  402231900, 339854676, 402603193, 407430002, 334658771, 339485580,
  402234097, 339856873, 402605390, 407432199, 339885434, 402633951,
  407460760, 407832053, 334658940, 339485749, 402234266, 339857042,
  402605559, 407432368, 339885603, 402634120, 407460929, 407832222,
  339887800, 402636317, 407463126, 407834419, 407862980, 339887813,
  402636330, 407463139, 407834432, 407862993, 407865190, 407865359,
  334658941, 339485750, 402234267, 339857043, 402605560, 407432369,
  339885604, 402634121, 407460930, 407832223, 339887801, 402636318,
  407463127, 407834420, 407862981, 339887970, 402636487, 407463296,
  407834589, 407863150, 407865347, 339887814, 402636331, 407463140,
  407834433, 407862994, 407865191, 339887983, 402636500, 407463309,
  407834602, 407863163, 339890180, 402638697, 407465506, 407836799,
  339918741, 402667258, 407494067, 340290034, 403038551, 345116843,
  470613877, 412692169, 475440686, 408236653, 413063462, 475811979,
  407893921, 408265214, 413092023, 475840540, 407867557, 407896118,
  408267411, 413094220, 475842737, 407865529, 407867726, 407896287,
  408267580, 413094389, 475842906, 407865373, 407867570, 407896131,
  408267424, 413094233, 475842750, 407867739, 407896300, 408267593,
  413094402, 475842919, 407898497, 408269790, 413096599, 475845116,
  408298351, 413125160, 475873677, 413496453, 476244970, 481071779,
  407865361, 407865530, 407867727, 407896288, 408267581, 413094390,
  475842907, 407867740, 407896301, 408267594, 413094403, 475842920,
  407898498, 408269791, 413096600, 475845117, 408298352, 413125161,
  475873678, 413496454, 476244971, 481071780, 407898667, 408269960,
  413096769, 475845286, 408298521, 413125330, 475873847, 413496623,
  476245140, 481071949, 408300718, 413127527, 475876044, 413498820,
  476247337, 481074146, 413527381, 476275898, 481102707, 481474000,
  408300731, 413127540, 475876057, 413498833, 476247350, 481074159,
  413527394, 476275911, 481102720, 481474013, 413529591, 476278108,
  481104917, 481476210, 481504771, 413529760, 476278277, 481105086,
  481476379, 481504940, 481507137, 481507150, 413529761, 476278278,
  481105087, 481476380, 481504941, 481507138, 481507307, 481507151,
  481507320, 481509517, 481538078, 481909371, 486736180, 549484697
]

end

end RH.Connect.E8Fold

namespace RH.Connect.E8Fold

section
open Matrix

/-- The 240 roots, decoded. -/
def roots : List V := rootCodes.map decode

end

end RH.Connect.E8Fold

namespace RH.Connect.E8Fold

section
open Matrix

/-- The orbit list `v, g v, g² v, …, g^(n-1) v`. -/
def orbVecs (g : Matrix (Fin 8) (Fin 8) ℤ) (n : ℕ) (v : V) : List V := (List.range n).map fun k => (g ^ k) *ᵥ v

end

end RH.Connect.E8Fold

namespace RH.Connect.E8Fold

section
open Matrix

/-- The number of orbits, counted as orbit minima: the roots whose packed code is `≤` the code of every vector in their
orbit.  When every orbit has `n` distinct elements, each orbit has exactly one minimum, so this is the orbit count. -/
def numOrbits (g : Matrix (Fin 8) (Fin 8) ℤ) (n : ℕ) : ℕ :=
  (rootCodes.filter fun c => (orbVecs g n (decode c)).all fun w => decide (c ≤ enc w)).length

end

end RH.Connect.E8Fold

namespace RH.Connect.E8Fold

section
open Matrix

/-- The Coxeter element as a rational matrix. -/
def cQ : Matrix (Fin 8) (Fin 8) ℚ := (Int.castRingHom ℚ).mapMatrix coxE8

end

end RH.Connect.E8Fold

namespace RH.Connect.E8Fold

section
open Matrix

/-- The golden operator `G = C⁶ + C²⁴` as a rational matrix. -/
def gQ : Matrix (Fin 8) (Fin 8) ℚ := (Int.castRingHom ℚ).mapMatrix goldE8

end

end RH.Connect.E8Fold

namespace RH.Connect.E8Fold

section
open Matrix

/-- `P = G + ½·I`. -/
def pQ : Matrix (Fin 8) (Fin 8) ℚ := gQ + (1 / 2 : ℚ) • 1

end

end RH.Connect.E8Fold

namespace RH.Connect.E8Fold

section
open Matrix
open Module LinearMap

/-- The golden operator over ℝ, as a matrix and as an endomorphism of `ℝ⁸` (simple-root coordinates). -/
def gR : Matrix (Fin 8) (Fin 8) ℝ := (Int.castRingHom ℝ).mapMatrix goldE8

end

end RH.Connect.E8Fold

namespace RH.Connect.E8Fold

section
open Matrix
open Module LinearMap

/-- `G` as an endomorphism of `ℝ⁸`; `Matrix.toLinAlgEquiv'` is an algebra isomorphism. -/
noncomputable def fG : Module.End ℝ (Fin 8 → ℝ) := Matrix.toLinAlgEquiv' gR

end

end RH.Connect.E8Fold

namespace RH.Connect.E8Fold

section
open Matrix
open Module LinearMap

/-- The projector `E t = (½ + t/10)·1 + (t/5)·G` (for `t = ±√5`: the projector onto the `(t − 1)/2`-eigenspace of `G`). -/
noncomputable def proj (t : ℝ) : Module.End ℝ (Fin 8 → ℝ) := (1 / 2 + t / 10 : ℝ) • 1 + (t / 5 : ℝ) • fG

end

end RH.Connect.E8Fold

namespace RH.Connect.E8Fold

section
open Matrix
open Module LinearMap

/-- The Gram matrix of the simple roots (the E₈ Cartan matrix) over ℝ: the Euclidean metric in simple-root coordinates. -/
def aR : Matrix (Fin 8) (Fin 8) ℝ := (Int.castRingHom ℝ).mapMatrix cartanE8

end

end RH.Connect.E8Fold

namespace RH.Connect.E8Fold

section
open Matrix
open Module LinearMap

/-- The Euclidean inner product on `ℝ⁸` in simple-root coordinates: `⟨x, y⟩ = xᵀ A y`. -/
def Bf (x y : Fin 8 → ℝ) : ℝ := x ⬝ᵥ (aR *ᵥ y)

end

end RH.Connect.E8Fold

namespace RH.Connect.E8Fold

section
open Matrix
open Module LinearMap

/-- An integer vector as a real vector. -/
def vR (v : V) : Fin 8 → ℝ := fun i => (v i : ℝ)

end

end RH.Connect.E8Fold
