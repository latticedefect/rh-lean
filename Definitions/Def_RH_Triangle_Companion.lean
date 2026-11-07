-- GENERATED definitions from intake/raw/plans_2026-11-03/companion/Companion.lean@eb55ab4f (whole file; commit eb55ab4f, the global companion Frobenius on doubled windows; canonical for the copies in FillM3M7 and WidenPrime) :: RH.Plans.Companion.tau, RH.Plans.Companion.Hn, RH.Plans.Companion.Vop, RH.Plans.Companion.Wop, RH.Plans.Companion.Pair, RH.Plans.Companion.Fp, RH.Plans.Companion.Tdiag, RH.Plans.Companion.Pint, RH.Plans.Companion.trC, RH.Plans.Companion.ip, RH.Plans.Companion.lefschetz, RH.Plans.Companion.archPart, RH.Plans.Companion.mode, RH.Plans.Companion.CompanionQ, RH.Plans.Companion.CompanionUnitary, RH.Plans.Companion.RamanujanBound, RH.Plans.Companion.WeilTriangle, RH.Plans.Companion.HeckeSelfAdjointW
-- (intake copy intake/raw/plans_2026-11-03/companion/Companion.lean; laid out at the pin as module Plans.Nov03.Companion = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit41 (Stage 2 spans; namespaces `RH.Plans.RHCurves` -> `RH.RHCurves`, `RH.Plans.Horn` -> `RH.Horn`, `RH.Plans.HornWick` -> `RH.HornWick`, `RH.Plans.SheetSwap` -> `RH.SheetSwap`, `RH.Plans.StepanovChase` -> `RH.StepanovChase`, `RH.Plans.Screw` -> `RH.Screw`, `RH.Plans.Companion` -> `RH.Companion`, `RH.Plans.TriangleFamily` -> `RH.TriangleFamily`, `RH.Plans.TriangleGeometric` -> `RH.TriangleGeometric`).
-- Do not edit; frozen at Gate A.
import Definitions.Def_RH_NaturalHodge
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Algebra.Group.Action.Pi
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.GroupWithZero.Action.Defs
import Mathlib.Algebra.GroupWithZero.Action.Pi
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Module.Equiv.Basic
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.Prod
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Algebra.Ring.CompTypeclasses
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Algebra.Ring.Nat
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Real.Basic
import Mathlib.GroupTheory.GroupAction.Ring
import Mathlib.LinearAlgebra.Prod
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.NumberTheory.ArithmeticFunction.Defs
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Order.Interval.Finset.Defs
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Order.Interval.Set.Defs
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

namespace RH.Companion

section
open MeasureTheory
open RH.Thesis RH.NaturalHodge

/-- The translation `τ_t g = g (· + t)`, as a linear map on functions of the centred log coordinate `w`. -/
noncomputable def tau (t : ℝ) : (ℝ → ℝ) →ₗ[ℝ] (ℝ → ℝ) := LinearMap.funLeft ℝ ℝ (fun w => w + t)

end

end RH.Companion

namespace RH.Companion

section
open MeasureTheory
open RH.Thesis RH.NaturalHodge

/-- `heckeW n` (`g ↦ √n (g(· + log n) + g(· − log n))`) as a linear map. For `n = p` prime this is `T_p`;
for `n = p^k` it is `α^k + ᾱ^k` (see `trC_Fp_pow`). -/
noncomputable def Hn (n : ℕ) : (ℝ → ℝ) →ₗ[ℝ] (ℝ → ℝ) where
  toFun := heckeW n
  map_add' f g := by
    funext w
    simp only [heckeW, Pi.add_apply]
    ring
  map_smul' c f := by
    funext w
    simp only [heckeW, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

end

end RH.Companion

namespace RH.Companion

section
open MeasureTheory
open RH.Thesis RH.NaturalHodge

/-- The two halves of the Hecke operator: `V_n = √n τ_{log n}` (eigenvalue `n^s` on the mode `e^{(s−½)w}`) and
`W_n = √n τ_{−log n}` (eigenvalue `n^{1−s}`). -/
noncomputable def Vop (n : ℕ) : (ℝ → ℝ) →ₗ[ℝ] (ℝ → ℝ) := Real.sqrt n • tau (Real.log n)

end

end RH.Companion

namespace RH.Companion

section
open MeasureTheory
open RH.Thesis RH.NaturalHodge

noncomputable def Wop (n : ℕ) : (ℝ → ℝ) →ₗ[ℝ] (ℝ → ℝ) := Real.sqrt n • tau (-Real.log n)

end

end RH.Companion

namespace RH.Companion

section
open MeasureTheory
open RH.Thesis RH.NaturalHodge

abbrev Pair := (ℝ → ℝ) × (ℝ → ℝ)

end

end RH.Companion

namespace RH.Companion

section
open MeasureTheory
open RH.Thesis RH.NaturalHodge

/-- **The Frobenius companion at `p` on doubled windows**: `F_p (u, v) = (T_p u − p v, u)`, the window analogue of the
sealed `frobenius` `[[T_p, −p],[1, 0]]`. `T_p = heckeW p` (unnormalised: photon eigenvalue `p + 1`, so the photon
companion is `[[p+1, −p],[1, 0]]` of charpoly `(X − 1)(X − p)`, as in `photon_frobenius_charpoly`). -/
noncomputable def Fp (p : ℕ) : Module.End ℝ Pair :=
  LinearMap.prod (Hn p ∘ₗ LinearMap.fst ℝ _ _ - (p : ℝ) • LinearMap.snd ℝ _ _) (LinearMap.fst ℝ _ _)

end

end RH.Companion

namespace RH.Companion

section
open MeasureTheory
open RH.Thesis RH.NaturalHodge

/-- `T_p` acting on both factors (the scalar block `T_p · 1`). -/
noncomputable def Tdiag (p : ℕ) : Module.End ℝ Pair := LinearMap.prodMap (Hn p) (Hn p)

end

end RH.Companion

namespace RH.Companion

section
open MeasureTheory
open RH.Thesis RH.NaturalHodge

/-- **The intertwiner**: `F_p P = P diag(V_p, W_p)` with `P (a, b) = (V_p a + W_p b, a + b)`. So the companion is
conjugate (where `P` is invertible, i.e. where `V_p − W_p` is) to the commuting pair `(V_p, W_p) = (√p τ_{log p}, √p τ_{−log p})`:
its "eigenvalues" `p^s` and `p^{1−s}` on the mode `e^{(s−½)w}`. -/
noncomputable def Pint (p : ℕ) : Module.End ℝ Pair :=
  LinearMap.prod (Vop p ∘ₗ LinearMap.fst ℝ _ _ + Wop p ∘ₗ LinearMap.snd ℝ _ _) (LinearMap.fst ℝ _ _ + LinearMap.snd ℝ _ _)

end

end RH.Companion

namespace RH.Companion

section
open MeasureTheory
open RH.Thesis RH.NaturalHodge

/-- The block trace of an endomorphism of the doubled space: `Tr Φ = π₁ Φ ι₁ + π₂ Φ ι₂`, valued in the operators on windows. -/
noncomputable def trC (Φ : Module.End ℝ Pair) : Module.End ℝ (ℝ → ℝ) :=
  LinearMap.fst ℝ _ _ ∘ₗ Φ ∘ₗ LinearMap.inl ℝ _ _ + LinearMap.snd ℝ _ _ ∘ₗ Φ ∘ₗ LinearMap.inr ℝ _ _

end

end RH.Companion

namespace RH.Companion

section
open MeasureTheory
open RH.Thesis RH.NaturalHodge

/-- The window pairing `⟨u, v⟩ = ∫ u(w) v(w) dw`. -/
noncomputable def ip (u v : ℝ → ℝ) : ℝ := ∫ w, u w * v w

end

end RH.Companion

namespace RH.Companion

section
open MeasureTheory
open RH.Thesis RH.NaturalHodge

/-- **The Lefschetz operator of the prime comb**: `𝓟_x = Σ_{n ≤ x} (Λ(n)/n) · heckeW n`. For `n = p^k` the summand is
`(log p / p^k) · Tr F_p^k` (`trC_Fp_pow`): the sealed `frobSeries` evaluated on the critical line. -/
noncomputable def lefschetz (x : ℝ) : Module.End ℝ (ℝ → ℝ) :=
  ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (ArithmeticFunction.vonMangoldt n / (n : ℝ)) • Hn n

end

end RH.Companion

namespace RH.Companion

section
open MeasureTheory
open RH.Thesis RH.NaturalHodge

/-- The non-prime part of the Weil form: `2 M₀² + (1/π) ∫₀^∞ ĝ² k`. -/
noncomputable def archPart (g : ℝ → ℝ) : ℝ :=
  2 * poleMoment g ^ 2 + (1 / Real.pi) * ∫ τ in Set.Ioi (0 : ℝ), cosTransform g τ ^ 2 * archKernel τ

end

end RH.Companion

namespace RH.Companion

section
open MeasureTheory
open RH.Thesis RH.NaturalHodge

/-- The mode `e_c (w) = e^{c w}` (`c = s − ½`; the photon is `c = ±½`, `s = 1` or `0`). -/
noncomputable def mode (c : ℝ) : ℝ → ℝ := fun w => Real.exp (c * w)

end

end RH.Companion

namespace RH.Companion

section
open MeasureTheory
open RH.Thesis RH.NaturalHodge

/-- The `F_p`-invariant quadratic form on doubled windows, written with the single quadratic form `W_y` (no
polarisation): `Q(u, v) = ½(W(u) + W(u − T_p v) − W(T_p v)) + p W(v)`, which is `W(u) − 𝔚(u, T_p v) + p W(v)` when `W`
has a polar form `𝔚`. At `v = 0` it is `W(u)`. -/
noncomputable def CompanionQ (y : ℝ) (p : ℕ) (u v : ℝ → ℝ) : ℝ :=
  (weilForm y u + weilForm y (u - heckeW p v) - weilForm y (heckeW p v)) / 2 + (p : ℝ) * weilForm y v

end

end RH.Companion

namespace RH.Companion

section
open MeasureTheory
open RH.Thesis RH.NaturalHodge

/-- **Condition (3) of FRAMING C** (an open statement; no proof): on photon-free windows the doubled form `Q_p` is
positive semidefinite for every prime `p`, i.e. `F_p / √p` is an isometry of a positive semidefinite form (unitary after
scaling), the form restricting to `W` on the first factor. (Invariance `Q(F_p (u,v)) = p Q(u,v)` is
`companionQ_invariant` below, given `T_p` is `W`-self-adjoint.) -/
def CompanionUnitary : Prop :=
  ∀ p : ℕ, p.Prime → ∀ y : ℝ, 1 < y → ∀ u v : ℝ → ℝ, IsWindow y u → IsWindow y v → IsWindow y (heckeW p v) →
    poleMoment u = 0 → poleMoment v = 0 → 0 ≤ CompanionQ y p u v

end

end RH.Companion

namespace RH.Companion

section
open MeasureTheory
open RH.Thesis RH.NaturalHodge

/-- The Ramanujan bound for the Weil metric (consequence of (3), `companionUnitary_imp_ramanujan`). -/
def RamanujanBound : Prop :=
  ∀ p : ℕ, p.Prime → ∀ y : ℝ, 1 < y → ∀ v : ℝ → ℝ, IsWindow y v → IsWindow y (heckeW p v) →
    poleMoment v = 0 → weilForm y (heckeW p v) ≤ 4 * p * weilForm y v

end

end RH.Companion

namespace RH.Companion

section
open MeasureTheory
open RH.Thesis RH.NaturalHodge

/-- Minkowski for `√W` on photon-free windows (true if `W` is a positive semidefinite quadratic form there, which needs
the polar form of `W`, i.e. the archimedean integrability; not formalised, cf. `ArchIntegrable`). -/
def WeilTriangle : Prop :=
  ∀ y : ℝ, 1 < y → ∀ a b : ℝ → ℝ, IsWindow y a → IsWindow y b → poleMoment a = 0 → poleMoment b = 0 →
    Real.sqrt (weilForm y (a - b)) ≤ Real.sqrt (weilForm y a) + Real.sqrt (weilForm y b)

end

end RH.Companion

namespace RH.Companion

section
open MeasureTheory
open RH.Thesis RH.NaturalHodge

/-- `T_p` is `W`-self-adjoint on the pair `(u, v)`, in the single-quadratic-form shape the invariance computation needs
(`𝔚(T_p u, v) = 𝔚(u, T_p v)` for the polar form `𝔚`). Not proved: it needs the polar form of `W`. -/
def HeckeSelfAdjointW (y : ℝ) (p : ℕ) (u v : ℝ → ℝ) : Prop :=
  weilForm y (heckeW p u - (p : ℝ) • v) - weilForm y (heckeW p u) + p * weilForm y u
    = p * weilForm y (u - heckeW p v) - p * weilForm y (heckeW p v) + (p : ℝ) ^ 2 * weilForm y v

end

end RH.Companion
