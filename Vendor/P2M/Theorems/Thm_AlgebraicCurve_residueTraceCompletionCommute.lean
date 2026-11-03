import Mathlib
import Vendor.FLT.Definitions.Def_AlgebraicCurve_DivisorClassGroup
import Vendor.FLT.Definitions.Def_AlgebraicCurve_RatFuncPlaces
import Vendor.FLT.Definitions.Def_AlgebraicCurve_IsCurveOver
import Vendor.P2M.Definitions.Def_ModularCurve_CanonicalDivisor
import Vendor.P2M.Definitions.Def_ModularCurve_CanonicalDivisorUniformizer
import Vendor.P2M.Definitions.Def_AlgebraicCurve_Repartitions
import Vendor.P2M.Definitions.Def_AlgebraicCurve_AdelicIndex
import Vendor.P2M.Definitions.Def_AlgebraicCurve_CanonicalDivisor
import Vendor.P2M.Definitions.Def_AlgebraicCurve_LocalResidue
import Vendor.FLT.Definitions.Def_AlgebraicCurve_DivisorPushPull
import Vendor.FLT.Definitions.Def_DedekindDomain_AdicValuation_InlineSpecific
import Vendor.P2M.Definitions.Def_AlgebraicCurve_PlaceCompletion
import Vendor.P2M.Definitions.Def_AlgebraicCurve_TateResidueCurrency
import Vendor.P2M.Definitions.Def_AlgebraicCurve_CanonicalLocalResidueInstance
import P2M.Util
import Vendor.P2M.Sol.S_AlgebraicCurve_residueTraceCompletionCommute

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false

theorem AlgebraicCurve.residueTraceCompletionCommute
    {K F E : Type*} [Field K] [Field F] [Algebra K F]
    [Field E] [Algebra K E] [Algebra E F] [IsScalarTower K E F]
    [Algebra.IsIntegral E F]
    [∀ u : AlgebraicCurve.Place K E, u.FiniteResidue]
    [AlgebraicCurve.IsCurveOver K F] [AlgebraicCurve.IsCurveOver K E] [PerfectField K]
    [Nontrivial Ω[F⁄K]] [∀ w : AlgebraicCurve.Place K F, w.DCoordGenerates]
    [Algebra.IsSeparable E F] :
    ModularCurve.KwF4R1V391a.KwF4R1V391aResidueTraceCompletionCommute K F E := by p2m_exact_reverting @_root_.P2MW.S_AlgebraicCurve_residueTraceCompletionCommute.solution
