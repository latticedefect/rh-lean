-- rh-lean intake 2026-11-17, changed from new-physics thesis_final @ 2a0272348 to compile at v4.33.1 / Mathlib 0df444a:
-- one import dropped (`YMClosure.BrandtAsAutomorphicForm`, needs FLT). Each change is marked `pin` at its line; the diff is intake/raw/thesis_final_2026-11-17/pin/YMClosure.diff.
/-
Copyright (c) 2026 Brandt-FCC-Kerr Framework.
Released under Apache 2.0 license.

Top-level import for the YM Banach closure project (chapter 15).
-/

import YMClosure.CMSZLatticeAtH167
import YMClosure.BrandtAsCMSZBigraph
import YMClosure.SpherePackingStubs
-- pin (rh-lean intake, 2026-11-17): `import YMClosure.BrandtAsAutomorphicForm` dropped (needs FLT).
import YMClosure.Theorem_YM1
import YMClosure.Theorem_YM2
import YMClosure.Theorem_YM3
import YMClosure.ClayCorollary
import YMClosure.CascadeAsProjectiveLimit
import YMClosure.BCSK25SurfaceSumLink
import YMClosure.Cha21AreaLawComposition
import YMClosure.Viazovska_E8_Cascade_d8
import YMClosure.CKMRV_Leech_Cascade_d24
import YMClosure.CNS25_SigmaModel_FromBrandt
import YMClosure.LeeYangProof
import YMClosure.LeeYangFull
import YMClosure.LeeYangClose
import YMClosure.LeeYangAsano
import YMClosure.LeeYangNSpin
import YMClosure.FourLevelPackage
import YMClosure.IntegerMassGapPositivity
import YMClosure.FoldUnfoldOperator
import YMClosure.SpinCountsByDecide
import YMClosure.StrongResolventContraction
import YMClosure.HeckeOperatorsFromFLT
import YMClosure.YangMillsAtLevel167
