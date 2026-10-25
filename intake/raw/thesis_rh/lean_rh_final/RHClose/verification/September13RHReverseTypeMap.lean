import RHClose.DependencyMap
import RHClose.Main
import RHClose.LeeYangDoor
import RHClose.SpectralDoor
import RHClose.MoebiusDoor
import RHClose.GoldenLadder
import RHClose.GroundEnergySequence
import RHClose.ArchDominance
import RHClose.BudgetTransformLimit
import RHClose.LambdaClass
import RHClose.NewmanGeneral
import RHClose.GoldenHorizonTraceClose
import RHClose.BanachResidualClosure
import RHClose.InvoluteQToP
import RHClose.GoldenEighth
import RHClose.PolyaSpectralGap
import RHClose.GoldenHorizonVarianceQuadrature
import RHClose.GoldenHorizonWeylShares
import RHClose.GoldenInvolutionTowerWeyl
import RHClose.GlobalPeterssonLift
import RHClose.GoldenDiagonalPencil
import RHClose.GoldenWindowAdapter
import RHClose.ToothResolvedCarrier
import RHClose.GoldenPrimeToothWeight
import RHClose.ThetaDegeneracyTooth
import RHClose.PressureBesselSupplier

/-! Reverse type-dependency map for the open RHClose interfaces. -/

#rhclose_type_users RHClose.LeeYangDoor.LeeYangRepresentationWeighted
  RHClose.LeeYangDoor.LeeYangRepresentationCentered
  RHClose.SpectralDoor.SpectralApprox
  RHClose.SpectralDoor.HermitianApprox
  RHClose.SpectralDoor.EichlerApprox
  RiemannHypothesis.TheClose.StepClosure
  RHClose.MoebiusDoor.MertensSqrt
  RHClose.ArchDominance.ArchDominatesComb
  RHClose.LambdaClass.Lambda'
  RHClose.NewmanGeneral.LambdaDN
  RHClose.PolyaSpectralGap.SharpGap
  RHClose.GoldenEighth.GoldenFamilyGap
  RHClose.InvoluteQToP.GoldenPrimeWaveDirichletMatch
  RHClose.InvoluteQToP.GoldenPrimeWaveResidualMatch
  RHClose.BanachResidualClosure.GoldenPrimeWaveBanachMatch
  RHClose.BanachResidualClosure.GoldenPrimeWaveFixedPointMatch
  RHClose.BanachResidualClosure.GoldenPrimeWaveRicciScalingMatch
  RHClose.GoldenHorizonTraceClose.GoldenHorizonSecondMomentLimits

#rhclose_type_users RHClose.PolyaWeightedIdentity.polyaWeightedEnergy
  ProbabilityTheory.variance
  RHClose.GoldenHorizonTraceClose.horizonOrientationEnergy
  RHClose.GoldenHorizonTraceClose.coherentHorizonTraceSquare
  RHClose.InvoluteQToP.GoldenPrimeWaveFamily
  RHClose.DeBruijnBudget.budgetTransform
  RHClose.BudgetTransformLimit.productKernel
