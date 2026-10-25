import ClassicalRH.Confluence.BackwardChain
import ClassicalRH.Confluence.BalanceLimit
import ClassicalRH.Confluence.ClipLaw
import ClassicalRH.Confluence.CloseTarget
import ClassicalRH.Confluence.CombBridge
import ClassicalRH.Confluence.ContourEngine
import ClassicalRH.Confluence.CountingConstant
import ClassicalRH.Confluence.DegreeForm
import ClassicalRH.Confluence.DenseInvariance
import ClassicalRH.Confluence.DescartesBudget
import ClassicalRH.Confluence.DressingIdentity
import ClassicalRH.Confluence.EMap
import ClassicalRH.Confluence.EichlerMetric
import ClassicalRH.Confluence.ExplicitFormulaAxiom
import ClassicalRH.Confluence.ExplicitFormulaWindows
import ClassicalRH.Confluence.FrickeDressing
import ClassicalRH.Confluence.FrickeWitness
import ClassicalRH.Confluence.GolayLeechChain
import ClassicalRH.Confluence.GoldenCycleWitness
import ClassicalRH.Confluence.GoldenLeechWitness
import ClassicalRH.Confluence.GramWitness
import ClassicalRH.Confluence.HurwitzMembership
import ClassicalRH.Confluence.InvarianceProposition
import ClassicalRH.Confluence.LPBoundEngine
import ClassicalRH.Confluence.LucasSpine
import ClassicalRH.Confluence.MagicSpecialValues
import ClassicalRH.Confluence.MembershipTarget
import ClassicalRH.Confluence.MirrorSplit
import ClassicalRH.Confluence.NiemeierBackbone
import ClassicalRH.Confluence.NodeStructure
import ClassicalRH.Confluence.PackingCell
import ClassicalRH.Confluence.PackingDictionary
import ClassicalRH.Confluence.PhotonLine
import ClassicalRH.Confluence.PoleParity
import ClassicalRH.Confluence.QuaternaryTheta
import ClassicalRH.Confluence.RamanujanAnnihilator
import ClassicalRH.Confluence.RamanujanCertificate
import ClassicalRH.Confluence.Rank2Shell
import ClassicalRH.Confluence.RankOneCriterion
import ClassicalRH.Confluence.RankOneInterlacing
import ClassicalRH.Confluence.RemainderDiscipline
import ClassicalRH.Confluence.ResolutionResidues
import ClassicalRH.Confluence.RigidityTemplate
import ClassicalRH.Confluence.SharpnessKill
import ClassicalRH.Confluence.SigmaCurvature
import ClassicalRH.Confluence.SigmaLinePositivity
import ClassicalRH.Confluence.SigmaTower
import ClassicalRH.Confluence.SignMechanism
import ClassicalRH.Confluence.SplitSquareDictionary
import ClassicalRH.Confluence.StabilityPillars
import ClassicalRH.Confluence.StabilityTheorem
import ClassicalRH.Confluence.SymmetricSumInterface
import ClassicalRH.Confluence.ThetaEngine
import ClassicalRH.Confluence.TowerSystem
import ClassicalRH.Confluence.Transport
import ClassicalRH.Confluence.UncertaintyDictionary
import ClassicalRH.Confluence.WardSigmaWeld
import ClassicalRH.Confluence.WedgeIdentity
import ClassicalRH.Confluence.WeightShiftAlgebra
import ClassicalRH.Confluence.WindingFace
import ClassicalRH.Confluence.WindowRadial
import ClassicalRH.Confluence.ZeroEnergyBridge
import ClassicalRH.Confluence.ZetaThetaBridge

/-!
# `ClassicalRH.Confluence` — the stitch

Umbrella import for the Confluence chain (2026-07-01/02): one `lake build
ClassicalRH.Confluence` elaborates the whole assembly — the two conditional RH
theorems (`vacuum_stability_implies_rh`, `CloseTarget.rh_of_norm_identity` —
RH from a perfect square), the kernel-checked reduction chain (per-place knife,
rank-one criterion + interlacing + the payment lemma), the session's welds
(the λ₁ balance lines, the rank-2 isoduality witnesses, the α-blind Descartes
budget, the Ramanujan annihilator's anatomy, the counting-constant algebra,
the Lucas spine), the proved Invariance Proposition, and the design axioms
(`weil_criterion_windows` — Weil 1952; `brs_corollary_1_1` — BRS 2020) and the
routes' open Props (`StabilityHypothesis`, `TransportHypothesis`,
`NormIdentityExists` — never axioms) and the honest sorries named in-file
(`csch_partial_fractions`).
-/
