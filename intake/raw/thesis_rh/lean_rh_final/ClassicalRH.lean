import ClassicalRH.BrandtData
import ClassicalRH.Confluence
import ClassicalRH.CascadeHecke
import ClassicalRH.ChebyshevIhara
import ClassicalRH.DelignePSD167
import ClassicalRH.EulerTransfer
import ClassicalRH.GeometricDeligne
import ClassicalRH.GeometricRH
import ClassicalRH.GoldenIrrationality
import ClassicalRH.HasseBound
import ClassicalRH.IharaSubstitution
import ClassicalRH.KestenMcKay
import ClassicalRH.KestenMcKayPositive
import ClassicalRH.KMLogPotentialProved
import ClassicalRH.OnoSaad
import ClassicalRH.PerLevel
import ClassicalRH.ProofChain
import ClassicalRH.RH
import ClassicalRH.RicciFlow
import ClassicalRH.SharpRamanujan167
import ClassicalRH.SigmaLocalization
import ClassicalRH.WeilExplicit
import ClassicalRH.WeilFromPhysics
import ClassicalRH.WickFunctionalEquation

-- Quarantined 2026-07-01 (audit W0, Blocker 3): moved to ClassicalRH/Routes/,
-- out of the default build. HeckeOperator has definition-level `sorry`s
-- (statements about `sorryAx`); WeilProof is circular decoration over the
-- transfer axiom; SpherePackingWire imports `Framework.Bedrock.Constants`
-- (doesn't exist in this tree) and uses invalid `public theorem` syntax.
-- Not imported here by design — see AUDIT_2026-07-01.md, Blocker 3.
import ClassicalRH.Routes.HeckeOperator
import ClassicalRH.Routes.WeilProof
