import Scan.plans_2026_10_31.connes_vansuijlekom.Finite
import Scan.plans_2026_10_31.connes_vansuijlekom.Full
open Lean Meta
set_option maxHeartbeats 400000

def chk (a b : Name) : MetaM Unit := do
  let env ← getEnv
  match env.find? a, env.find? b with
  | some ca, some cb =>
    try
      let ta ← instantiateTypeLevelParams ca.toConstantVal (← mkFreshLevelMVars ca.levelParams.length)
      let tb ← instantiateTypeLevelParams cb.toConstantVal (← mkFreshLevelMVars cb.levelParams.length)
      let r ← withDefault (isDefEq ta tb)
      IO.println s!"CHK\t{a}\t{b}\t{if r then "DEFEQ" else "NO"}"
    catch e => IO.println s!"CHK\t{a}\t{b}\tERR {(← e.toMessageData.toString).take 80}"
  | none, _ => IO.println s!"CHK\t{a}\t{b}\tNOA"
  | _, none => IO.println s!"CHK\t{a}\t{b}\tNOB"

run_meta do
  chk `ConnesVS.sum_ne_zero_of_even `ConnesVS.sum_ne_zero_of_even
  chk `ConnesVS.theorem_5_6 `ConnesVS.theorem_5_6
  chk `ConnesVS.trigFT_eq `ConnesVS.trigFT_eq
  chk `ConnesVS.comm_identity `ConnesVS.comm_identity
  chk `ConnesVS.real_roots_even `ConnesVS.real_roots_even
  chk `ConnesVS.dot_mulVec_comm `ConnesVS.dot_mulVec_comm
  chk `ConnesVS.trigFT_ne_zero `ConnesVS.trigFT_ne_zero
  chk `ConnesVS.IsTrigForm.comm `ConnesVS.IsTrigForm.comm
  chk `ConnesVS.psd_sub_of_eigenvalues `ConnesVS.psd_sub_of_eigenvalues
  chk `ConnesVS.IsTrigForm.a_even `ConnesVS.IsTrigForm.a_even
  chk `ConnesVS.IsTrigForm.off `ConnesVS.IsTrigForm.off
  chk `ConnesVS.Ppoly_eq `ConnesVS.Ppoly_eq
  chk `ConnesVS.Idx.neg_neg `ConnesVS.Idx.neg_neg
  chk `ConnesVS.IsTrigForm.diag `ConnesVS.IsTrigForm.diag
  chk `ConnesVS.Dp_selfadjoint `ConnesVS.Dp_selfadjoint
  chk `ConnesVS.real_roots_of_ker `ConnesVS.real_roots_of_ker
  chk `ConnesVS.IsTrigForm.b_odd `ConnesVS.IsTrigForm.b_odd
  chk `ConnesVS.mulVec_x_mul_ker `ConnesVS.mulVec_x_mul_ker
  chk `ConnesVS.theorem_5_6_eig `ConnesVS.theorem_5_6_eig
