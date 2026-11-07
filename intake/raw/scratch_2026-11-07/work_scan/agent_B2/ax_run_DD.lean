import Lean
import Scan.plans_2026_11_03.door_debruijn.DoorDeBruijn
open Lean Elab Command Meta

run_meta do
  let env ← getEnv
  let some idx := env.getModuleIdx? `Scan.plans_2026_11_03.door_debruijn.DoorDeBruijn | throwError "no module"
  let mut out := #[]
  for n in env.header.moduleData[idx.toNat]!.constNames do
    let some ci := env.find? n | continue
    match ci with
    | .thmInfo _ =>
      let axs ← collectAxioms n
      let ax := axs.toList.map toString |>.filter (· != "propext") |>.filter (· != "Classical.choice") |>.filter (· != "Quot.sound")
      out := out.push s!"{n}\t{ax}"
    | _ => pure ()
  IO.println (String.intercalate "\n" out.toList)
