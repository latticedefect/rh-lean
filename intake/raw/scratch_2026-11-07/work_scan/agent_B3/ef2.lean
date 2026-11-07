import Scan.plans_2026_11_05.line_count.EFBridge
import Theorems
import Vendor
open Lean Meta Elab
def pn (s : Name) : Name := (Name.mkNum (`_private ++ `Scan.plans_2026_11_05.line_count.EFBridge) 0) ++ s
run_meta do
  let env ← getEnv
  for n in [`RH.Thesis.Xi.XiZeros, `RH.Thesis.Xi.xiDivisor] do
    let a := mkConst n
    let b := mkConst (pn n)
    let ta ← inferType a
    let tb ← inferType b
    logInfo m!"{n}: pub type {ta} priv type {tb}"
    let ia := (env.find? n).get!.value?
    let ib := (env.find? (pn n)).get!.value?
    logInfo m!"pub val {ia}\npriv val {ib}"
    logInfo m!"defeq: {← isDefEq a b}"
