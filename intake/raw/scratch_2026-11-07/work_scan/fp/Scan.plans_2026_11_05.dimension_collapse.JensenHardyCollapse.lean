/-
scripts/dupscan.lean — statement fingerprints for the duplicate scan (Tom 2026-11-06: "can you scan duplication").
A template: scripts/dupscan.py writes a copy with `MODULE` and `["Scan.plans_2026_11_05.dimension_collapse.JensenHardyCollapse"]` filled in and runs it with `lake env lean`.
For every theorem declared in a module whose name starts with one of ["Scan.plans_2026_11_05.dimension_collapse.JensenHardyCollapse"] it writes one line
  fingerprint <TAB> size <TAB> name <TAB> module
The fingerprint is a hash of the statement (the elaborated type) with binder names and universe levels dropped, a trailing
`_vendored` dropped, and every project name (RH.*, P2MW.*, Plans.*) reduced to its last component, so a copy renamed into
another namespace gets the same fingerprint. Equal fingerprints are candidates; scripts/dupscan.py reports them.
-/
import Scan.plans_2026_11_05.dimension_collapse.JensenHardyCollapse
open Lean

def projRoots : List String := ["RH", "P2MW", "Plans", "BrandtBridge", "OAI"]

def normName (n : Name) : String :=
  let s := n.toString
  let s := if s.endsWith "_vendored" then String.mk (s.toList.take (s.length - 9)) else s
  match n.components with
  | r :: _ => if projRoots.contains r.toString then (s.splitOn ".").getLast! else s
  | [] => s

partial def norm : Expr → String
  | .bvar i => s!"#{i}"
  | .sort _ => "S"
  | .const n _ => normName n
  | .app f a => s!"({norm f} {norm a})"
  | .lam _ t b _ => s!"λ{norm t}.{norm b}"
  | .forallE _ t b _ => s!"∀{norm t}.{norm b}"
  | .letE _ t v b _ => s!"let {norm t}:={norm v};{norm b}"
  | .lit (.natVal k) => toString k
  | .lit (.strVal s) => s!"\"{s}\""
  | .mdata _ e => norm e
  | .proj s i e => s!"π{normName s}.{i}({norm e})"
  | .fvar _ => "?f" | .mvar _ => "?m"

run_meta do
  let env ← getEnv
  let mods := env.header.moduleNames
  let prefixes : List String := ["Scan.plans_2026_11_05.dimension_collapse.JensenHardyCollapse"]
  let mut out : Array String := #[]
  for (n, ci) in env.constants.toList do
    if n.isInternal then continue
    let .thmInfo _ := ci | continue
    let some i := env.getModuleIdxFor? n | continue
    let some m := mods[i.toNat]? | continue
    unless prefixes.any (fun p => m.toString.startsWith p) do continue
    let s := norm ci.type
    out := out.push s!"{hash s}\t{s.length}\t{n}\t{m}"
  IO.FS.writeFile "work_scan/fp/Scan.plans_2026_11_05.dimension_collapse.JensenHardyCollapse.tsv" ("\n".intercalate out.toList ++ "\n")
  logInfo s!"dupscan: {out.size} theorems"
