import TieOutTactic
open Lean Meta Elab Command

/-!
# TieOutMeta — derive in Lean every statement the record proves equivalent to RH (or GRH), from RH (or GRH)

`tieOut` closes the set of statements known from a base (`RiemannHypothesis`, then `RH.AlpoClose.EveryCharacter`) under the
record's own equivalences (`∀ xs, a ↔ b`), with the matching of `TieOutTactic`: when one side follows from a known statement,
the other side, for every `xs`, is added as a theorem `RH.TieOut.<iff name less its RH. prefix> : base → ∀ xs, side`,
checked by the kernel (`addDecl`). Then every door (conclusion RH, the thesis RH, the leaf, `ζ s ≠ 0`, `L(χ, s) ≠ 0`,
`EveryCharacter`) has each input hypothesis tried against the known statements, in the context of the binders before it
(`RH.TieOut.Door.<door>.in<i> : base → ∀ earlier binders, input i`); every open statement is tried whole
(`RH.TieOut.Open.<name>`); every statement concluding `¬ P` or `False` is tried for a clash with the base
(`RH.TieOut.Clash.<name> : base → ∀ xs, False`). One JSON line per item goes to `out`; with `src`, each tie-out is also written
as Lean source (`theorem … := by tie_out …`) for the DAG.
-/

namespace RH.TieOut

open RH.TieOutTac

def jstr (s : String) : String := (Json.str s).compress

def baseType (grh : Bool) : Expr :=
  if grh then mkConst `RH.AlpoClose.EveryCharacter else mkConst `RiemannHypothesis

def baseName (grh : Bool) : String := if grh then "GRH" else "RH"

def isDoorConcl (e : Expr) : Bool :=
  e.isConstOf `RiemannHypothesis || e.isConstOf `RH.Thesis.RiemannHypothesis || e.isConstOf `RH.Hub.Leaf ||
  e.isConstOf `RH.AlpoClose.EveryCharacter ||
  (e.isAppOfArity ``Ne 3 && ((e.getArg! 1).getAppFn.isConstOf `riemannZeta ||
    (e.getArg! 1).getAppFn.isConstOf `DirichletCharacter.LFunction))

/-- Add `name : type := value` as a theorem (kernel-checked) and return its axioms, or the error. -/
def addThm (name : Name) (type value : Expr) (lps? : Option (List Name) := none) :
    MetaM (Except String (Array Name)) := do
  try
    let type ← instantiateMVars type
    let value ← instantiateMVars value
    if type.hasFVar || value.hasFVar || type.hasMVar || value.hasMVar then
      return .error "term not closed"
    let lps := lps?.getD (collectLevelParams (collectLevelParams {} type) value).params.toList
    addDecl (.thmDecl { name, levelParams := lps, type, value })
    return .ok (← collectAxioms name)
  catch e => return .error (← e.toMessageData.toString)

def row (fields : List (String × String)) : String :=
  "{" ++ ",".intercalate (fields.map fun (k, v) => jstr k ++ ":" ++ v) ++ "}"

def axStr (axs : Array Name) : String := jstr (", ".intercalate (axs.map toString).toList)

/-- A name less its leading `RH.` (the tie-outs live under `RH.TieOut`). -/
def strip (n : Name) : Name := if (`RH).isPrefixOf n then n.replacePrefix `RH .anonymous else n

/-- Binder names a reader can type: an anonymous or hygienic binder becomes `x<depth>`. -/
def sanitize (d : Nat) : Expr → Expr
  | .forallE n t b bi => .forallE (fix n) (sanitize d t) (sanitize (d + 1) b) bi
  | .lam n t b bi => .lam (fix n) (sanitize d t) (sanitize (d + 1) b) bi
  | .app f a => .app (sanitize d f) (sanitize d a)
  | .mdata m e => .mdata m (sanitize d e)
  | .proj s i e => .proj s i (sanitize d e)
  | .letE n t v b nd => .letE (fix n) (sanitize d t) (sanitize d v) (sanitize (d + 1) b) nd
  | e => e
where fix (n : Name) : Name :=
  if n.hasMacroScopes || n.isAnonymous || n.toString.any (· == '✝') then Name.mkSimple s!"x{d}" else n

/-- A statement as Lean source: full names, typed coercions and binders, proofs printed. -/
def ppStmt (e : Expr) : MetaM String := do
  withOptions (fun o => o |>.setBool `pp.fullNames true |>.setBool `pp.coercions.types true
      |>.setBool `pp.funBinderTypes true |>.setBool `pp.proofs true |>.setBool `pp.analyze true) do
    return (← ppExpr (sanitize 0 e)).pretty 110

def baseText (grh : Bool) : String := if grh then "RH.AlpoClose.EveryCharacter" else "RiemannHypothesis"

/-- The term proving a known statement, in source, under the base hypothesis `h`. -/
def knownText (grh : Bool) (k : Known) : String :=
  let hk := if grh && !k.grh then "(RH.AlpoClose.riemannHypothesis_of_everyCharacter h)" else "h"
  if k.decl.isAnonymous then (if hk == "h" then "h" else hk.drop 1 |>.dropEnd 1 |>.toString) else s!"@{k.decl} {hk}"

def thmText (dn : Name) (doc : String) (grh : Bool) (stmt : String) (tac : String) : String :=
  s!"/-- {doc} -/\ntheorem {dn} (h : {baseText grh}) :\n    {stmt.replace "\n" "\n    "} := by\n  {tac}\n"

/-- A known statement with its unfoldings, each as a known with the same proof. -/
def withUnfoldings (k : Known) : MetaM (Array Known) := do
  return (← unfoldings k.stmt).map fun s => { k with stmt := s }

/-- The run. `stmts`: the record's statements to read (name, module). -/
def tieOut (stmts : Array (Name × Name)) (out : System.FilePath) (focus : Name → Bool := fun _ => true)
    (src? : Option (System.FilePath × String) := none) : MetaM Unit := do
  let env ← getEnv
  let mut rows : Array (Name × String) := #[]
  let mut src : Array String := #[]
  -- the equivalences
  let mut iffs : Array (Name × Name) := #[]
  for (n, m) in stmts do
    let some ci := env.find? n | continue
    let isIff ← forallTelescope ci.type fun _ b => pure (b.consumeMData.isAppOfArity ``Iff 2)
    if isIff then iffs := iffs.push (n, m)
  -- the bases
  let rhId := mkLambda `h .default (baseType false) (.bvar 0)
  let grhId := mkLambda `h .default (baseType true) (.bvar 0)
  let mut known : Array Known := ← withUnfoldings { stmt := baseType false, proof := rhId, grh := false, via := `base }
  let mut nKnown := 1
  -- seeds: the tie-outs of an imported run (`RH.TieOut.<iff> : base → stmt`), GRH ones after RH ones
  let mut seeds : Array Known := #[]
  for (n, ci) in env.constants.toList do
    unless (`RH.TieOut).isPrefixOf n do continue
    if (`RH.TieOut.Door).isPrefixOf n || (`RH.TieOut.Open).isPrefixOf n || (`RH.TieOut.Clash).isPrefixOf n then continue
    let .thmInfo _ := ci | continue
    match ci.type with
    | .forallE _ b s _ =>
      if s.hasLooseBVars then continue
      let grh := b.isConstOf `RH.AlpoClose.EveryCharacter
      unless grh || b.isConstOf `RiemannHypothesis do continue
      seeds := seeds.push { stmt := s, proof := mkConst n, grh, via := n.replacePrefix `RH.TieOut .anonymous, decl := n }
    | _ => continue
  seeds := seeds.qsort (fun a b => !a.grh && b.grh)
  for k in seeds do
    known := known ++ (← withUnfoldings k)
  nKnown := nKnown + seeds.size
  let mut tied : NameSet := {}
  let mut status : Std.HashMap Name String := {}
  -- an equivalence tied by an imported run is already known
  for (c, _) in iffs do
    if env.contains (`RH.TieOut ++ strip c) then tied := tied.insert c
  for grh in [false, true] do
    if grh then
      unless env.contains `RH.AlpoClose.EveryCharacter && env.contains `RH.AlpoClose.riemannHypothesis_of_everyCharacter do
        break
      known := known ++ (← withUnfoldings { stmt := baseType true, proof := grhId, grh := true, via := `base })
      nKnown := nKnown + 1
    let mut changed := true
    let mut round := 0
    while changed && round < 40 do
      changed := false
      round := round + 1
      IO.eprintln s!"tieOut: base {baseName grh}, round {round}, {tied.size} of {iffs.size} equivalences tied or consistent"
      for (c, m) in iffs do
        if tied.contains c then continue
        let some ci := env.find? c | continue
        let us := ci.levelParams.map mkLevelParam
        let ks := known
        let res ← withLocalDeclD `h (baseType grh) fun hb => forallTelescope ci.type fun xs body => do
          let body := body.consumeMData
          let a := body.getArg! 0
          let b := body.getArg! 1
          let pa ← fromKnowns grh hb ks a
          let pb ← fromKnowns grh hb ks b
          match pa, pb with
          | some (_, ka), some (_, kb) => return some (none, s!"both sides known ({ka.via}, {kb.via})")
          | none, some (p, k) =>
            let pf := mkAppN (mkConst ``Iff.mpr) #[a, b, mkAppN (mkConst c us) xs, p]
            return some (some (← mkForallFVars xs a, ← mkLambdaFVars #[hb] (← mkLambdaFVars xs pf), k), "mpr")
          | some (p, k), none =>
            let pf := mkAppN (mkConst ``Iff.mp) #[a, b, mkAppN (mkConst c us) xs, p]
            return some (some (← mkForallFVars xs b, ← mkLambdaFVars #[hb] (← mkLambdaFVars xs pf), k), "mp")
          | none, none => return none
        match res with
        | none => pure ()
        | some (none, why) =>
          tied := tied.insert c
          rows := rows.push (m, row [("kind", jstr "iff"), ("name", jstr c.toString), ("module", jstr m.toString),
            ("status", jstr "consistent"), ("base", jstr (baseName grh)), ("why", jstr why)])
        | some (some (stmt, pf, k), dir) =>
          tied := tied.insert c
          changed := true
          let dn := `RH.TieOut ++ strip c
          match ← addThm dn (← mkArrow (baseType grh) stmt) pf ci.levelParams with
          | .ok axs =>
            known := known ++ (← withUnfoldings { stmt, proof := mkConst dn us, grh, via := c, lps := ci.levelParams, decl := dn })
            nKnown := nKnown + 1
            let doc := s!"`{baseText grh}` gives this side of the equivalence `{c}`; its other side comes from " ++
              s!"`{baseText grh}`{if k.decl.isAnonymous then "" else s!" through `{k.decl}`"}. On the proof path it ties `{c}` to the root's statement."
            src := src.push (thmText dn doc grh (← ppStmt stmt) s!"tie_out {c} using {knownText grh k}")
            rows := rows.push (m, row [("kind", jstr "iff"), ("name", jstr c.toString), ("module", jstr m.toString),
              ("status", jstr (if axs.contains ``sorryAx then "tied-sorry" else "tied")), ("base", jstr (baseName grh)),
              ("dir", jstr dir), ("from", jstr k.via.toString), ("decl", jstr dn.toString), ("axioms", axStr axs),
              ("stmt", jstr (toString (← ppExpr stmt)))])
          | .error e =>
            rows := rows.push (m, row [("kind", jstr "iff"), ("name", jstr c.toString), ("module", jstr m.toString),
              ("status", jstr "kernel-rejected"), ("base", jstr (baseName grh)), ("error", jstr e)])
  for (c, m) in iffs do
    unless tied.contains c do
      rows := rows.push (m, row [("kind", jstr "iff"), ("name", jstr c.toString), ("module", jstr m.toString),
        ("status", jstr (status.getD c "neither side known"))])
  -- the doors, and the clashes (statements concluding `¬ P` or `False`)
  IO.eprintln s!"tieOut: equivalences done ({tied.size} of {iffs.size}); doors and clashes next"
  for (d, m) in stmts do
    unless focus m do continue
    let some ci := env.find? d | continue
    let us := ci.levelParams.map mkLevelParam
    let (isDoor, isNeg, cls) ← forallTelescope ci.type fun xs body => do
      let body := body.consumeMData
      let isDoor := isDoorConcl body
      let isNeg := body.isAppOfArity ``Not 1 || body.isConstOf ``False
      let mut cls : Array (Nat × Name × Bool × Bool) := #[]
      if isDoor || isNeg then
        for i in [0:xs.size] do
          let dcl ← xs[i]!.fvarId!.getDecl
          unless ← isProp dcl.type do continue
          if dcl.binderInfo.isInstImplicit then continue
          -- a side condition of a door: it mentions a non-Prop binder that the conclusion also mentions
          let side ← (xs.extract 0 i).anyM fun y => do
            if dcl.type.containsFVar y.fvarId! && body.containsFVar y.fvarId! then
              return !(← isProp (← inferType y))
            return false
          -- a parameter condition: the non-Prop binders it mentions are scalars (ℕ, ℤ, ℚ, ℝ, ℂ) that the conclusion does
          -- not mention (`hq : q.Prime`, `h1 : 1 / 2 ≤ θ`); a condition on a function or a structure is an input
          let mentioned ← (xs.extract 0 i).filterM fun y => do
            return dcl.type.containsFVar y.fvarId! && !(← isProp (← inferType y))
          let scalar (y : Expr) : MetaM Bool := do
            let t := (← inferType y).consumeMData
            return [`Nat, `Int, `Rat, `Real, `Complex].any t.isConstOf
          let param ← pure (!mentioned.isEmpty) <&&> mentioned.allM (fun y => do
            return !body.containsFVar y.fvarId! && (← scalar y))
          cls := cls.push (i, dcl.userName.eraseMacroScopes, side, param)
      return (isDoor, isNeg, cls)
    unless isDoor || isNeg do continue
    for grh in [false, true] do
      if grh && !env.contains `RH.AlpoClose.riemannHypothesis_of_everyCharacter then continue
      if isNeg && !isDoor then
        -- a clash: every Prop binder known, and the negated statement known
        let r ← withLocalDeclD `h (baseType grh) fun hb => forallTelescope ci.type fun xs body => do
          let body := body.consumeMData
          let mut args : Array Expr := #[]
          for x in xs do
            let ty ← inferType x
            if ← isProp ty then
              match ← fromKnowns grh hb known ty with
              | some (p, _) => args := args.push p
              | none => return none
            else args := args.push x
          let vars ← xs.filterM fun x => do return !(← isProp (← inferType x))
          let core := (mkAppN (mkConst d us) args)
          if body.isAppOfArity ``Not 1 then
            match ← fromKnowns grh hb known (body.getArg! 0) with
            | some (p, k) =>
              let pf := mkApp core p
              return some (← mkForallFVars vars (mkConst ``False), ← mkLambdaFVars #[hb] (← mkLambdaFVars vars pf), k.via)
            | none => return none
          else
            return some (← mkForallFVars vars (mkConst ``False), ← mkLambdaFVars #[hb] (← mkLambdaFVars vars core), `binders)
        let some (ty, pf, via) := r | continue
        let dn := `RH.TieOut.Clash ++ strip d
        let res ← addThm dn (← mkArrow (baseType grh) ty) pf
        let st := match res with
          | .ok axs => if axs.contains ``sorryAx then "clash-sorry" else "CLASH"
          | .error e => "kernel-rejected: " ++ e
        rows := rows.push (m, row [("kind", jstr "clash"), ("name", jstr d.toString), ("module", jstr m.toString),
          ("base", jstr (baseName grh)), ("from", jstr via.toString), ("status", jstr st),
          ("axioms", match res with | .ok axs => axStr axs | .error _ => jstr "")])
        break
      -- a door: each input tried in the context of the binders before it
      let mut nIn := 0
      let mut nTied := 0
      let mut nParam := 0
      let mut inputs : Array String := #[]
      let mut decls : Array String := #[]
      let mut axAll : Array Name := #[]
      let mut bad : Array String := #[]
      for (i, nm, side, param) in cls do
        if side then continue
        nIn := nIn + 1
        let r ← withLocalDeclD `h (baseType grh) fun hb => forallBoundedTelescope ci.type (some i) fun pre rest => do
          match rest.consumeMData with
          | .forallE _ ty _ _ =>
            match ← fromKnowns grh hb known ty with
            | some (p, k) => return some (← mkForallFVars pre ty, ← mkLambdaFVars #[hb] (← mkLambdaFVars pre p), k.via, k)
            | none => return none
          | _ => return none
        match r with
        | some (ty, pf, via, k) =>
          let dn := (`RH.TieOut.Door ++ strip d).str s!"in{i}"
          match ← addThm dn (← mkArrow (baseType grh) ty) pf with
          | .ok axs =>
            nTied := nTied + 1
            let doc := s!"`{baseText grh}` gives the hypothesis `{nm}` of the door `{d}`, for the binders before it. " ++
              s!"On the proof path it ties the door's input to the root's statement."
            src := src.push (thmText dn doc grh (← ppStmt ty) s!"tie_out using {knownText grh k}")
            decls := decls.push dn.toString
            inputs := inputs.push s!"{nm}:tied({via})"
            for a in axs do
              unless axAll.contains a do axAll := axAll.push a
          | .error e => bad := bad.push e; inputs := inputs.push s!"{nm}:kernel-rejected"
        | none =>
          if param then
            nParam := nParam + 1
            inputs := inputs.push s!"{nm}:param-condition"
          else inputs := inputs.push s!"{nm}:open"
      let st := if nIn == 0 then "no input" else if nTied == nIn then "ties"
        else if nTied + nParam == nIn && nTied > 0 then "ties-given-params"
        else if nTied == 0 then "one-way" else "partial"
      -- under the GRH base, report only what GRH adds
      if grh && st != "ties" && st != "partial" && st != "ties-given-params" then continue
      rows := rows.push (m, row [("kind", jstr "door"), ("name", jstr d.toString), ("module", jstr m.toString),
        ("base", jstr (baseName grh)), ("status", jstr st), ("inputs", jstr (" ".intercalate inputs.toList)),
        ("decls", jstr (" ".intercalate decls.toList)), ("axioms", axStr axAll),
        ("kernel_errors", jstr (" | ".intercalate bad.toList))])
      if st == "ties" || st == "no input" || st == "ties-given-params" then break
  -- the open statements (their proof uses `sorryAx` directly): each tried whole against the known statements
  for (n, m) in stmts do
    unless focus m do continue
    let some ci := env.find? n | continue
    -- `ConstantInfo.value?` gives nothing for a theorem here: read the value off `thmInfo`
    let some v := (match ci with | .thmInfo t => some t.value | .defnInfo d => some d.value | _ => none) | continue
    unless v.getUsedConstants.contains ``sorryAx do continue
    let mut done := false
    for grh in [false, true] do
      if done then continue
      if grh && !env.contains `RH.AlpoClose.riemannHypothesis_of_everyCharacter then continue
      let r ← withLocalDeclD `h (baseType grh) fun hb => do
        match ← fromKnowns grh hb known ci.type with
        | some (p, k) => return some (← mkLambdaFVars #[hb] p, k.via, k)
        | none => return none
      if let some (pf, via, k) := r then
        let dn := `RH.TieOut.Open ++ strip n
        match ← addThm dn (← mkArrow (baseType grh) ci.type) pf with
        | .ok axs =>
          done := true
          let doc := s!"`{baseText grh}` gives the statement of `{n}`. On the proof path it closes `{n}` from the root's statement."
          src := src.push (thmText dn doc grh (← ppStmt ci.type) s!"tie_out using {knownText grh k}")
          rows := rows.push (m, row [("kind", jstr "open"), ("name", jstr n.toString), ("module", jstr m.toString),
            ("base", jstr (baseName grh)), ("status", jstr (if axs.contains ``sorryAx then "tied-sorry" else "tied")),
            ("from", jstr via.toString), ("decl", jstr dn.toString), ("axioms", axStr axs)])
        | .error e =>
          rows := rows.push (m, row [("kind", jstr "open"), ("name", jstr n.toString), ("module", jstr m.toString),
            ("base", jstr (baseName grh)), ("status", jstr "kernel-rejected"), ("error", jstr e)])
    unless done do
      rows := rows.push (m, row [("kind", jstr "open"), ("name", jstr n.toString), ("module", jstr m.toString),
        ("status", jstr "not from RH or GRH")])
  let outRows := (rows.filter fun (m, _) => focus m).map (·.2)
  IO.FS.writeFile out ("\n".intercalate outRows.toList ++ "\n")
  if let some (path, header) := src? then
    IO.FS.writeFile path (header ++ "\n" ++ "\n".intercalate src.toList)
  logInfo m!"tieOut: {iffs.size} equivalences read, {tied.size} tied or consistent, {nKnown} known statements; {outRows.size} rows → {out}"

end RH.TieOut
