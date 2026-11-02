import json,re,sys
sys.path.insert(0,"/private/tmp/claude-501/-Users-tomblackburn-Developer-rh-lean/2508b358-1889-4c9f-96ac-75d5c781ca21/scratchpad")
from closure import load,closure,imps
PRELUDE = """
-- port helper (same pattern as the platform's p2m_exact_reverting): revert the context, then elaborate the term against the goal
open Lean Elab Tactic Meta in
elab "port_exact_reverting " e:term : tactic => do
  let g ← getMainGoal
  let lctx := (← g.getDecl).lctx
  let fvars := lctx.foldl (init := #[]) fun acc d =>
    if d.isImplementationDetail then acc else acc.push d.fvarId
  let (_, g') ← g.revert fvars (preserveOrder := true) (clearAuxDeclsInsteadOfRevert := true)
  g'.withContext do
    let tgt ← g'.getType
    let v ← Term.withSynthesize <| elabTermEnsuringType e tgt
    let v ← instantiateMVars v
    if v.hasExprMVar then throwError "port_exact_reverting: unassigned metavariables remain"
    g'.assign v
  replaceMainGoal []
"""
def strip_imports(t): return "\n".join(l for l in t.split("\n") if not re.match(r'^import\s',l))
def close_scopes(text):
    """extra 'end's for scopes left open at EOF (line-based heuristic; dotted namespaces count per component)"""
    stack=[]; incom=False
    for l in text.split("\n"):
        s=l.strip()
        if incom:
            if "-/" in s: incom=False
            continue
        if s.startswith("/-") and "-/" not in s: incom=True; continue
        if re.match(r'^(@\[[^\]]*\]\s*)?((public|private|protected)\s+)?(noncomputable\s+)?section\b',s):
            m=re.match(r'^(?:@\[[^\]]*\]\s*)?(?:(?:public|private|protected)\s+)?(?:noncomputable\s+)?section\s*(\S*)',s)
            nm=m.group(1)
            if nm.startswith("--"): nm=""
            for c in (nm.split(".") if nm else [""]): stack.append(c)
        elif re.match(r'^mutual\s*$',s):
            stack.append("")
        elif re.match(r'^namespace\s+\S+',s):
            for c in re.match(r'^namespace\s+(\S+)',s).group(1).split("."): stack.append(c)
        elif re.match(r'^end\b',s):
            m=re.match(r'^end\s+([^\s-][^\s]*)',s)
            k_=len(m.group(1).split(".")) if m else 1
            for _ in range(k_):
                if stack: stack.pop()
    return "".join("end %s\n"%n for n in reversed(stack))
KNOWN_NS=set()
MATHLIB_NS=set('Complex Real Nat Int Rat Finset Multiset Set Filter Topology MeasureTheory Polynomial PowerSeries Metric Asymptotics Function ENNReal NNReal BigOperators ArithmeticFunction Classical Matrix Module LinearMap ContinuousLinearMap InnerProductSpace Bornology Interval intervalIntegral ProbabilityTheory Fourier FourierTransform Nat.ArithmeticFunction Convolution ComplexConjugate Order List Fin Prime Equiv Finsupp Pointwise Manifold UpperHalfPlane ModularForm Differentiable Analytic Zsqrtd Real.Gamma Gamma EulerMascheroni Meromorphic'.split())
def ns_walk(text):
    """yield (lineno, fullname) for each namespace command, tracking nesting; ignores comments crudely"""
    stack=[]; incom=False; out=[]
    for i,l in enumerate(text.split("\n")):
        t=l.strip()
        if incom:
            if "-/" in t: incom=False
            continue
        if t.startswith("/-") and "-/" not in t: incom=True; continue
        m=re.match(r'^namespace\s+([^\s-][^\s]*)',t)
        if m:
            cur=[x for x in stack if x is not None]
            full=".".join(cur+[m.group(1)]) if cur else m.group(1)
            out.append((i,full)); stack.append(m.group(1)); continue
        if re.match(r'^(@\[[^\]]*\]\s*)?((public|private|protected)\s+)?(noncomputable\s+)?section\b',t):
            stack.append(None); continue
        if re.match(r'^end\b',t):
            if stack: stack.pop()
    return out
def prefixes(full):
    ps=full.split("."); return [".".join(ps[:i]) for i in range(1,len(ps)+1)]
def register_ns(text):
    for _,full in ns_walk(text):
        for p in prefixes(full): KNOWN_NS.add(p)
def inject_opens(text):
    lines=text.split("\n")
    ins={}
    for i,full in ns_walk(text):
        ks=[p for p in prefixes(full) if p in KNOWN_NS]
        if ks: ins[i]="open "+" ".join("_root_."+k for k in ks)
    out=[]
    for i,l in enumerate(lines):
        out.append(l)
        if i in ins: out.append(ins[i])
        m=re.match(r'^\s*open\s+((?:[A-Za-z0-9_.\u0080-\uffff]+\s*)+)$',l)
        if m:
            toks=[t for t in m.group(1).split() if (t in KNOWN_NS or t in MATHLIB_NS)]
            if toks: out.append("open "+" ".join("_root_."+t for t in toks))
    return "\n".join(out)
SEEN_PRIV=set()
def dedupe_private(text,n):
    """rename private decl names already used by an earlier module (single-file port: private names clash)"""
    names=set(re.findall(r'^\s*(?:@\[[^\]]*\]\s*)?private\s+(?:noncomputable\s+)?(?:def|lemma|theorem|abbrev|instance|structure|inductive)\s+([A-Za-z_][A-Za-z0-9_\'.]*)',text,re.M))
    for nm in names:
        if nm in SEEN_PRIV:
            text=re.sub(r'(?<![A-Za-z0-9_.\'])'+re.escape(nm)+r'(?![A-Za-z0-9_\'])',nm+"_p%d"%n,text)
        else: SEEN_PRIV.add(nm)
    return text
def solution_ref(sol,n):
    """return (new_text, reference to the solution constant)"""
    m=re.search(r'^namespace\s+(P2MW\.S_\S+)',sol,re.M)
    if m and re.search(r'^export\s+'+re.escape(m.group(1))+r'\s*\(solution\)',sol,re.M):
        sol=re.sub(r'^export\s+'+re.escape(m.group(1))+r'\s*\(solution\)\s*$','',sol,flags=re.M)
        return sol,m.group(1)+".solution"
    sol2,k=re.subn(r'^(theorem|lemma)(\s+)solution\b',lambda mm:f"{mm.group(1)}{mm.group(2)}Sol_{n}_solution",sol,flags=re.M)
    if k>=1: return sol2,f"Sol_{n}_solution"
    sol2,k=re.subn(r'^(\s*)(theorem|lemma)(\s+)_root_\.solution\b',lambda mm:f"{mm.group(1)}{mm.group(2)}{mm.group(3)}_root_.Sol_{n}_solution",sol,flags=re.M)
    if k>=1: return sol2,f"Sol_{n}_solution"
    return sol,None
def build(files,root,out,header=""):
    thm,dfn=load(files)
    order=closure(thm,dfn,"Theorems.Thm_"+root)
    parts=["import Mathlib\n","set_option maxHeartbeats 4000000\n","-- PORT of Prove2me closure of %s (inlined; platform Definitions/Theorems imports replaced by inline sections)\n"%root,PRELUDE+header]
    n=0; problems=[]
    for m in order:
        n+=1
        if m.startswith("Definitions.Def_"):
            k=m[16:]; code=strip_imports(dfn[k]["code"] or ""); register_ns(code)
            parts.append(f"\n-- ===== Definitions.Def_{k} =====\nsection Def_{n}\n{code}\n{close_scopes(code)}end Def_{n}\n")
        else:
            k=m[13:]; v=thm[k]
            if not v.get("solution"):
                parts.append(f"\n-- !!! {m}: no accepted solution available ({v['status']}) — statement only, NOT ported\n"); problems.append(m); continue
            sol=strip_imports(v["solution"])
            sol,ref=solution_ref(sol,n)
            if ref is None: problems.append("no solution constant found in "+m); ref="solution"
            parts.append(f"\n-- ===== Solution of {v['theorem_name']} =====\nsection\n{sol}\n{close_scopes(sol)}end\n")
            pre=strip_imports(v["preamble"])
            stm=strip_imports(v["formal_statement"]); register_ns(pre+"\n"+stm)
            for p_ in prefixes(v["theorem_name"].rsplit(".",1)[0]) if "." in v["theorem_name"] else []: KNOWN_NS.add(p_)
            stm2=re.sub(r':=\s*by\s+sorry',f":= by port_exact_reverting @{ref}",stm)
            parts.append(f"\n-- ----- statement stub {v['theorem_name']} -----\nsection\n{pre}\n{stm2}\n{close_scopes(pre+chr(10)+stm2)}end\n")
    open(out,"w").write("".join(parts))
    print(out,len(order),"modules",sum(len(p) for p in parts)//1000,"KB","problems:",problems)
if __name__=="__main__":
    build(sys.argv[3:],sys.argv[1],sys.argv[2])
