import json,os,re,sys
S="/private/tmp/claude-501/-Users-tomblackburn-Developer-rh-lean/2508b358-1889-4c9f-96ac-75d5c781ca21/scratchpad"
DST="/Users/tomblackburn/Developer/rh-lean/intake/raw/prove2me_fetch"
thm={};dfn={};miss=[]
for f in sys.argv[1:]:
    st=json.load(open(f))
    for k,v in st["thm"].items():
        if k not in thm or (v.get("solution") and not thm[k].get("solution")): thm[k]=v
    for k,v in st["def"].items(): dfn[k]=v
    miss+=st["miss"]
PAT={"sorry":r"\bsorry\b","axiom":r"\baxiom\b","native_decide":r"native_decide","implemented_by":r"implemented_by","extern":r"\bextern\b","unsafe":r"\bunsafe\b","debug_opt":r"debug\.","partial":r"\bpartial\b","opaque":r"\bopaque\b","#eval":r"#eval","#exit":r"#exit","initialize":r"\binitialize\b","run_cmd":r"run_cmd|run_elab|run_meta","elab/macro/syntax":r"^\s*(elab|macro|syntax|macro_rules|elab_rules|declare_syntax_cat)\b","IO/System":r"\b(IO|System)\.","csimp":r"@\[csimp\]","agent_text":r"(?i)ignore (all |any )?(previous|prior)|system prompt|as an ai|you are an? (ai|agent|assistant)|\bcurl\b|https?://|\bapi key\b|exfiltrat","attr_erase":r"p2m_attr_erase","skip_kernel":r"skipKernelTC|debug\.skip"}
def strip_comments(t):
    out=[];i=0;n=len(t);depth=0
    while i<n:
        if depth==0:
            if t.startswith("--",i):
                j=t.find("\n",i); i=n if j==-1 else j; continue
            if t.startswith("/-",i): depth=1; i+=2; continue
            if t[i]=='"':
                j=i+1
                while j<n and t[j]!='"':
                    if t[j]=="\\": j+=1
                    j+=1
                out.append('""'); i=j+1; continue
            out.append(t[i]); i+=1
        else:
            if t.startswith("/-",i): depth+=1; i+=2
            elif t.startswith("-/",i): depth-=1; i+=2
            else: i+=1
    return "".join(out)
def scan(text):
    code=strip_comments(text); out={}
    for n,p in PAT.items():
        c=len(re.findall(p,code,re.M))
        if c: out[n]=c
        else:
            cm=len(re.findall(p,text,re.M))
            if cm and n in ("sorry","axiom","native_decide","implemented_by","extern","unsafe","partial","opaque","#eval","debug_opt","skip_kernel"): out[n+"(comment/string only)"]=cm
    return out
def ns_of_thm(name): return name.split(".")[0]
def ns_of_def(name): return name.split("_")[0]
rows=[]
for k,v in sorted(thm.items()):
    ns=ns_of_thm(v["theorem_name"])
    d=os.path.join(DST,ns); 
    os.makedirs(d+"/Theorems",exist_ok=True); os.makedirs(d+"/Solutions",exist_ok=True)
    tp=f"{ns}/Theorems/Thm_{k}.lean"
    stmt=v["preamble"].rstrip("\n")+"\n\n"+(v.get("formal_statement") or "")+"\n"
    open(os.path.join(DST,tp),"w").write(stmt)
    sp=""; sc={}
    if v.get("solution"):
        sp=f"{ns}/Solutions/Sol_{k}.lean"
        open(os.path.join(DST,sp),"w").write(v["solution"] if v["solution"].endswith("\n") else v["solution"]+"\n")
        sc=scan(v["solution"])
    ssc=scan(v.get("formal_statement") or "")
    sub=v.get("submission") or {}
    rows.append(dict(kind="thm",key=k,name=v["theorem_name"],id=v["theorem_id"],status=v["status"],rev=v["mathlib_rev"][:7],author=v.get("created_by"),
        sub_id=sub.get("id"),sub_user=sub.get("username"),sub_status=sub.get("status"),stmt=tp,sol=sp,bytes=len(v.get("solution") or ""),scan=sc,stmt_scan=ssc,
        imports=re.findall(r'^import\s+(\S+)',(v.get("solution") or "")+"\n"+v["preamble"],re.M)))
for k,v in sorted(dfn.items()):
    ns=ns_of_def(v["definition_name"])
    d=os.path.join(DST,ns,"Definitions"); os.makedirs(d,exist_ok=True)
    p=f"{ns}/Definitions/Def_{k}.lean"
    code=v["code"] or ""
    open(os.path.join(DST,p),"w").write(code if code.endswith("\n") else code+"\n")
    rows.append(dict(kind="def",key=k,name=v["definition_name"],id=v["definition_id"],file=p,bytes=len(code),scan=scan(code),
        imports=re.findall(r'^import\s+(\S+)',code,re.M)))
json.dump(rows,open(S+"/rows.json","w"),indent=1)
print(len(thm),"theorems",len(dfn),"defs; missing:",sorted(set(miss)))
flag=[r for r in rows if r["scan"]]
print("files with scan hits:",len(flag))
agg={}
for r in rows:
    for n,c in r["scan"].items(): agg.setdefault(n,[]).append(r["key"])
for n,l in agg.items(): print(n,len(l),l[:6])
