import re,sys
port=sys.argv[1]
lines=open(port).read().split("\n")
STARTS=re.compile(r'^\s*(theorem|lemma|def|abbrev|instance|example|structure|inductive|class|opaque|private|protected|noncomputable|@\[|/--|/-|--|open|namespace|section|end|variable|set_option|attribute|notation|local|scoped|macro|syntax|elab|export|universe|alias|omit|include|#|public)\b|^\s*@\[|^\s*/--')
DECL=re.compile(r'^(\s*)((?:@\[[^\]]*\]\s*)?)((?:(?:private|protected|noncomputable|public|partial|unsafe)\s+)*)(theorem|lemma|def|abbrev|structure|inductive|class|opaque|instance)\s+([^\s:({\[⦃]+)')

dups=[int(x)-1 for x in sys.argv[2:]]
done=0
for i in dups:
    ind=len(lines[i])-len(lines[i].lstrip())
    st=i; j=i-1
    while j>=0 and lines[j].strip().startswith("@["): st=j; j-=1
    if j>=0 and lines[j].strip().endswith("-/") and not lines[j].strip().startswith("--"):
        k=j
        while k>=0 and not lines[k].strip().startswith("/--"): k-=1
        if k>=0 and j-k<40: st=k
    e=i+1
    while e<len(lines):
        t=lines[e]
        if t.strip()=="":
            f=e
            while f<len(lines) and lines[f].strip()=="": f+=1
            if f>=len(lines): e=f;break
            ti=len(lines[f])-len(lines[f].lstrip())
            if ti<=ind and STARTS.match(lines[f]): e=f;break
            e=f;continue
        ti=len(t)-len(t.lstrip())
        if ti<=ind and STARTS.match(t): break
        e+=1
    for x in range(st,e): lines[x]=""
    done+=1
open(port,"w").write("\n".join(lines))
print("blanked",done,"duplicate declarations")
