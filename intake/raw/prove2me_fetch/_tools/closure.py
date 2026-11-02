import json,re,sys
def load(files):
    thm={};dfn={}
    for f in files:
        st=json.load(open(f))
        for k,v in st["thm"].items():
            if k not in thm or (v.get("solution") and not thm[k].get("solution")): thm[k]=v
        dfn.update(st["def"])
    return thm,dfn
def imps(text): return re.findall(r'^import\s+(\S+)',text or "",re.M)
def closure(thm,dfn,root):
    seen=set();order=[]
    def visit(m):
        if m in seen: return
        seen.add(m)
        if m.startswith("Theorems.Thm_"):
            v=thm.get(m[13:]); 
            if not v: return
            for i in imps(v.get("solution"))+imps(v["preamble"]): visit(i)
            order.append(m)
        elif m.startswith("Definitions.Def_"):
            v=dfn.get(m[16:])
            if not v: return
            for i in imps(v["code"]): visit(i)
            order.append(m)
    visit(root); return order
if __name__=="__main__":
    thm,dfn=load([sys.argv[1]])
    o=closure(thm,dfn,sys.argv[2])
    print(len(o),"modules; thm",sum(1 for m in o if m.startswith("Theorems")),"def",sum(1 for m in o if m.startswith("Def")))
    sel=[m for m in o if any(s in m for s in sys.argv[3:])]
    for m in sel: print(m)
