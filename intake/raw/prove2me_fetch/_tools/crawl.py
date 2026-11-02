import json, os, re, sys, time, urllib.request, urllib.parse
BASE="https://prove2.me/api/v1"
CRED="/Users/tomblackburn/Developer/rh-lean/credentials.json"
S="/private/tmp/claude-501/-Users-tomblackburn-Developer-rh-lean/2508b358-1889-4c9f-96ac-75d5c781ca21/scratchpad"
STATE=os.environ.get("P2M_STATE",S+"/crawl/state.json")
_tok={"t":None,"at":0}
def token():
    if _tok["t"] and time.time()-_tok["at"]<3000: return _tok["t"]
    key=json.load(open(CRED))["api_key"]
    req=urllib.request.Request(BASE+"/agent/refresh",data=json.dumps({"api_key":key}).encode(),headers={"Content-Type":"application/json"},method="POST")
    r=json.load(urllib.request.urlopen(req,timeout=120))
    _tok["t"]=r["access_token"]; _tok["at"]=time.time(); return _tok["t"]
def get(path,params=None,retries=4):
    url=BASE+"/"+path
    if params: url+="?"+urllib.parse.urlencode(params,doseq=True)
    for i in range(retries):
        try:
            req=urllib.request.Request(url,headers={"Authorization":"Bearer "+token()})
            return json.load(urllib.request.urlopen(req,timeout=300))
        except urllib.error.HTTPError as e:
            if e.code==401: _tok["t"]=None
            if e.code==404: return None
            time.sleep(2+i*3)
        except Exception as e:
            time.sleep(2+i*3)
    return None
def load():
    return json.load(open(STATE)) if os.path.exists(STATE) else {"thm":{},"def":{},"miss":[]}
def save(st): json.dump(st,open(STATE,"w"),indent=1)
def imports(src):
    return re.findall(r'^import\s+(\S+)',src,re.M)
def mod_of_thm(name): return "Thm_"+name.replace(".","_")
def find_thm_by_name(name):
    r=get("theorems",{"theorem_name":name,"view":"full"})
    if r and r.get("theorems"): return r["theorems"][0]
def find_thm_by_module(suffix):
    segs=suffix.split("_")
    for d in range(1,min(len(segs),9)):
        name=".".join(segs[:d])+("." if d>0 else "")+"_".join(segs[d:]) if False else ".".join(segs[:d])+"."+"_".join(segs[d:])
        r=get("theorems",{"theorem_name":name,"view":"full"})
        if r and r.get("theorems"):
            t=r["theorems"][0]
            if t["theorem_name"].replace(".","_")==suffix: return t
    return find_thm_by_module_slow(suffix)
def find_thm_by_module_slow(suffix):
    words=re.findall(r'[A-Za-z0-9]+',suffix.replace("_"," "))[:8]
    for q in [" ".join(words)]:
        for off in (0,50):
            r=get("theorems",{"q":q,"view":"full","limit":50,"offset":off})
            if not r: break
            for t in r.get("theorems",[]):
                if t["theorem_name"].replace(".","_")==suffix and t["mathlib_rev"].startswith("0df444a"): return t
            if len(r.get("theorems",[]))<50: break
    return None
def find_def_by_module(suffix):
    r=get("definitions",{"definition_name":suffix})
    if r and r.get("definitions"):
        return get("definitions/"+r["definitions"][0]["definition_id"])
    return find_def_by_module_slow(suffix)
def find_def_by_module_slow(suffix):
    words=re.findall(r'[A-Za-z0-9]+',suffix.replace("_"," "))[:8]
    r=get("definitions",{"q":" ".join(words),"limit":50,"view":"compact"})
    if r:
        for d in r.get("definitions",[]):
            if d["definition_name"]==suffix:
                return get("definitions/"+d["definition_id"])
    r=get("definitions",{"definition_name":suffix})
    if r and r.get("definitions"): return get("definitions/"+r["definitions"][0]["definition_id"])
def process_thm(st,key,t):
    # key: module suffix after Thm_
    rec={"theorem_id":t["theorem_id"],"theorem_name":t["theorem_name"],"status":t["status"],"mathlib_rev":t["mathlib_rev"],
         "preamble":t.get("preamble",""),"formal_statement":t.get("formal_statement",""),"created_by":t.get("created_by_username"),
         "nl":t.get("natural_language_statement","")}
    sub=None
    if t["status"]=="Proved":
        r=get("theorems/%s/submissions"%t["theorem_id"],{"status":"ACCEPTED,SKETCH_ACCEPTED"})
        subs=(r or {}).get("submissions",[])
        subs=sorted(subs,key=lambda s:s.get("accepted_at") or "")
        if subs:
            sub=subs[0]
            rec["submission"]={k:sub.get(k) for k in ("id","username","status","created_at","accepted_at","explanation","vote_count")}
            rec["n_accepted"]=len(subs)
            sol=get("submissions/%s/solution"%sub["id"])
            rec["solution"]=sol["content"] if sol else None
    st["thm"][key]=rec
    srcs=[rec["preamble"]]
    if rec.get("solution"): srcs.append(rec["solution"])
    return srcs
def process_def(st,key,d):
    st["def"][key]={"definition_id":d["definition_id"],"definition_name":d["definition_name"],"definition_title":d.get("definition_title"),"code":d.get("definition")}
    return [d.get("definition") or ""]
def crawl(seeds_by_name):
    st=load(); queue=[]; seen=set(); cnt=0
    def srcs_of(kind,k):
        if kind=="t":
            v=st["thm"][k]; return [v["preamble"],v.get("solution") or ""]
        return [st["def"][k]["code"] or ""]
    for n in seeds_by_name:
        key=mod_of_thm(n)[4:]
        if key not in st["thm"]:
            t=find_thm_by_name(n)
            if not t: st["miss"].append("seed:"+n); print("MISSING seed",n,flush=True); continue
            process_thm(st,key,t); print("got",n,st["thm"][key]["status"],flush=True)
        queue.append("Theorems.Thm_"+key)
    save(st)
    while queue:
        m=queue.pop()
        if m in seen: continue
        seen.add(m)
        if m.startswith("Theorems.Thm_"):
            k=m[len("Theorems.Thm_"):]
            if k not in st["thm"]:
                t=find_thm_by_module(k)
                if not t:
                    if m not in st["miss"]: st["miss"].append(m); print("MISSING",m,flush=True)
                    continue
                process_thm(st,k,t); cnt+=1
                print("got thm",t["theorem_name"],t["status"],len(st["thm"]),flush=True)
            for s_ in srcs_of("t",k): queue+=imports(s_)
        elif m.startswith("Definitions.Def_"):
            k=m[len("Definitions.Def_"):]
            if k not in st["def"]:
                d=find_def_by_module(k)
                if not d:
                    if m not in st["miss"]: st["miss"].append(m); print("MISSING",m,flush=True)
                    continue
                process_def(st,k,d); cnt+=1
                print("got def",k,len(st["def"]),flush=True)
            for s_ in srcs_of("d",k): queue+=imports(s_)
        elif not (m.startswith("Mathlib") or m.startswith("Lean") or m.startswith("Std") or m.startswith("Batteries") or m.startswith("Aesop") or m.startswith("Qq") or m.startswith("Plausible")):
            if "other:"+m not in st["miss"]: st["miss"].append("other:"+m); print("OTHER import",m,flush=True)
        if cnt and cnt%15==0: save(st)
    save(st)
if __name__=="__main__":
    crawl([l.strip() for l in open(sys.argv[1]) if l.strip() and not l.startswith("#")])
    print("DONE",flush=True)
