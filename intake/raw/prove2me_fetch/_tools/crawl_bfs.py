import importlib.util,sys,time,os
spec=importlib.util.spec_from_file_location("crawl","/private/tmp/claude-501/-Users-tomblackburn-Developer-rh-lean/2508b358-1889-4c9f-96ac-75d5c781ca21/scratchpad/crawl.py")
c=importlib.util.module_from_spec(spec); spec.loader.exec_module(c)
def bfs(seeds,maxd):
    st=c.load(); frontier=[]
    for n in seeds:
        key=c.mod_of_thm(n)[4:]
        if key not in st["thm"]:
            t=c.find_thm_by_name(n)
            if not t: print("MISSING seed",n); continue
            c.process_thm(st,key,t); print("got",n,flush=True)
        v=st["thm"][key]
        frontier.append(("Theorems.Thm_"+key,0))
    seen=set(); q=list(frontier)
    while q:
        m,d=q.pop(0)
        if m in seen: continue
        seen.add(m)
        if m.startswith("Theorems.Thm_"):
            k=m[13:]; v=st["thm"].get(k)
            if v is None:
                t=c.find_thm_by_module(k)
                if not t: print("MISSING",m,flush=True); continue
                c.process_thm(st,k,t); v=st["thm"][k]; print("got thm",t["theorem_name"],d,flush=True)
            srcs=[v.get("solution") or "",v["preamble"]]
        elif m.startswith("Definitions.Def_"):
            k=m[16:]; v=st["def"].get(k)
            if v is None:
                dd=c.find_def_by_module(k)
                if not dd: print("MISSING",m,flush=True); continue
                c.process_def(st,k,dd); v=st["def"][k]; print("got def",k,d,flush=True)
            srcs=[v["code"] or ""]
        else: continue
        if d<maxd:
            for s in srcs:
                for i in c.imports(s): q.append((i,d+1))
        c.save(st); time.sleep(0.1)
    print("DONE",flush=True)
if __name__=="__main__":
    bfs([l.strip() for l in open(sys.argv[1]) if l.strip()],int(sys.argv[2]))
