import sys, json
d=json.load(open(sys.argv[1])); G=d["G"]; size=d["size"]
def clo(m):
    seen=set(); st=[m]
    while st:
        x=st.pop()
        if x in seen or x not in G: continue
        seen.add(x); st.extend(G[x])
    return seen
for m in sys.argv[2:]:
    c=clo(m)
    print(m, "files:",len(c),"lines:",sum(size[x] for x in c))
