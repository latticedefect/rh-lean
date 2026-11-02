import re,sys
f=sys.argv[1]
t=open(f).read().split("\n")
seen={};n=0
for i,l in enumerate(t):
    m=re.search(r'(notation|infix|infixl|infixr|prefix|postfix)\s*\(name\s*:=\s*([^)\s]+)\)',l)
    if m:
        nm=m.group(2)
        if nm in seen:
            t[i]=re.sub(r'\(name\s*:=\s*'+re.escape(nm)+r'\)\s*','',l); n+=1
        else: seen[nm]=i
open(f,"w").write("\n".join(t))
print("stripped names",n)
