import re,sys
P='/Users/tomblackburn/Developer/rh-lean/intake/raw/plans_2026-11-02/sphere_packing_mathinc/port/'
def fix(m):
    log=open(f'/Users/tomblackburn/Developer/rh-lean/work_spl_mi/log/{m}.txt').read()
    errs=re.findall(r'port/(SpherePacking/\S+?\.lean):(\d+):(\d+): error: Type mismatch: After simplification',log)
    byfile={}
    for f,l,c in errs: byfile.setdefault(f,[]).append((int(l),int(c)))
    n=0
    for f,pos in byfile.items():
        lines=open(P+f).read().split('\n')
        offs=[0]
        for ln in lines: offs.append(offs[-1]+len(ln)+1)
        s='\n'.join(lines)
        for l,c in sorted(pos,reverse=True):
            o=offs[l-1]+c   # chars: column counts codepoints, python str too
            mm=re.compile(r'\busing\b').search(s,o)
            if mm and s[mm.end():mm.end()+1]=='!': continue
            if not mm: print('no using',f,l,c); continue
            s=s[:mm.end()]+'!'+s[mm.end():]; n+=1
        open(P+f,'w').write(s)
    return n
if __name__=='__main__':
  for m in sys.argv[1:]:
    if not m.startswith('SpherePacking'): m='SpherePacking.'+m
    print(m,fix(m))
