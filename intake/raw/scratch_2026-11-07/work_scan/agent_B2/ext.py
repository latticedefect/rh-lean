import re,sys,json
def decls(path):
    src=open(path).read().split('\n')
    out=[];ns=[];i=0
    pat=re.compile(r'^\s*(?:@\[[^\]]*\]\s*)*(?:private\s+|protected\s+|noncomputable\s+)*(theorem|lemma|def|abbrev|structure|class|instance|axiom|opaque|inductive)\s+([^\s({:\[]*)')
    n=len(src)
    while i<n:
        l=src[i]
        m=re.match(r'^\s*namespace\s+(\S+)',l)
        if m: ns.append(m.group(1))
        m=re.match(r'^\s*end\s+(\S+)',l)
        if m and ns and ns[-1]==m.group(1): ns.pop()
        m=pat.match(l)
        if m:
            kind,name=m.groups()
            j=i;buf=[]
            while j<n:
                buf.append(src[j])
                if ':=' in src[j] or re.search(r'\bwhere\s*$',src[j]): break
                if j>i and re.match(r'^\S',src[j]) and not src[j].startswith(' '): break
                j+=1
            stmt=' '.join(x.strip() for x in buf)
            stmt=stmt.split(':=')[0]
            # proof body
            k=j+1
            while k<n and (src[k].startswith(' ') or src[k]==''): k+=1
            body='\n'.join(src[j:k])
            out.append(dict(line=i+1,kind=kind,name='.'.join(ns+[name]) if name else '',short=name,stmt=stmt,body=body))
            i=j
        i+=1
    return out
if __name__=='__main__':
    for d in decls(sys.argv[1]): print(d['line'],d['kind'],d['name'],'::',d['stmt'][:int(sys.argv[2]) if len(sys.argv)>2 else 300])
