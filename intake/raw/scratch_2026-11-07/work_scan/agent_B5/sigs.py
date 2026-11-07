import re,sys
def sigs(path, maxlen=420):
    t=open(path).read()
    lines=t.split('\n')
    out=[]; i=0; ns=[]
    n=len(lines)
    kw=re.compile(r'^\s*(?:@\[[^\]]*\]\s*)*(?:private |protected |noncomputable |nonrec )*(theorem|lemma|def|abbrev|structure|class|instance|axiom|inductive|opaque)\s+(\S+)')
    while i<n:
        l=lines[i]
        m=kw.match(l)
        if m:
            j=i; buf=[]
            while j<n:
                buf.append(lines[j].strip())
                s=' '.join(buf)
                if re.search(r':=|\bwhere\b|^\s*\|',s) or (j>i and lines[j].strip()=='' ) : break
                j+=1
                if j-i>25: break
            s=' '.join(buf)
            s=re.split(r':=\s*(?:by\b|\n|$)?',s)[0] if ':=' in s else s
            out.append((i+1,m.group(1),m.group(2),re.sub(r'\s+',' ',s)[:maxlen]))
            i=j+1
        else: i+=1
    return out
if __name__=='__main__':
    for ln,k,nm,s in sigs(sys.argv[1], int(sys.argv[2]) if len(sys.argv)>2 else 420):
        print(f'{ln}: {s}')
