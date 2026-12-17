import re, os, sys, json
KW=r'(?:theorem|lemma|def|abbrev|structure|inductive|class|instance|opaque|axiom)'
decl_re=re.compile(r'^\s*(?:@\[[^\]]*\]\s*)*((?:private|protected|noncomputable|partial|unsafe|nonrec|scoped|local)\s+)*(?:@\[[^\]]*\]\s*)*'+r'(theorem|lemma|def|abbrev|structure|inductive|class(?:\s+inductive)?|instance|opaque|axiom)\s+([^\s:({\[⦃]+)')
def strip_comments(txt):
    # remove block comments (nested-aware) and line comments
    out=[];i=0;n=len(txt);depth=0
    while i<n:
        if txt.startswith('/-',i): depth+=1; i+=2; continue
        if depth and txt.startswith('-/',i): depth-=1; i+=2; continue
        if depth:
            if txt[i]=='\n': out.append('\n')
            i+=1; continue
        if txt.startswith('--',i):
            j=txt.find('\n',i); i=n if j<0 else j; continue
        out.append(txt[i]); i+=1
    return ''.join(out)
def decls(path):
    txt=strip_comments(open(path,errors='replace').read())
    ns=[]; out=[]
    for line in txt.split('\n'):
        s=line.strip()
        m=re.match(r'^namespace\s+(\S+)',s)
        if m: ns.append(m.group(1)); continue
        m=re.match(r'^section\b\s*(\S*)',s)
        if m: ns.append('§'+m.group(1)); continue
        m=re.match(r'^end\b\s*(\S*)',s)
        if m and ns:
            ns.pop(); continue
        m=decl_re.match(line)
        if m and not line.startswith(' ') and not line.startswith('\t') or (m and line.lstrip()==line):
            mods=m.group(1) or ''
            if 'private' in (m.group(0)): continue
            kind=m.group(2); name=m.group(3)
            if kind=='instance' and (name.startswith(':') or name in ('(priority','where')): continue
            pre=[x for x in ns if not x.startswith('§')]
            if name.startswith('_root_.'): full=name[7:]
            else: full='.'.join(pre+[name])
            out.append((full,kind))
    return out
if __name__=='__main__':
    roots=sys.argv[1:]
    idx={}
    for r in roots:
        for root,_,fs in os.walk(r):
            for f in fs:
                if f.endswith('.lean'):
                    p=os.path.join(root,f)
                    for full,k in decls(p): idx.setdefault(full,[]).append(p)
    json.dump(idx,open('/private/tmp/claude-501/s/824713970963/scratchpad/intake/work/treedecls.json','w'))
    print(len(idx))
