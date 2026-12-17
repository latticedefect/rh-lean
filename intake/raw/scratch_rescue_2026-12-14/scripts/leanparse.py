import re
def strip_comments(txt):
    """Remove Lean comments (nested block, line) and string contents; keep newlines."""
    out=[];i=0;n=len(txt);depth=0
    while i<n:
        c=txt[i]
        if depth>0:
            if txt.startswith('/-',i): depth+=1; i+=2; continue
            if txt.startswith('-/',i): depth-=1; i+=2; continue
            if c=='\n': out.append('\n')
            i+=1; continue
        if txt.startswith('/-',i): depth=1; i+=2; continue
        if txt.startswith('--',i):
            j=txt.find('\n',i)
            if j<0: break
            i=j; continue
        if c=='"':
            out.append('"'); i+=1
            while i<n and txt[i]!='"':
                if txt[i]=='\\': i+=2; continue
                if txt[i]=='\n': out.append('\n')
                i+=1
            out.append('"'); i+=1; continue
        out.append(c); i+=1
    return ''.join(out)

MODS=r'(?:(?:private|protected|noncomputable|partial|unsafe|nonrec|scoped|local)\s+)*'
ATTR=r'(?:@\[[^\]]*\]\s*)*'
DECL_RE=re.compile(r'^\s*(?:open\s+[^\n]*?\s+in\s+)?'+ATTR+MODS+r'(theorem|lemma|def|abbrev|structure|class|inductive|instance|opaque|axiom|example)\b(.*)$')
NAME_RE=re.compile(r'^\s*((?:«[^»]*»|[^\s(:{\[⦃⦃])+)')
NS_RE=re.compile(r'^\s*namespace\s+(\S+)')
SEC_RE=re.compile(r'^\s*(?:noncomputable\s+)?section\b\s*(\S*)')
END_RE=re.compile(r'^\s*end\b\s*(\S*)\s*$')
MUT_RE=re.compile(r'^\s*mutual\b')
def decls(txt, stripped=None):
    """Return list of (kind, fullname) and set of namespaces used."""
    s=stripped if stripped is not None else strip_comments(txt)
    stack=[]  # (kind, name-components)
    res=[]
    for line in s.split('\n'):
        m=NS_RE.match(line)
        if m:
            stack.append(('ns',m.group(1).split('.'))); continue
        m=SEC_RE.match(line)
        if m and not line.strip().startswith('section_'):
            stack.append(('sec',m.group(1))); continue
        if MUT_RE.match(line): stack.append(('mut',None)); continue
        m=END_RE.match(line)
        if m:
            nm=m.group(1)
            if stack:
                # pop matching
                if nm:
                    comps=nm.split('.')
                    # namespace end may close multiple components: end A.B closes namespace A.B
                    if stack[-1][0]=='ns' and stack[-1][1]==comps: stack.pop()
                    elif stack[-1][0]=='sec' and stack[-1][1]==nm: stack.pop()
                    else:
                        # try to find
                        for k in range(len(stack)-1,-1,-1):
                            if (stack[k][0]=='ns' and stack[k][1]==comps) or (stack[k][0]=='sec' and stack[k][1]==nm):
                                del stack[k:]; break
                else:
                    stack.pop()
            continue
        m=DECL_RE.match(line)
        if m:
            kind=m.group(1); rest=m.group(2)
            if kind=='example': res.append((kind,None)); continue
            if kind=='instance':
                r=rest.strip()
                r=re.sub(r'^\(priority\s*:=\s*[^)]*\)\s*','',r)
                nm_m=NAME_RE.match(r)
                if not nm_m or r.startswith(':') or r[:1] in '[{(⦃': res.append((kind,None)); continue
                name=nm_m.group(1)
            else:
                nm_m=NAME_RE.match(rest)
                if not nm_m: continue
                name=nm_m.group(1)
            if name.startswith('_root_.'):
                full=name[len('_root_.'):]
            else:
                ns=[c for k,v in stack if k=='ns' for c in v]
                full='.'.join(ns+[name]) if ns else name
            res.append((kind,full))
    return res

IMP_RE=re.compile(r'^\s*(?:public\s+)?(?:meta\s+)?import\s+(.+)$')
def imports(stripped):
    out=[]
    for line in stripped.split('\n'):
        m=IMP_RE.match(line)
        if m: out+=m.group(1).split()
        elif line.strip() and not line.strip().startswith('prelude') and not line.strip().startswith('module'):
            break
    return out

def normtext(txt):
    """Strip leading comments, import lines; collapse whitespace."""
    s=strip_comments(txt)  # note: strips all comments; we use a header-only variant too
    return s
def header_norm(txt):
    # remove leading comments & blank lines & imports; then collapse whitespace (comments inside body kept)
    i=0;n=len(txt)
    while True:
        while i<n and txt[i].isspace(): i+=1
        if txt.startswith('/-',i):
            depth=1;i+=2
            while i<n and depth:
                if txt.startswith('/-',i): depth+=1;i+=2
                elif txt.startswith('-/',i): depth-=1;i+=2
                else: i+=1
            continue
        if txt.startswith('--',i):
            j=txt.find('\n',i); i=n if j<0 else j; continue
        if re.match(r'(public\s+)?import\s',txt[i:i+20]):
            j=txt.find('\n',i); i=n if j<0 else j; continue
        break
    body=txt[i:]
    return re.sub(r'\s+','',body)

def body_norm(txt):
    """All comments, imports, #-commands, namespace/end/section/open lines removed; whitespace removed."""
    st=strip_comments(txt)
    keep=[]
    for line in st.split('\n'):
        t=line.strip()
        if re.match(r'(public\s+)?import\s',t) or t.startswith('#') or re.match(r'(namespace|end|section|noncomputable section|open|set_option)\b',t):
            continue
        keep.append(t)
    return re.sub(r'\s+','',''.join(keep))
