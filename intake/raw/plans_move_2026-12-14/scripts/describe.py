import os, re, json, sys
R='/Users/tomblackburn/Developer/rh-lean'; os.chdir(R)
def clean(s):
    s=re.sub(r'\s+',' ',s).strip().strip('|').strip()
    s=s.replace('\t',' ')
    s=re.sub(r'\*\*','',s)
    return s[:240]+('…' if len(s)>240 else '')
def notes_for(src):
    d=os.path.dirname(src); out=[]
    while d.count('/')>=3:
        p=os.path.join(d,'NOTES.md')
        if os.path.exists(p): out.append(p)
        if d.count('/')==3: break
        d=os.path.dirname(d)
    return out
def from_notes(src):
    stem=os.path.basename(src)[:-5]
    for p in notes_for(src):
        lines=open(p,errors='replace').read().split('\n')
        pats=[f'`{stem}.lean`', f'`{stem}`', f'{stem}.lean']
        for pat in pats:
            for l in lines:
                if pat in l and l.strip().startswith('|'):
                    cells=[c.strip() for c in l.strip().strip('|').split('|')]
                    # choose the cell after the one with the name, longest
                    idx=[i for i,c in enumerate(cells) if pat in c]
                    rest=[c for j,c in enumerate(cells) if j not in idx and c not in ('','new','—')]
                    if rest:
                        return clean(max(rest,key=len))
    return None
def from_notes_prose(src):
    stem=os.path.basename(src)[:-5]
    for p in notes_for(src):
        lines=open(p,errors='replace').read().split('\n')
        for pat in [f'`{stem}.lean`', f'`{stem}`', f'{stem}.lean']:
            for l in lines:
                if pat in l and not l.startswith('|'):
                    if re.search(r'build|compiled|\.out\b|scratch|lake ', l): continue
                    t=l.strip().lstrip('-*# ').strip()
                    if len(t)>20: return clean(t)
    return None
def from_file(src):
    txt=open(src,errors='replace').read()
    m=re.search(r'/-[!-]\s*(.*?)-/',txt,re.S)
    if m:
        body=m.group(1).strip().split('\n\n')[0]
        body=re.sub(r'^#+\s*','',body)
        if len(body)>10: return clean(body)
    for l in txt.split('\n')[:15]:
        if l.startswith('--') and len(l)>15 and 'MOVED' not in l: return clean(l.lstrip('- '))
    return ''
def describe(src):
    return from_notes(src) or from_file(src) or from_notes_prose(src) or ''
if __name__=='__main__':
    for s in sys.argv[1:]: print(s.split('/')[-1], '::', describe(s))
