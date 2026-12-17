import os,sys,json,hashlib,re,collections,subprocess
sys.path.insert(0,os.path.dirname(__file__))
from leanparse import *
R='/Users/tomblackburn/Developer/rh-lean'; os.chdir(R)
S='/private/tmp/claude-501/s/824713970963/scratchpad/intake/'
I=json.load(open(S+'scr/index.json'))
scratch=[l.strip() for l in open(S+'scratch_all.txt') if l.strip()]
ps=subprocess.run(['git','ls-files','intake/raw/plans_*'],capture_output=True,text=True).stdout.split('\n')
pscr=[p for p in ps if '/scratch' in p and p.endswith('.lean')]
scratch+=pscr
# coverage index
full=collections.defaultdict(set)   # name -> files
short=collections.defaultdict(set)  # last comp -> full names
suf=collections.defaultdict(set)    # last-k suffix (k>=2) -> full names
def strip_v(n): return n[:-9] if n.endswith('_vendored') else n
for p,ds in I['decls'].items():
    for k,n in ds:
        for nn in {n,strip_v(n)}:
            full[nn].add(p)
            c=nn.split('.')
            short[c[-1]].add(nn)
            for k2 in range(2,len(c)):
                suf['.'.join(c[-k2:])].add(nn)
GENERIC=set('key main aux foo bar test step lemma1 lemma2 h h1 h2 this go loop base ind spec def_eq ext eq ne pos nonneg le lt bound helper claim sanity check'.split())
def covered(n):
    n=strip_v(n)
    if n in full: return 'full'
    c=n.split('.')
    for k2 in range(len(c)-1,1,-1):
        if '.'.join(c[-k2:]) in suf: return 'suffix'
    s=c[-1]
    if s in short and s not in GENERIC:
        cands=short[s]
        ns=set(c[:-1])-{'RH','Plans','P2MW','Scan'}
        # unambiguous: one distinct namespace-insensitive target, or a target sharing a namespace component
        if len(cands)<=3: return 'short'
        if any(ns & set(x.split('.')[:-1]) for x in cands): return 'short-ns'
        return None
    return None
# thesis module paths
thesis_suffix=set()
for root,_,fs in os.walk('intake/raw'):
    if not re.search(r'intake/raw/thesis_',root): continue
    for f in fs:
        if f.endswith('.lean'):
            parts=os.path.join(root,f)[:-5].split('/')
            for k in range(2,len(parts)-2): thesis_suffix.add('.'.join(parts[-k:]))
THESIS_ROOTS={'RiemannHypothesis','RHWindow','Framework','RHClose','ClassicalRH'}
rows=[]
for p in scratch:
    txt=open(p,errors='replace').read()
    s=strip_comments(txt)
    ds=decls(txt,s)
    imps=imports(s)
    thm=[n for k,n in ds if k in('theorem','lemma') and n]
    oth=[n for k,n in ds if k not in('theorem','lemma','example') and n]
    nex=sum(1 for k,n in ds if k=='example')
    cov={n:covered(n) for n in thm}
    covo={n:covered(n) for n in oth}
    h=hashlib.sha1(header_norm(txt).encode()).hexdigest()
    ident=[x for x in I['hash'].get(h,[]) ]
    b=body_norm(txt)
    if not ident and len(b)>200: ident=[x+' (same body; namespace/#print/comment lines differ)' for x in I['bhash'].get(hashlib.sha1(b.encode()).hexdigest(),[])]
    # file-namespace rule: namespaces of tree/plans candidates matched by this file's names
    fns=set()
    for n in thm+oth:
        cn=strip_v(n)
        cands=set()
        if cn in full: cands={cn}
        else:
            c=cn.split('.')
            for k2 in range(len(c)-1,1,-1):
                if '.'.join(c[-k2:]) in suf: cands=suf['.'.join(c[-k2:])]; break
            if not cands and len(short.get(c[-1],()))<=3: cands=short.get(c[-1],set())
        for x in cands: fns.add(x.rsplit('.',1)[0] if '.' in x else '')
    for n in list(cov):
        if not cov[n]:
            sn=strip_v(n).split('.')[-1]
            if any((ns+'.'+sn if ns else sn) in full for ns in fns): cov[n]='file-ns'
    for n in list(covo):
        if not covo[n]:
            sn=strip_v(n).split('.')[-1]
            if any((ns+'.'+sn if ns else sn) in full for ns in fns): covo[n]='file-ns'
    # thesis
    why=[]
    if 'work_swing/src/RiemannHypothesis' in p: why.append('thesis source tree')
    for i in imps:
        if i.split('.')[0] in THESIS_ROOTS: why.append('import '+i)
        elif i.count('.')>=1 and i in thesis_suffix: why.append('import(thesis file) '+i)
    for m in re.finditer(r'^\s*(open|namespace)\s+([^\n]*)',s,re.M):
        for tok in m.group(2).split():
            if tok.split('.')[0] in ('RHWindow','RiemannHypothesis') : why.append(m.group(1)+' '+tok)
    flags=[]
    if re.search(r'\bsorry\b',s): flags.append('sorry')
    if 'native_decide' in s or 'decide +native' in s: flags.append('native_decide')
    if re.search(r'\baxiom\b',s): flags.append('axiom-decl')
    if re.search(r'#eval|run_cmd|#exit',s): flags.append('#eval')
    if re.search(r'#print\s+axioms',s): flags.append('#print-axioms')
    if re.search(r'#check|#print|#reduce|#synth',s): flags.append('#check')
    if re.search(r'\bpartial def\b|\bunsafe\b',s): flags.append('partial/unsafe')
    if re.search(r'^\s*open\s+Lean\b',s,re.M) and re.search(r'\bExpr\b|\bEnvironment\b|MetaM|CoreM',s): flags.append('meta')
    unc=[n for n in thm if not cov[n]]
    unco=[n for n in oth if not covo[n]]
    base=os.path.basename(p)
    pathchk = bool(re.search(r'/chk/|/work_scan/fp/|/check/|/probe/',p)) or bool(re.match(r'(chk|aud_|fpscan_|hash_tmpl|tmpl|used_mods\.tmpl|ax_template|AxiomCheck|axioms?\b|Axioms|Ax[A-Z0-9_]?\w*\.lean$|ax\d*\.lean$|probe|names_restore)',base))
    if ident: verdict='covered'; vwhy='identical text: '+ident[0]
    elif thm and not unc: verdict='covered'; vwhy='all theorem names in tree/plans'
    elif not thm and oth and not unco and not pathchk: verdict='covered'; vwhy='no theorems; all defs in tree/plans'
    elif why: verdict='thesis-derived'; vwhy='; '.join(sorted(set(why)))[:200]
    elif pathchk or (not unc and not unco) or ('meta' in flags and not unc):
        verdict='check-file'; vwhy=('path/name' if pathchk else 'no uncovered declarations' if (not unc and not unco) else 'meta tooling')
    else: verdict='UNIQUE'; vwhy=''
    rows.append(dict(thesis='; '.join(sorted(set(why)))[:160],file=p,nthm=len(thm),ncov=len(thm)-len(unc),unc=unc,unco=unco,verdict=verdict,why=vwhy,flags=flags,imports=imps,nex=nex,noth=len(oth)))
json.dump(rows,open(S+'scr/triage.json','w'),indent=0)
c=collections.Counter(r['verdict'] for r in rows); print(len(rows),c)
# coverage-type audit
if __name__=='__main__' and len(sys.argv)>1 and sys.argv[1]=='audit':
    for r in rows:
        if r['verdict']!='covered' or r['why'].startswith('identical'): continue
        txt=open(r['file'],errors='replace').read(); ds=decls(txt)
        thm=[n for k,n in ds if k in('theorem','lemma') and n]
        ct=collections.Counter(covered(n) for n in thm)
        weak=[n for n in thm if covered(n) in ('short','short-ns')]
        if weak: print(r['file'], dict(ct), [(n, sorted(short[n.split('.')[-1]])[:2]) for n in weak[:3]])
