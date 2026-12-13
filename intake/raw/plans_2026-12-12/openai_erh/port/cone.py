import os, re, sys, collections
root = sys.argv[1]  # .../math/lean
imp_re = re.compile(r'^\s*(?:public\s+|private\s+)?(?:meta\s+)?import\s+(?:all\s+)?([A-Za-z0-9_.]+)')
cache = {}
def imports(mod):
    if mod in cache: return cache[mod]
    p = os.path.join(root, *mod.split('.')) + '.lean'
    if not os.path.exists(p):
        cache[mod] = None; return None
    out = []
    with open(p, encoding='utf-8') as f:
        for line in f:
            m = imp_re.match(line)
            if m: out.append(m.group(1))
            elif line.strip().startswith(('namespace', 'theorem', 'def ', 'noncomputable', 'section', '/-!')): break
    cache[mod] = out; return out
def cone(start):
    seen, missing, ext = set(), set(), set()
    st = [start]
    while st:
        m = st.pop()
        if m in seen: continue
        if not m.startswith('OAI.'):
            ext.add(m.split('.')[0]); continue
        im = imports(m)
        if im is None: missing.add(m); continue
        seen.add(m); st.extend(im)
    return seen, missing, ext
def lines(mods):
    return sum(sum(1 for _ in open(os.path.join(root, *m.split('.')) + '.lean', encoding='utf-8')) for m in mods)
P = 'OAI.NumberTheory.ExtendedRiemannHypothesis.'
nodes = {'primeTarget': P+'Primes.Theorem', 'hasDigitPrimes': P+'Primes.Digit.Exists',
         'arithmeticBound': P+'Activation.Theorem', 'gainLowerBound': P+'Comparison.UnboundedGain',
         'heckeCriticalStrip (GRH door)': P+'LFunction.CriticalStrip', 'Main (all)': P+'Main'}
cones = {}
for n, m in nodes.items():
    s, miss, ext = cone(m); cones[n] = s
    erh = sum(1 for x in s if x.startswith(P)); tr = sum(1 for x in s if x.startswith('OAI.NumberTheory.Transcendence.'))
    other = len(s) - erh - tr
    print(f"{n:32s} files {len(s):5d} (ERH {erh}, Transcendence {tr}, other OAI {other})  lines {lines(s):7d}  missing {len(miss)}  external {sorted(ext)}")
    if miss: print("   missing:", sorted(miss)[:8])
# smallest-first order and overlaps
four = ['primeTarget', 'hasDigitPrimes', 'arithmeticBound', 'gainLowerBound']
u = set().union(*(cones[n] for n in four))
print("union of the four:", len(u), "files,", lines(u), "lines")
print("already ported statement layer overlap: see port_layer")

# scan
import re as _re
pats = {'sorry': r'\bsorry\b', 'axiom': r'^\s*(private\s+|protected\s+)?axiom\b', 'native_decide': r'native_decide|decide\s*\+native',
        'implemented_by': r'implemented_by', 'extern': r'@\[extern', 'unsafe': r'\bunsafe\b', 'opaque': r'^\s*(private\s+)?opaque\b',
        '#eval': r'#eval', 'run_cmd': r'run_cmd', 'initialize': r'^\s*initialize\b', 'elab': r'^\s*(syntax|elab|elab_rules)\b',
        'macro': r'^\s*(macro|macro_rules)\b', 'maxHeartbeats': r'maxHeartbeats', 'module header': r'^module\s*$',
        'decide +kernel': r'decide\s*\+kernel', 'backward option': r'set_option\s+backward'}
allc = cones['Main (all)']
hits = {k: [] for k in pats}
for m in allc:
    p = os.path.join(root, *m.split('.')) + '.lean'
    txt = open(p, encoding='utf-8').read()
    # strip comments roughly for sorry/axiom
    nocom = _re.sub(r'/-.*?-/', '', txt, flags=_re.S)
    nocom = _re.sub(r'--[^\n]*', '', nocom)
    for k, pat in pats.items():
        n = len(_re.findall(pat, nocom, flags=_re.M))
        if n: hits[k].append((m, n))
for k, v in hits.items():
    print(f"{k:16s} files {len(v):4d}  occurrences {sum(n for _, n in v):5d}  e.g. {[x[0].split('.')[-2]+'.'+x[0].split('.')[-1] for x in v[:3]]}")

print("--- code-running files in the Main cone, and which node cones contain them")
code = [m for k in ('elab', 'macro', 'opaque') for (m, n) in hits[k]]
for m in sorted(set(code)):
    p = os.path.join(root, *m.split('.')) + '.lean'
    inn = [n for n in ('hasDigitPrimes', 'primeTarget', 'heckeCriticalStrip (GRH door)', 'arithmeticBound', 'gainLowerBound') if m in cones[n]]
    print(m, sum(1 for _ in open(p, encoding='utf-8')), "lines; in:", inn)

# copy the Main cone unchanged
if len(sys.argv) > 2:
    import shutil, hashlib
    dst = sys.argv[2]
    man = []
    for m in sorted(cones['Main (all)']):
        rel = os.path.join(*m.split('.')) + '.lean'
        q = os.path.join(dst, 'src', rel)
        os.makedirs(os.path.dirname(q), exist_ok=True)
        shutil.copyfile(os.path.join(root, rel), q)
        man.append(f"{hashlib.sha256(open(q, 'rb').read()).hexdigest()}  src/{rel}")
    open(os.path.join(dst, 'MANIFEST.sha256'), 'w').write('\n'.join(man) + '\n')
    for n in ('primeTarget', 'hasDigitPrimes', 'arithmeticBound', 'gainLowerBound', 'heckeCriticalStrip (GRH door)', 'Main (all)'):
        open(os.path.join(dst, 'cone_' + n.split()[0] + '.txt'), 'w').write('\n'.join(sorted(cones[n])) + '\n')
    print("copied", len(man))
