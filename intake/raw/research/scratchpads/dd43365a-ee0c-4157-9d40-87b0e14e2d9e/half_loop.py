import re, subprocess, sys, os
SP = sys.argv[1]
CFG = sys.argv[2] if len(sys.argv) > 2 else 'half_patches'
sys.path.insert(0, 'scripts')
import importlib
DIR = importlib.import_module(CFG).DST_PREFIX.rstrip('.').replace('.', '/')
ENV = dict(os.environ, BOUNDARY_CFG=CFG)
ROOT = os.getcwd()
P = f'scripts/{CFG}.py' if len(sys.argv) > 2 else 'scripts/half_patches.py'
def failing(log):
    out = []
    for l in open(log):
        m = re.match(r'error: (\S+\.lean):(\d+):\d+: (.*)', l)
        if not m: continue
        f, n = m.group(1), int(m.group(2))
        lines = open(f).read().split('\n')
        i = n - 1
        while i >= 0 and not re.match(r'(private |protected )?(theorem|lemma|def|noncomputable def|abbrev|instance)\s', lines[i]):
            i -= 1
        toks = lines[i].split()
        name = toks[2] if toks[0] in ('private', 'protected') else toks[1]
        if toks[0] in ('def', 'abbrev', 'instance') or (toks[0] == 'noncomputable'):
            print('NOT A THEOREM', f, name); sys.exit(2)
        out.append((f, name))
    return out
for it in range(30):
    subprocess.run(['python3', 'scripts/gen_half.py', f'{SP}/half_listing.txt'], check=True, capture_output=True, env=ENV)
    mods = sorted(os.path.relpath(os.path.join(d, f))[:-5].replace('/', '.')
                  for d, _, fs in os.walk(DIR) for f in fs if f.endswith('.lean'))
    log = f'{SP}/{CFG}_loop_{it}.txt'
    with open(log, 'w') as fh:
        subprocess.run(['lake', 'build'] + mods, stdout=fh, stderr=subprocess.STDOUT)
    fails = failing(log)
    print(f'round {it}: {len(fails)} failing', fails, flush=True)
    if not fails:
        print('CLEAN'); break
    s = open(P).read()
    add = ''.join(f"    '{name}':\n        'AUTO: fails at this θ ({os.path.relpath(f, DIR)}).',\n"
                  for f, name in dict.fromkeys(fails))
    s = s.replace('SORRY = {\n', 'SORRY = {\n' + add, 1)
    open(P, 'w').write(s)
