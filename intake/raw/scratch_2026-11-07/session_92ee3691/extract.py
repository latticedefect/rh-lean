import json, re, sys
R = '/Users/tomblackburn/Developer/rh-lean'
d = json.load(open(f'{R}/scripts/pipeline/units/unit46.json'))
src = {}
for m in ['SwitchAlgebra','HyperbolicKappa','OneWindow','RungMagic']:
    t = open(f'{R}/intake/raw/plans_2026-11-07/zq_switch/{m}.lean', encoding='utf-8').read()
    for mm in re.finditer(r'(?m)^theorem\s+(\S+)', t):
        pre = t[:mm.start()]
        end = pre.rfind('-/')
        between = pre[end+2:]
        if end < 0 or between.strip() and not re.fullmatch(r'\s*', between): 
            src[(m, mm.group(1))] = None; continue
        start = pre.rfind('/--', 0, end)
        src[(m, mm.group(1))] = ' '.join(pre[start+3:end].split())
out = {}
for n in d['nodes']:
    m = n['module'].split('.')[-1]; short = n['src'].split('.')[-1]
    out[n['src']] = src.get((m, short), 'ABSENT')
    if not out[n['src']] or out[n['src']]=='ABSENT': print('NO DOC', n['src'], out[n['src']], file=sys.stderr)
json.dump(out, open('srcdocs.json','w'), ensure_ascii=False, indent=0)
print(len(out))
