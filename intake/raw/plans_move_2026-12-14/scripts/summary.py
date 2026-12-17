import json,collections,os,sys
os.chdir('/Users/tomblackburn/Developer/rh-lean')
r=json.load(open('/private/tmp/claude-501/s/824713970963/scratchpad/intake/work/imports.json'))
def built(m): return os.path.exists('.lake/build/lib/lean/'+m.replace('.','/')+'.olean')
folders=collections.defaultdict(list)
for c in r: folders['/'.join(c.split('/')[2:4])].append(c)
sel=sys.argv[1:]
for f,cs in sorted(folders.items(), key=lambda x:-len(x[1])):
    if sel and f not in sel: continue
    ext=collections.Counter()
    for c in cs:
        for i,k,x in r[c]:
            if k in ('std','cand-same'): continue
            if k=='tree': ext[(i, 'tree', 'B' if x else 'UNBUILT')]+=1
            elif k=='vendored': ext[(i,'vendored->'+x,'B' if built(x) else 'UNBUILT')]+=1
            else: ext[(i,k,str(x))]+=1
    print(f'== {f} ({len(cs)} files)')
    for k,v in sorted(ext.items()): print('   ',v,*k)
