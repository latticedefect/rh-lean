import os, re, json, sys
R='/Users/tomblackburn/Developer/rh-lean'
os.chdir(R)
src2mod={}
for d in ['Vendor','Definitions','Theorems','Solutions','Certificates','ForMathlib','P2M','Refutations']:
    for root,_,fs in os.walk(d):
        for f in fs:
            if not f.endswith('.lean'): continue
            p=os.path.join(root,f)
            mod=p[:-5].replace('/','.')
            with open(p,errors='replace') as fh:
                head=''.join([next(fh,'') for _ in range(6)])
            for m in re.findall(r'(?:intake/raw/)?(plans_[0-9-]+/[^\s@`\'",;:)]+?\.lean)',head):
                src2mod.setdefault('intake/raw/'+m,[]).append(mod)
# intake_modules.tsv
bare={}
for line in open('scripts/intake_modules.tsv'):
    if line.startswith('#') or line.startswith('module\t'): continue
    c=line.rstrip('\n').split('\t')
    if len(c)<2: continue
    bare[c[0]]=c[1]
    if len(c)>4 and c[4]:
        for a in c[4].split(','):
            bare['Plans.'+a if not a.startswith('Plans.') else a]=c[1]
json.dump({'src2mod':src2mod,'bare':bare},open('/private/tmp/claude-501/s/824713970963/scratchpad/intake/work/mapping.json','w'),indent=0)
print(len(src2mod),len(bare))
