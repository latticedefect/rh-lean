import csv,json,re,sys
sys.path.insert(0,'/Users/tomblackburn/Developer/rh-lean/work_scan/agent_B2')
from ext import decls
R='/Users/tomblackburn/Developer/rh-lean/'
B=json.load(open(R+'dag/triage/batches.json'))['B2_jensen_debruijn']
ds={}
for f in B:
    ds[f]=decls(R+f)
rows={}
for r in list(csv.reader(open(R+'dag/dupscan.tsv'),delimiter='\t'))[1:]:
    if r[0] in B: rows[(r[0],r[1])]=r
def parse(m):
    out=[]
    for x in m.split('; '):
        mm=re.match(r'(.*) \[(.*)\]$',x)
        if mm: out.append((mm.group(2),mm.group(1)))
    return out
