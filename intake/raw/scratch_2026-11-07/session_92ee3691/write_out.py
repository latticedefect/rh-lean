import json,collections,re
SP='/private/tmp/claude-501/-Users-tomblackburn-Developer-rh-lean/92ee3691-58ad-45c5-9490-ae5d6d746b0b/scratchpad/'
rows=json.load(open(SP+'rows.json'))
idx=collections.defaultdict(list)
for l in open('/Users/tomblackburn/Developer/rh-lean/work_scan/sealed.tsv'):
    p=l.rstrip('\n').split('\t')
    if len(p)>=4: idx[p[2].split('.')[-1]].append(p[2])
EXTRA={'eisenstein_L':'lean_leansearch "LSeries of sigma = zeta(s) zeta(s-k)": no Mathlib statement (only LSeries_convolution / LSeries_zeta_mul_Lseries_moebius)','quad_nonneg_of_cs':'lean_run_code exact? fails; lean_local_search discrim_le_zero is the converse direction'}
for r in rows:
    if r['verdict']=='NEW' and 'dupscan NEW' in r['evidence']:
        last=r['theorem'].split('.')[-1]
        h=[x for x in idx.get(last,[]) if len(last)>5]
        r['evidence']=r['evidence'].replace('dupscan NEW (no statement-identical sealed/Mathlib/intake theorem)','searches: dupscan fingerprint vs DAG+Mathlib+all intake = NEW; last-component name search in sealed.tsv = '+(str(len(h))+' hit(s) (e.g. '+h[0]+'), not statement-equal' if h else '0 hits'))
        if last in EXTRA: r['evidence']+='; '+EXTRA[last]
def clean(s): return s.replace('\t',' ').replace('\n',' ')
with open('/Users/tomblackburn/Developer/rh-lean/dag/triage/B8_doors_misc.tsv','w') as f:
    f.write('file\ttheorem\tverdict\tmatch\troute\trole\tevidence\n')
    for r in rows:
        f.write('\t'.join(clean(r[k]) for k in ['file','theorem','verdict','match','route','role','evidence'])+'\n')
json.dump(rows,open(SP+'rows2.json','w'))
print(collections.Counter(r['verdict'] for r in rows), len(rows))
