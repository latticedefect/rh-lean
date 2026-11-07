import json,collections,re
rows=json.load(open('rows1.json'))
def clean(s): return re.sub(r'[\t\n\r]+',' ',str(s)).strip()
with open('/Users/tomblackburn/Developer/rh-lean/dag/triage/B6_triangle_horn.tsv','w') as f:
    f.write('file\ttheorem\tverdict\tmatch\troute\trole\tevidence\n')
    for r in sorted(rows,key=lambda r:(r['file'],r['line'] or 0)):
        f.write('\t'.join(clean(r[k]) for k in ('file','theorem','verdict','match','route','role','evidence'))+'\n')
by=collections.defaultdict(list)
for r in rows: by[r['file']].append(r)
tot=collections.Counter(r['verdict'] for r in rows)
print(len(rows),tot)
for fk,rs in sorted(by.items()):
    c=collections.Counter(r['verdict'] for r in rs)
    print(fk.split('/',1)[1],len(rs),dict(c))
json.dump({k:dict(collections.Counter(r['verdict'] for r in v)) for k,v in by.items()},open('percount.json','w'))
