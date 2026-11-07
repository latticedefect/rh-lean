import json,sys,re
d=json.load(open('data.json'))
f=sys.argv[1]; w=int(sys.argv[2]) if len(sys.argv)>2 else 150
rows=[x for x in d if x['file'].endswith(f)]
rows.sort(key=lambda x:(x['line'] or 0))
for x in rows:
    t=re.sub(r'RH\.(Plans|Paths)\.[A-Za-z]+\.','',x['type'] or '')
    t=t.replace('RH.Thesis.','T.')
    print(x['line'],x['name'].split('.')[-1] if x['name'].count('.')<4 else x['name'].split('.',3)[-1],x['verdict'][:3],x['ext'],'|',t[:w],'' if x['ax']=='[]' else x['ax'])
