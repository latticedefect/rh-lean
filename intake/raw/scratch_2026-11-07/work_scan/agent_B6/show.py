import sys,re
f=sys.argv[1]; w=int(sys.argv[2]) if len(sys.argv)>2 else 200
for l in open(f).read().split('\n'):
    p=l.split('\t')
    if len(p)<4: continue
    if p[0]!='thm' and len(sys.argv)<=3: continue
    t=re.sub(r'\s+',' ',p[3])
    print(p[1].split('.',3)[-1] if p[1].count('.')>=3 else p[1], '|', t[:w], '' if p[2]=='[]' else p[2])
