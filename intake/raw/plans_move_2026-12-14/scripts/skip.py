import sys, os, csv
W='/private/tmp/claude-501/s/824713970963/scratchpad/intake/work/'
# usage: skip.py folderkey reason file1 file2 ... (files are path suffixes inside the folder, or ALL:<filter>)
key=sys.argv[1]; reason=sys.argv[2]; files=sys.argv[3:]
cands=[l.strip() for l in open('/private/tmp/claude-501/s/824713970963/scratchpad/intake/cand.txt') if '/'+key+'/' in l]
rows=[]
for c in cands:
    rel=c.split('/'+key+'/')[1]
    if any(f=='*' or rel==f or rel==f+'.lean' or (f.endswith('/') and rel.startswith(f)) or (f.startswith('~') and f[1:] in rel) for f in files):
        rows.append((c.split('/')[2]+'/'+key, rel, reason))
with open(W+'skipped.tsv','a') as fh:
    for r in rows: fh.write('\t'.join(r)+'\n')
print(len(rows))
