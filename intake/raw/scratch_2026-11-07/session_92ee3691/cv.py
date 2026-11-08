import re,sys
t=open(sys.argv[1]).read()
sl=int(sys.argv[2]) if len(sys.argv)>2 else 200
for blk in re.split(r'\n(?=L\d+ )',t):
    m=re.match(r'L(\d+) \[(\w+)\] (\S+)( SORRY)?(?: \|\| (.*))?',blk)
    if not m: print(blk[:100]);continue
    if m.group(2) not in('theorem','lemma'): print('  def',m.group(3)); continue
    stmt=re.search(r'\n   (.*)',blk).group(1)
    stmt=re.sub(r'^(theorem|lemma) \S+ ','',stmt)[:sl]
    doc=re.search(r'DOC:(.*)',blk).group(1)[:130]
    print('*',m.group(3).split('.')[-1],'['+(m.group(5) or '')[:90]+']','|',stmt,'|',doc)
