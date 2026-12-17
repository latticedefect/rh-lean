import sys
lit=open('/Users/tomblackburn/Developer/rh-lean/compute/receipts/2026-12-14_leech_lattice/lean_literals.txt').read()
def block(name, key):
    i = lit.index(key)
    j = lit.index('!![', i); k = lit.index(']', j)
    b = lit[j:k+1]
    return b.replace(';\n     ', ';\n    ')
keys={'GOLAYLEECH':'golayLeech (ZMod 2):','LEECHN':'leechN :','CERTA':'certA (13x24):','CERTK':'certK (24x24):',
      'CERTB':'certB (24x13):','CERTK2':'certK2 (24x13):','GRAM':'\nleechGram:','GRAMINV':'leechGramInv:','GRAMU':'leechGramU:'}
sig = eval(lit.split('sigma := ')[1].split('\n')[0]); sinv = eval(lit.split('sigmaInv := ')[1].split('\n')[0])
src=open(sys.argv[1]).read()
for k,v in keys.items():
    src=src.replace('{{'+k+'}}', block(k, v))
src=src.replace('{{SIGMA}}', '![' + ', '.join(map(str,sig)) + ']').replace('{{SIGMAINV}}', '![' + ', '.join(map(str,sinv)) + ']')
open(sys.argv[2],'w').write(src)
