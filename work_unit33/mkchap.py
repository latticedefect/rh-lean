import json,re,sys,os
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from stmts import S,K
REPO='/Users/tomblackburn/Developer/rh-lean'
C=json.load(open(REPO+'/scripts/pipeline/units/unit33.json'))
lab={n['rh']:re.search(r'@\[blueprint "([^"]+)"',open(REPO+'/Theorems/Thm_'+n['rh'].replace('.','_')+'.lean',encoding='utf-8').read()).group(1) for n in C['nodes']}
SEC=[("FLT's Hecke incidence under the forgetful map","For orders $\\Lambda'\\le R$ with $NR\\subseteq\\Lambda'$ and $\\ell\\nmid N$, FLT's $T_\\ell$ incidence counts at level $R$ are fibre sums of those at level $\\Lambda'$ (\\texttt{CosetConditions.lean}).",'Plans.Nov06.CosetConditions'),
     ("Fibre masses","The level-$U'$ classes over a level-$U$ class and the reciprocal stabiliser sizes over them (\\texttt{FibreMass.lean}).",'Plans.Nov06.FibreMass'),
     ("FLT's class weight","\\texttt{classWeight} is half the number of units of the conjugate order (\\texttt{ClassWeight.lean}).",'Plans.Nov06.ClassWeight'),
     ("Maximality of $\\Lambda_1(m)$","The sealed order $\\Lambda_1(m)$ is maximal in $\\mathbb H[\\mathbb Q,-1,-p]$ for every prime $p=4m+3$ (\\texttt{MaximalLam1.lean}).",'Plans.Nov06.MaximalLam1')]
out=[r"\chapter{Unit 33: the FLT laws of the tower (2026-11-06)}",
r"From intake/raw/plans\_2026-11-06/flt\_laws (Tom: ``Yes, file it'', ``file everything please''). 55 proved nodes on Anthropic FLT's vendored objects and the sealed CM orders, standard axioms only. They are inputs to the tower half of the cascade door (\texttt{dag/plans/2026-11-06\_tower\_route.md}); they do not close the root.",""]
for t,i,m in SEC:
    out+=[r"\section*{"+t+"}",i,""]
    for n in [x['rh'] for x in C['nodes'] if x['module']==m]:
        out+=[r"\inputleannode{"+lab[n]+"}",r"\begin{quote}",r"\textbf{In words.} "+S[n],r"\par \textbf{Sketch.} "+K[n],r"\end{quote}",""]
open(REPO+'/blueprint/src/chapters/c36_unit33_flt_laws.tex','w').write('\n'.join(out))
print('chapter',len(lab))
