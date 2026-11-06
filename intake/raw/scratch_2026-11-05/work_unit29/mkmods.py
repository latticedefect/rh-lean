# modules part of the unit-29 config: lay-out of each intake file (spans omit the pasted duplicate chunks; one patch opens the owner namespaces)
import json,subprocess
P=json.load(open('/private/tmp/claude-501/-Users-tomblackburn-Developer-rh-lean/2508b358-1889-4c9f-96ac-75d5c781ca21/scratchpad/cfgparts.json'))
REPO='/Users/tomblackburn/Developer/rh-lean'
SR='intake/raw/plans_2026-11-02'
M=[ # key, module, file, top namespace, owners (imports), what
('CS','CastelnuovoSeveri','weil_cs/CastelnuovoSeveri.lean','RH.Plans.WeilCS','Castelnuovo-Severi and the Weil bound from the Hodge hypothesis alone; the one owner of HodgeHyp'),
('E8H','E8Hodge','e8_hodge/E8Hodge.lean','RH.Plans.E8Hodge','the rank-10 lattice U + E8(-1): Hodge index, Shioda, the 240 roots'),
('HR','HodgeRealisation','e8_hodge/HodgeRealisation.lean','RH.Plans.HodgeRealisation','the Hodge realisation, its rank obstruction and converse'),
('NH','NaturalHodge','e8_hodge/NaturalHodge.lean','RH.Plans.NaturalHodge','the natural Hodge realisation and the level-167 finite model'),
('E8A','E8Absorption','e8_hodge/E8Absorption.lean','RH.Plans.E8Absorption','the E8 absorption spectrum; the one owner of the weight-generic theta/Mellin machinery'),
('DL','DLadder','e8_hodge/DLadder.lean','RH.Plans.DLadder','Theta_E8 = E4, Z_E8 = 240 2^-s zeta(s) zeta(s-3) and the E8 lines'),
('DLL','DLadderLow','e8_hodge/DLadderLow.lean','RH.Plans.DLadder.Low','the D = 2 rung'),
('DL4','DLadderFour','e8_hodge/DLadderFour.lean','RH.Plans.DLadder.Four','Jacobi four squares and the D = 4 rung'),
('CB','CascadeBridge','e8_hodge/CascadeBridge.lean','RH.Plans.CascadeBridge','the cascade bridge and the D = 16 rung'),
('H167','Hum167','hum167/Hum167.lean','RH.Plans.Hum167','167 is where the cubic and sextic structure cancels'),
]
def commit(f): return subprocess.check_output(['git','log','--format=%h','-1','--','SR/'.replace('SR',SR)+f],cwd=REPO,text=True).strip()
mods=[]
for k,name,f,ns,why in M:
    p=P[k]; c={'module':'Plans.Nov02.'+name,'file':f,'plan':SR+'/'+f,'plan_commit':commit(f),'section':'(whole file'+('' if not p.get('omit') else ' except the chunks of the pasted duplicates (config spans)')+'; commit '+commit(f)+', '+why+')','preamble':''}
    if p.get('omit'):
        c['preamble']=''.join('import Plans.Nov02.'+MODN+'\n' for MODN in [dict((a,b) for a,_,b,_,_ in [(x[0],0,x[1],0,0) for x in M])[o] for o in dict.fromkeys(o for _,_,_,o in p['omit'])])
        c['spans']=p['spans']
        ol=' '.join(dict.fromkeys(b for _,b in p['owners']))
        c['source_patches']=[{'name':'open_owners','old':'namespace '+ns+'\n','new':'namespace '+ns+'\nopen '+ol+'\n'}]
    mods.append(c)
json.dump(mods,open('modules.json','w'),indent=1,ensure_ascii=False)
for c in mods: print(c['module'],c['plan_commit'],c['preamble'].strip().replace('\n',' | '),len(c.get('spans',[])))
