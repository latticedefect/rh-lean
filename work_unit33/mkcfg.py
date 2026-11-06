# unit 33: the config (four whole files of flt_laws/); nodes = every theorem/lemma of each file; bundle filled after Stage 1
import json,os,re,sys
REPO='/Users/tomblackburn/Developer/rh-lean'
SR='intake/raw/plans_2026-11-06'
FILES=[('CosetConditions','8d421c36',"FLT's Hecke incidence under the forgetful map ClassSet U' -> ClassSet U at l not dividing the level: the coset conditions hsub, hsep, hsurj and heckeIncidence_forget_eichler"),
       ('FibreMass','8d421c36',"fibre masses: the sum over a fibre of 1/|Gamma cap U'^g| is [U:U']/|Gamma cap U^x|"),
       ('ClassWeight','8d421c36',"FLT's classWeight is |Gamma cap xUx^-1|/2 (classWeight_eq)"),
       ('MaximalLam1','12f6c46d',"the sealed CM order Lam1 m is maximal in H[Q,-1,-(4m+3)] for every prime p = 4m+3 (isMaximalOrder_Lam1)")]
bundle=json.load(open(REPO+'/work_unit33/bundle.json')) if len(sys.argv)>1 else []
ABS={n for _,n in bundle}   # theorems a bundled definition uses go into the bundle with it, not into the nodes
mods=[]; nodes=[]
for f,c,why in FILES:
    src=open(f'{REPO}/{SR}/flt_laws/{f}.lean',encoding='utf-8').read()
    ns=re.search(r'^namespace (\S+)',src,re.M).group(1)
    m=f'Plans.Nov06.{f}'
    mods.append({'module':m,'file':f'flt_laws/{f}.lean','plan':f'{SR}/flt_laws/{f}.lean','plan_commit':c,
                 'section':f'(whole file; commit {c}, {why})','preamble':''})
    nodes+=[{'module':m,'src':ns+'.'+n,'rh':ns+'.'+n} for n in re.findall(r'^(?:theorem|lemma) (\S+)',src,re.M) if ns+'.'+n not in ABS]
cfg={'unit':'unit33','source_kind':'plan','source_root':SR,
'why':"Tom 2026-11-06 (\"Yes, file it\", \"file everything please\"): unit 33 seals the FLT laws proved on 2026-11-06 by the vendored path of unit 32 (no blind read-back): four whole intake files of flt_laws/, sorry-free, pure trio. Left out as duplicates: flt_laws/HeckeForget.lean (its one theorem heckeIncidence_forget is carried verbatim by CosetConditions.lean) and flt_laws/Order167.lean (the p = 167 case of MaximalLam1.lean; its isOrder_O duplicates the sealed isOrder_Lam1). Namespaces RH.FLTLaws and RH.MaximalLam1 kept as they are.",
'source_env':"Lean v4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474 (the pin) with rh-lean's built modules (Definitions, Theorems, Vendor) on the path; each laid-out module compiles as it is",
'scoped_context':True,'modules':mods,'namespace_renames':{},
'external_bundles':{'Def_RH_'+m.split('.')[-1]:{'decls':[x for x in bundle if x[0]==m],'why':f"the definitions (and the lemmas their values use) that the unit-33 node statements of {m.split('.')[-1]}.lean need; one bundle per source module, since vendor.py cuts a bundle from the one module its header names; frozen with this unit"} for m in dict.fromkeys(x[0] for x in bundle)},
'open_statements':{},'extra_imports':{},'mathlib_renames':{},'proof_patches':{},
'nodes':nodes}
json.dump(cfg,open(REPO+'/scripts/pipeline/units/unit33.json','w'),indent=1,ensure_ascii=False)
print(len(cfg['nodes']),len(bundle))
