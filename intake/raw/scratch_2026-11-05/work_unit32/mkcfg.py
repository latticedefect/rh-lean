# unit 32: the config (one module, Hardy.lean whole); nodes = every theorem/lemma of the file; bundle filled after Stage 1
import json,re,sys
REPO='/Users/tomblackburn/Developer/rh-lean'
SR='intake/raw/plans_2026-11-05'
src=open(REPO+'/'+SR+'/hardy/Hardy.lean',encoding='utf-8').read()
names=re.findall(r'^(?:theorem|lemma) (\S+)',src,re.M)
mod={'module':'Plans.Nov05.Hardy','file':'hardy/Hardy.lean','plan':SR+'/hardy/Hardy.lean','plan_commit':'49c7f89e',
 'section':"(whole file; commit 49c7f89e, Hardy's theorem: infinitely many zeros of zeta on the critical line)",'preamble':''}
bundle=json.load(open(REPO+'/work_unit32/bundle.json')) if len(sys.argv)>1 else []
cfg={'unit':'unit32','source_kind':'plan','source_root':SR,
'why':"Tom 2026-11-05 (\"Yes, set it up\", \"Merged, run unit 31\", \"Stack on intake/hardy\"): unit 32 (numbered 32: unit 31 is the Prove2me vendoring, Vendor/P2M) seals Hardy's theorem (zeta(1/2 + it) = 0 for t beyond every bound) by the vendored path of units 18-30 (no blind read-back): one whole intake file, hardy/Hardy.lean @49c7f89e, sorry-free, all declarations pure trio; the node branch is stacked on intake/hardy (Tom: \"Stack on intake/hardy\"). It reuses the frozen Phi, H, xiLine, xi (Definitions), the vendored polya_even_vendored and H_zero_vendored (Vendor.Nov01.Polya), xi_zero_iff (sealed statement) and the platform-verified vertical_line_shift (Vendor.P2M.Sol.S_Zeta23_WeilEF_vertical_line_shift), never redefined; the namespace RH.Plans.Hardy becomes RH.Hardy (namespace_renames); the definitions the node statements need (theta4, edgePt, PhiC, PhiStrip, PhiHat, Bx) go into the new bundle Def_RH_Hardy.",
'source_env':"Lean v4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474 (the pin) with rh-lean's built modules (Definitions, Theorems, Vendor) on the path; the laid-out module compiles as it is",
'scoped_context':True,'modules':[mod],'namespace_renames':{'RH.Plans.Hardy':'RH.Hardy'},
'external_bundles':({'Def_RH_Hardy':{'decls':[['Plans.Nov05.Hardy',n] for n in bundle],'why':"Hardy's objects: the alternating theta series theta4, the edge point edgePt, Polya's kernel continued off the real line PhiC (through theta-derivatives), its strip PhiStrip, its Fourier transform PhiHat and the real cosine transform Bx = 1/2 Xi(2 pi xi) (the source file hardy/Hardy.lean); main freezes no such object to reuse; frozen with this unit"}} if bundle else {}),
'open_statements':{},'extra_imports':{},'mathlib_renames':{},'proof_patches':{},
'nodes':[{'module':'Plans.Nov05.Hardy','src':'RH.Plans.Hardy.'+n,'rh':'RH.Hardy.'+n} for n in names]}
json.dump(cfg,open(REPO+'/scripts/pipeline/units/unit32.json','w'),indent=1,ensure_ascii=False)
print(len(cfg['nodes']),len(bundle))
