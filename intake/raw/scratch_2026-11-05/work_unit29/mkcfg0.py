import json,sys
sys.path.insert(0,'.')
from nodelist import NODES
mods=json.load(open('modules.json'))
cfg={'unit':'unit29','source_kind':'plan','source_root':'intake/raw/plans_2026-11-02','why':'tmp','source_env':'tmp','scoped_context':True,'modules':mods,'namespace_renames':{},'external_bundles':{},'open_statements':{},'extra_imports':{},'mathlib_renames':{},'proof_patches':{},'nodes':[]}
for m,ns,names in NODES:
    for x in names.split(): cfg['nodes'].append({'module':'Plans.Nov02.'+m,'src':ns+x,'rh':ns+x})
json.dump(cfg,open('/Users/tomblackburn/Developer/rh-lean/scripts/pipeline/units/unit29.json','w'),indent=1,ensure_ascii=False)
