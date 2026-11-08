import json,csv,re,sys
root='/Users/tomblackburn/Developer/rh-lean/'
st=json.load(open(root+'work_scan/status.json'))
b=json.load(open(root+'dag/triage/batches.json'))['B8_doors_misc']
rows={}
for r in csv.reader(open(root+'dag/dupscan.tsv'),delimiter='\t'):
    rows.setdefault(r[0],[]).append(r)
for f in b:
    if st[f][1]!='ok': continue
    mods=[st[f][0]]; pairs=[]
    for r in rows.get(f,[]):
        if r[2]=='NEW' or len(r)<4: continue
        for mt in r[3].split('; '):
            m=re.match(r'(\S+) \[(.*)\]$',mt.strip())
            if not m: continue
            nm,path=m.groups()
            if path.startswith('intake/'):
                if path==f: continue
                s=st.get(path)
                if not s or s[1]!='ok': continue
                mod=s[0]
            else: mod=path
            if mod not in mods: mods.append(mod)
            pairs.append((r[1],nm))
    if not pairs: continue
    base=st[f][0]
    out=['import '+m for m in mods]+['open Lean Meta','set_option maxHeartbeats 400000','',
    'def chk (a b : Name) : MetaM Unit := do',
    '  let env ← getEnv',
    '  match env.find? a, env.find? b with',
    '  | some ca, some cb =>',
    '    try',
    '      let ta ← instantiateTypeLevelParams ca.toConstantVal (← mkFreshLevelMVars ca.levelParams.length)',
    '      let tb ← instantiateTypeLevelParams cb.toConstantVal (← mkFreshLevelMVars cb.levelParams.length)',
    '      let r ← withDefault (isDefEq ta tb)',
    '      IO.println s!"CHK\\t{a}\\t{b}\\t{if r then "DEFEQ" else "NO"}"',
    '    catch e => IO.println s!"CHK\\t{a}\\t{b}\\tERR {(← e.toMessageData.toString).take 80}"',
    '  | none, _ => IO.println s!"CHK\\t{a}\\t{b}\\tNOA"',
    '  | _, none => IO.println s!"CHK\\t{a}\\t{b}\\tNOB"','','run_meta do']
    for a,bn in pairs:
        out.append(f'  chk `{a} `{bn}')
    open(root+'work_scan/agent_B8/chk_'+base+'.lean','w').write('\n'.join(out)+'\n')
    print(base,len(pairs),len(mods))
