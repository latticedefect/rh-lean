"""Run one cached selected-file Lean check; never invoke Lake or rebuild dependencies."""
import argparse, json, os, subprocess, time
from pathlib import Path

here=Path(__file__).resolve().parent
root=here.parents[2]
p=argparse.ArgumentParser();p.add_argument('module');p.add_argument('--memory',type=int,default=4096)
a=p.parse_args()
if a.memory not in (4096,6144):raise SystemExit('This check supports only the bounded 4/6 GiB lane.')
cfg=json.loads((here/'lean_env.json').read_text())
rel=Path(a.module.replace('.','/'))
src=root/rel.with_suffix('.lean')
dst=root/'.lake/build/lib/lean'/rel.with_suffix('.olean');dst.parent.mkdir(parents=True,exist_ok=True)
env=dict(os.environ);env['LEAN_PATH']=os.pathsep.join(cfg['library_paths']);env['LEAN_NUM_THREADS']='2'
cmd=[cfg['lean'],'-j2',f'-M{a.memory}','--root='+str(root),'-o',str(dst),str(src)]
start=time.time()
try:
 r=subprocess.run(cmd,cwd=root,env=env,capture_output=True,text=True,timeout=180)
 code=r.returncode;output=r.stdout+r.stderr
except subprocess.TimeoutExpired as e:
 code=124;output=(e.stdout or b'').decode() if isinstance(e.stdout,bytes) else (e.stdout or '')
 output+='\nSelected-file timeout (180s); process stopped.\n'
receipt=json.dumps({'command':cmd,'returncode':code,
 'elapsed_seconds':time.time()-start,'source':str(src),'memory_mib':a.memory},indent=2)+'\n'
stamp=str(time.time_ns())
for suffix in ['', '.'+stamp]:
 (here/(a.module+suffix+'.log')).write_text(output)
 (here/(a.module+suffix+'.json')).write_text(receipt)
print(output,flush=True);print('exit',code,'elapsed',round(time.time()-start,2),flush=True)
raise SystemExit(code)
