from pathlib import Path
import argparse, os, re, subprocess, sys

p=argparse.ArgumentParser()
p.add_argument('--cache', required=True)
p.add_argument('--shared-cache', required=True)
p.add_argument('--packages', required=True)
p.add_argument('--lean-home', required=True)
p.add_argument('--plan', action='store_true')
p.add_argument('modules', nargs='+')
a=p.parse_args()
cache=Path(a.cache).resolve()
shared=Path(a.shared_cache).resolve()
pkgs=Path(a.packages).resolve()
lean=Path(a.lean_home).resolve()
sources=[pkgs/'mathlib']+[x for x in pkgs.iterdir() if x.is_dir() and x.name!='mathlib']
cache.mkdir(parents=True,exist_ok=True)

def overlay(s,d):
    if d.is_dir() and not d.is_symlink():
        for child in s.iterdir(): overlay(child,d/child.name)
    elif not d.exists() and not d.is_symlink(): d.symlink_to(s)

overlay(shared,cache)

def writable(parent):
    cur=cache
    for part in parent.relative_to(cache).parts:
        cur=cur/part
        if cur.is_symlink():
            old=cur.resolve()
            children=list(old.iterdir()) if old.is_dir() else []
            cur.unlink();cur.mkdir()
            for child in children:(cur/child.name).symlink_to(child)
        else:cur.mkdir(exist_ok=True)

seen=set();missing=[]
def visit(name):
    if name in seen:return
    seen.add(name)
    rel=Path(*name.split('.'))
    source=next((r/rel.with_suffix('.lean') for r in sources if (r/rel.with_suffix('.lean')).is_file()),None)
    if source:
        for line in re.findall(r'^(?:public )?(?:meta )?import\s+([^\n]+)',source.read_text(),re.M):
            for sub in line.split():
                if sub.startswith(('Mathlib.','Batteries.','Aesop.','Qq.','Plausible.','ImportGraph.','LeanSearchClient.')):visit(sub)
    if not (cache/rel.with_suffix('.olean')).exists():
        if not source:raise RuntimeError(f'Missing source and artifact for {name}')
        missing.append((name,source))

for name in a.modules:visit(name)
print('Missing modules:',len(missing),flush=True)
for name,_ in missing:print(name,flush=True)
if a.plan:sys.exit(0)
env=os.environ.copy();env['LEAN_PATH']=str(cache)+':'+str(lean/'lib/lean')
for name,source in missing:
    rel=Path(*name.split('.')).with_suffix('.olean');out=cache/rel
    writable(out.parent)
    if out.is_symlink():out.unlink()
    root=next(r for r in sources if source.is_relative_to(r))
    print('BUILD',name,flush=True)
    result=subprocess.run([str(lean/'bin/lean'),'-j1','-M4000','-R',str(root),'-o',str(out),str(source)],env=env)
    if result.returncode:sys.exit(result.returncode)
print('READY',cache,flush=True)
