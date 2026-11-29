from pathlib import Path
import sys
out,*names=sys.argv[1:]
imports=[]
bodies=[]
for name in names:
 lines=[]
 for l in Path(name).read_text().splitlines():
  if l.startswith('import '):
   if l not in imports:imports.append(l)
  elif not l.startswith('#'):lines.append(l)
 bodies.append('\n'.join(lines))
Path(out).write_text('\n'.join(imports)+'\n\n'+'\n\n'.join(bodies)+'\n')
