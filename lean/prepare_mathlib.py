"""Compile missing pinned dependency targets in a local overlay. Never write to the cache."""
import sys, subprocess
from pathlib import Path
root=Path(sys.argv[1]).resolve()
out=Path('.check').resolve()
cache=root/'.lake/build/lib/lean'
modules=['Mathlib.Topology.Order.LeftRightLim','Mathlib.MeasureTheory.Measure.Stieltjes',
         'Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex',
         'Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan']
needs=[Path(m.replace('.','/')) for m in modules if not (cache/(m.replace('.','/')+'.olean')).exists()]
pin = subprocess.check_output(['git','-C',str(root),'rev-parse','HEAD'],text=True).strip()
if pin not in Path('lakefile.toml').read_text():
    sys.exit('Mathlib revision differs from the package pin')
for mod in needs:
    src = mod.with_suffix('.lean')
    if (root/src).read_bytes() != subprocess.check_output(['git','-C',str(root),'show',f'{pin}:{src}']):
        sys.exit(f'Dependency source differs from pinned revision: {src}')
def linkdir(p):
    (out/p).mkdir(parents=True,exist_ok=True)
    for node in (cache/p).iterdir():
        target=out/p/node.name
        if node.is_dir() and any((p/node.name) in item.parents for item in needs):
            linkdir(p/node.name)
        elif not target.exists():
            target.symlink_to(node)
if needs:
    linkdir(Path('Mathlib'))
for mod in needs:
    dest=(out/mod).with_suffix('.olean')
    if not dest.exists() or (root/mod.with_suffix('.lean')).stat().st_mtime_ns > dest.stat().st_mtime_ns:
        print('building dependency',mod,flush=True)
        subprocess.run(['lean','-o',str(dest),str(mod.with_suffix('.lean'))],cwd=root,check=True)
