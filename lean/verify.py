"""Run from this directory. Use the cached toolchain and pinned Mathlib only.
Default: rebuild all declarations in a single fresh Lean process, then check
the separate modules via the umbrella import. --rebuild also recreates each
individual .olean first. All paths and build outputs are package-local."""
from pathlib import Path
import hashlib, sys, subprocess, os, re
from concurrent.futures import ThreadPoolExecutor

ROOT = Path(__file__).resolve().parent
os.chdir(ROOT)
LOG = ROOT/'logs'
LOG.mkdir(exist_ok=True)
tmp = Path('.check')
(tmp/'BeyondFit').mkdir(parents=True, exist_ok=True)
lean_paths = os.environ.get('LEAN_PATH','').split(os.pathsep)
if not lean_paths or str(tmp.resolve()) != lean_paths[0]:
    sys.exit('Use bash verify.sh')
md = next(Path(p).parents[3] for p in lean_paths if p.endswith('/mathlib/.lake/build/lib/lean'))
def out(*args):
    return subprocess.check_output(args,text=True).strip()
def digest(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()

modules = {}
names = {}
for file in sorted(Path('BeyondFit').glob('*.lean')):
    name = file.stem
    text = file.read_text()
    if re.search(r'\b(sorry|admit|axiom|unsafe|native_decide|opaque|implemented_by|partial|extern)\b', text):
        sys.exit(f'Unexpected declaration or proof escape in {file}')
    modules[name] = text
    names[name] = re.findall(r'^theorem\s+(\S+)',text,re.M)

remaining = set(modules)
order = []
layers = []
while remaining:
    ready = sorted(n for n in remaining if not (remaining &
        set(re.findall(r'^import BeyondFit\.(\w+)',modules[n],re.M))))
    if not ready:
        sys.exit('Cyclic dependency')
    layers.append(ready)
    order.extend(ready)
    remaining.difference_update(ready)

version = out('lean','--version')
pin = out('git','-C',str(md),'rev-parse','HEAD')
if pin not in Path('lakefile.toml').read_text() or '4.33.0' not in version:
    sys.exit('Wrong Lean version or Mathlib revision')
print(version, '\nMathlib',pin,flush=True)
files = [Path('BeyondFit')/(n+'.lean') for n in order]
expected = ''.join(f'import BeyondFit.{n}\n' for n in order)
if '--entry' in sys.argv:
    Path('BeyondFit.lean').write_text(expected)
    sys.exit(0)
if Path('BeyondFit.lean').read_text() != expected:
    sys.exit('Unexpected imports. Run bash verify.sh --entry after adding modules.')
files += [Path('BeyondFit.lean'),Path('lakefile.toml'),Path('lean-toolchain'),
          Path('verify.py'),Path('verify.sh'),Path('env.sh'),Path('prepare_mathlib.py'),Path('gaussian_bounds.py')]
hashes = {p:digest(p) for p in files}
def run(cmd,log):
    with log.open('w') as fd:
        rc = subprocess.run(cmd,stdout=fd,stderr=subprocess.STDOUT).returncode
    if rc:
        print(log.read_text()[:2500],flush=True)
        sys.exit(f'Failed {cmd} exit={rc}')
    print('PASS',' '.join(cmd),flush=True)
def build(n):
    run(['lean','-DwarningAsError=true','-o',f'.check/BeyondFit/{n}.olean',f'BeyondFit/{n}.lean'],tmp/(n+'.log'))

imports = sorted(set(x for n in order for x in modules[n].splitlines() if x.startswith('import Mathlib.')))
declarations = [(n,t) for n in order for t in names[n]]
audit = ''.join(f'#print axioms BeyondFit.{t}\n' for n,t in declarations)
fresh = tmp/'Fresh.lean'
fresh.write_text('\n'.join(imports)+'\n'+'\n'.join(
    re.sub(r'^import .*$', '', modules[n], flags=re.M) for n in order)+'\n'+audit)
run(['lean','-DwarningAsError=true',str(fresh)],LOG/'axioms.log')
report = (LOG/'axioms.log').read_text()
allowed = {'propext','Classical.choice','Quot.sound'}
seen = set()
for n,t in declarations:
    match = re.search(r"'BeyondFit\."+re.escape(t)+r"' (?:depends on axioms: *\[([^\]]*)\]|does not depend on any axioms)",report)
    if not match:
        sys.exit('Missing dependency report for '+t)
    deps = {v.strip() for v in (match.group(1) or '').split(',') if v.strip()}
    if not deps.issubset(allowed):
        sys.exit(f'Unexpected axioms {deps} in {t}')
    seen |= deps
if len(declarations) != len(set(t for n,t in declarations)):
    sys.exit('Duplicate name')
print('Theorems',len(declarations),'axioms',sorted(seen),flush=True)
def needs_compile(n):
    of = tmp/'BeyondFit'/(n+'.olean')
    if not of.exists() or '--rebuild' in sys.argv:
        return True
    deps = re.findall(r'^import BeyondFit\.(\w+)',modules[n],re.M)
    inputs = [Path('BeyondFit')/(n+'.lean')] + [tmp/'BeyondFit'/(d+'.olean') for d in deps]
    return any(x.stat().st_mtime_ns > of.stat().st_mtime_ns for x in inputs)
for layer in layers:
    with ThreadPoolExecutor(max_workers=2) as pool:
        list(pool.map(build,[n for n in layer if needs_compile(n)]))
run(['lean','-DwarningAsError=true','-o','.check/BeyondFit.olean','BeyondFit.lean'],LOG/'imports.log')
run([sys.executable,'-I','-B','gaussian_bounds.py'],LOG/'gaussian.log')
assert hashes == {p:digest(p) for p in files}
(LOG/'code.sha256').write_text(''.join(f'{h}  {p}\n' for p,h in hashes.items()))
(LOG/'index.tsv').write_text('module\ttheorem\tline\n'+''.join(
    f'BeyondFit/{n}.lean\tBeyondFit.{t}\t{modules[n][:modules[n].index("theorem "+t+" ")].count(chr(10))+1}\n'
    for n,t in declarations))
(LOG/'modules.tsv').write_text('module\tdeclarations\tstatus\n'+''.join(
    f'{n}\t{len(names[n])}\t'+('compiled' if not needs_compile(n) or '--rebuild' in sys.argv else 'stale')+'\n'
    for n in order))
assert all((tmp/'BeyondFit'/(n+'.olean')).is_file() for n in order)
if '--rebuild' not in sys.argv:
    assert not any(needs_compile(n) for n in order)
print(f'PASS {len(modules)} source modules, {len(declarations)} theorem declarations, fresh elaboration and imports.')
