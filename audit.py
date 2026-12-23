"""Optional fresh, direct build. Run via lake env python audit.py --jobs 4.
The dependencies of Mathlib 4.19.0 must already be in LEAN_PATH.
No solver, proof generator, or prebuilt project modules are used.
"""
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor,wait,FIRST_COMPLETED
from tempfile import TemporaryDirectory
import argparse,sys,os,time,subprocess,hashlib,re
base=Path(__file__).resolve().parent

def manifest():
    lines=(base/'SHA256SUMS').read_text(encoding='utf8').splitlines()
    for s in lines:
        digest,name=s.split('  ',1)
        p=base/name
        if not p.resolve().is_relative_to(base) or hashlib.sha256(p.read_bytes()).hexdigest()!=digest:
            raise ValueError('digest mismatch: '+name)
    print('File hashes verified:',len(lines),flush=True)
def audit(n):
    version=subprocess.check_output(['lean','--version'],cwd=base,encoding='utf8').strip()
    print(version,flush=True)
    if 'version 4.19.0,' not in version:raise RuntimeError('Please use Lean 4.19.0.')
    begin=time.monotonic()
    modules={}
    def visit(name):
        if name in modules:return
        path=Path(*name.split('.')).with_suffix('.lean')
        deps=set(re.findall(r'^import (EFX4[.\w]*)$',(base/path).read_text(encoding='utf8'),re.M))
        modules[name]=path,deps
        for d in sorted(deps):visit(d)
    visit('EFX4')
    with TemporaryDirectory(prefix='verified_',dir=base) as wd:
        build=Path(wd)
        (build/'EFX4').mkdir()
        env=os.environ.copy()
        env['LEAN_PATH']=os.pathsep.join([str(build),env.get('LEAN_PATH','')])
        env['LEAN_NUM_THREADS']='2'
        def compile_one(name):
            path=modules[name][0]
            args=['lean','-s','65536','-o',str(build/path.with_suffix('.olean')),str(Path('.')/path)]
            r=subprocess.run(args,cwd=base,env=env,encoding='utf8',errors='replace',
                             stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
            if r.returncode!=0 or 'declaration uses ' in r.stdout:
                raise RuntimeError(name+'\n'+r.stdout[:8000])
            return r.stdout
        done=set()
        remaining=set(modules)
        pending={}
        with ThreadPoolExecutor(max_workers=n) as pool:
            while remaining or pending:
                ready=sorted(x for x in remaining if modules[x][1]<=done)
                for name in ready[:max(0,n-len(pending))]:
                    pending[pool.submit(compile_one,name)]=name
                    remaining.remove(name)
                if not pending:raise RuntimeError('Circular imports')
                for future in wait(pending,return_when=FIRST_COMPLETED)[0]:
                    name=pending.pop(future)
                    result=future.result()
                    done.add(name)
                    print('[%d/%d] %s'%(len(done),len(modules),name),flush=True)
                    if result:print(result.rstrip(),flush=True)
        print('Fresh compilation succeeded, %d modules.'%len(done),flush=True)
        print('Elapsed %.2f seconds.'%(time.monotonic()-begin))
def provision(directory):
    root=Path(directory).resolve()
    lean=root/'lean-4.19.0-windows'/'bin'
    lib=root/'mathlib4-4.19.0'
    paths=[p/'.lake'/'build'/'lib'/'lean' for p in [lib,*sorted((lib/'.lake'/'packages').iterdir())]]
    if not (lean/'lean.exe').is_file() or not (paths[0]/'Mathlib'/'Data'/'Real'/'Cardinality.olean').is_file():
        raise RuntimeError('Expected the local Windows Lean 4.19.0 and Mathlib cache used in this review.')
    os.environ['PATH']=str(lean)+os.pathsep+os.environ['PATH']
    os.environ['LEAN_PATH']=os.pathsep.join(str(p) for p in paths if p.is_dir())
if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--jobs',type=int,default=3)
    p.add_argument('--dependencies',help='Optional path to the local review toolchain on Windows.')
    p.add_argument('--hash-only',action='store_true')
    args=p.parse_args()
    if args.jobs<1:raise ValueError('jobs must be positive')
    if hasattr(sys.stdout,'reconfigure'):sys.stdout.reconfigure(encoding='utf8')
    manifest()
    if not args.hash_only:
        if args.dependencies:provision(args.dependencies)
        audit(args.jobs)
