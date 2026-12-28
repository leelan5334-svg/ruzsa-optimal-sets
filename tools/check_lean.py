"""Rebuild this repository's selected theorems and check their proof-term export.

Python 3.11+, pinned Lean and Mathlib. No downloads. Run from any directory.
See VERIFY.md for scope. The exports live only inside .build.
"""
from pathlib import Path
from collections import Counter
from hashlib import sha256, file_digest
import argparse, json, os, shutil, subprocess, sys, time
BASE=Path(__file__).resolve().parents[1]
PROJECT=(BASE/'review/project.txt').read_text(encoding='utf8').strip()
P=BASE/'problems'/PROJECT
META=json.loads((BASE/'review/plan.json').read_text(encoding='utf8'))
TEMP=BASE/'.build'/'replay'
TEMP.mkdir(exist_ok=True,parents=True)
LEGAL={'propext','Quot.sound','Classical.choice'}
SUFFIX='.exe' if os.name=='nt' else ''
def require(value,condition):
    if not value:raise ValueError(condition)
def digest(path):
    with open(path,'rb') as f:return file_digest(f,'sha256').hexdigest()

def inspect(export, roots):
    # Streaming parser. Store names and declaration headers only, not proof expressions.
    names = {0:""}
    axioms, present = set(),set()
    kinds = Counter()
    target = set(roots)
    rows = 0
    h = sha256()
    with export.open("rb") as f:
        for raw in f:
            h.update(raw)
            rows += 1
            if rows==1:
                meta = json.loads(raw)["meta"]
                require(meta["format"]["version"]=="3.1.0" and meta["lean"]["version"].startswith("4.36.0"),meta)
                continue
            if b'"in":' in raw:
                row = json.loads(raw)
                if "in" in row:
                    idx = row["in"]
                    node = row.get("str") or row["num"]
                    p = names[node["pre"]]
                    leaf = str(node["str"] if "str" in node else node["i"])
                    names[idx] = p+"."+leaf if p else leaf
                    continue
            if raw.startswith((b'{"thm":',b'{"axiom":',b'{"inductive":',b'{"opaque":',b'{"quot":',b'{"def":')):
                item = json.loads(raw)
                kind,obj = next(iter(item.items()))
                if kind=="inductive":
                    for group in ("types","ctors","recs"):
                        kinds[group] += len(obj[group])
                    continue
                kinds[kind] += 1
                full = names[obj["name"]]
                if kind=="axiom":
                    axioms.add(full)
                if full in target:
                    require(kind=="thm" and "value" in obj, "Audit target has no proof: "+full)
                    require(full not in present,"Duplicate declaration: "+full)
                    present.add(full)
    require(axioms==LEGAL, ("Incorrect axiom set",axioms))
    require(present==target, ("Missing targets",sorted(target-present)[:10]))
    return [f"Exported roots {len(present)}. Every root is a theorem with a proof.",
            f"Export format {meta['format']['version']}. Lean {meta['lean']['githash']}.",
            f"Export {h.hexdigest()} (SHA-256), {export.stat().st_size} bytes, {rows} records.",
            f"Counts including dependencies {dict(sorted(kinds.items()))}.",
            "Axioms in export: "+", ".join(sorted(axioms))+"."], h.hexdigest()


def run(name, bindir, env, export):
    binary = bindir/(name+SUFFIX)
    require(binary.is_file(), "Cannot find "+str(binary))
    if name=="nanoda_bin":
        config = TEMP/"nanoda.json"
        config.write_text(json.dumps(dict(use_stdin=False, export_file_path=str(export),
            permitted_axioms=sorted(LEGAL),unpermitted_axiom_hard_error=True,
            num_threads=2,nat_extension=True,string_extension=True)),encoding="utf-8")
        args = [str(config)]
    elif name.startswith("leanchecker"):
        args = ["--from-export",str(export)]
    elif name=="lean4lean":
        args = ["--import",str(export)]
    else:
        args = [str(export)]
    print(f"Starting {name} on the selected export.",flush=True)
    clock = time.monotonic()
    log = TEMP/(name+".log")
    with log.open("wb") as out:
        proc = subprocess.run([binary,*args],stdout=out,stderr=subprocess.STDOUT,
                              env=env,cwd=TEMP,stdin=subprocess.DEVNULL)
    elapsed = time.monotonic()-clock
    raw = log.read_bytes().decode("utf-8","replace").strip()
    print(raw[-950:],flush=True)
    result = "PASS" if proc.returncode==0 else "NO PASS"
    line = f"{result} {name}, exit {proc.returncode}, {elapsed:.1f} s. Binary SHA-256 {digest(binary)}."
    print(line,flush=True)
    return line,proc.returncode

def build():
    for source in META['commands']:
        script, *params=source.split(' ')
        location=P if not script.startswith('交付/') else BASE
        if script.startswith('extension/') or script.startswith('交付/'):
            location=location/Path(script).parent
            script=Path(script).name
        print('Building',source,flush=True)
        logfile=TEMP/(Path(script).stem+'-build-'+str(META['commands'].index(source))+'.txt')
        with logfile.open('wb') as log:
            proc=subprocess.run([sys.executable,'-B','-X','utf8','-u',script,*params],cwd=location,stdout=log,stderr=subprocess.STDOUT)
        tail=logfile.read_text(encoding='utf8',errors='replace').strip().splitlines()
        if proc.returncode:raise RuntimeError('\n'.join(tail[-25:]))
        print(tail[-1] if tail else 'OK',flush=True)

def main():
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument('--replay',choices=('none','default','all'),default='default',
                     help='none still checks export format, roots, axioms and any registered hash')
    cli.add_argument('--reuse-build',action='store_true',help='use already built project objects')
    cli.add_argument('--reuse-export',action='store_true',help='verify an existing export in .build without loading project objects')
    args=cli.parse_args()
    for key in ('LEAN_PATH','LEAN_SRC_PATH','LEAN_SYSROOT'):os.environ.pop(key,None)
    for var in META['dependency_env']:
        if os.environ.get('PREP_LEAN_PROJECT'):os.environ.setdefault(var,os.environ['PREP_LEAN_PROJECT'])
    if not (args.reuse_build or args.reuse_export):build()
    sys.path.insert(0,str(P/'tools'))
    if META['backend']=='prove':from prove import environment
    else:from verify import environment
    cmd,env=environment()
    exe=Path(shutil.which(cmd[0]) or cmd[0]).resolve()
    bindir=Path(os.getenv('REPLAY_BIN',str(exe.parent))).resolve()
    pin='611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9'
    require(pin in subprocess.check_output([bindir/('lean'+SUFFIX),'--version'],cwd=P/'lean',text=True),'Lean version mismatch')
    roots=(BASE/'review/roots.txt').read_text(encoding='utf8').splitlines()
    require(len(roots)==len(set(roots))==META['count'],'root count or names')
    out=TEMP/'proofs.ndjson'
    if not args.reuse_export:
        libs=[str(BASE/v) for v in META['extra_paths']]+env['LEAN_PATH'].split(os.pathsep)
        env.update(LEAN_PATH=os.pathsep.join(libs),LEAN_NUM_THREADS='2',LEAN_ABORT_ON_PANIC='1')
        for mod in META['imports']:
            require(any((Path(folder)/(mod.replace('.','/')+'.olean')).is_file() for folder in libs),'Missing module '+mod)
        tmp=TEMP/'writing.ndjson'
        with tmp.open('wb') as fp:
            subprocess.run([bindir/('leanexport'+SUFFIX),*META['imports'],'--',*roots],cwd=TEMP,env=env,stdout=fp,check=True)
        tmp.replace(out)
    lines,original=inspect(out,roots)
    print('\n'.join(lines),flush=True)
    expected=BASE/'review/export.sha256'
    if expected.is_file():require(expected.read_text(encoding='utf8').strip()==original,'export hash mismatch')
    env=dict(os.environ,LEAN_NUM_THREADS='2',RAYON_NUM_THREADS='2',LEAN_ABORT_ON_PANIC='1')
    seq={'none':[], 'default':['leanchecker'],'all':META['checkers']}[args.replay]
    for name in seq:
        print('Starting',name,flush=True)
        if META['bounded']:
            from bounded_replay import check_one
            description,rc=check_one(name,bindir,env,out,TEMP)
        else:
            description,rc=run(name,bindir,env,out)
        require(rc==0,'checker failed: '+name)
    require(original==digest(out),'export modified during check')
    print(f'PASS {PROJECT}. {len(roots)} theorem roots. {len(seq)} proof checkers completed.',flush=True)
if __name__=='__main__':main()
