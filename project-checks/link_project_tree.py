"""Link the archived 57 project proofs into one unconditional Lean theorem."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import shutil

parser=argparse.ArgumentParser(description=__doc__)
parser.add_argument('archive',type=Path,help='project-checks directory')
parser.add_argument('formal_conjectures',type=Path,help='pinned Lean checkout with its Lake dependencies')
parser.add_argument('build',type=Path,help='local build cache')
parser.add_argument('--shared-cache',type=Path,help='reuse already kernel-compiled modular arithmetic sources with matching hashes')
parser.add_argument('--previous-cache',type=Path,help='reuse unchanged modules from the earlier monolithic replay')
args=parser.parse_args()
archive=args.archive.resolve()
fc=args.formal_conjectures.resolve()
assert subprocess.check_output(['git','-C',fc,'rev-parse','HEAD'],text=True).strip()=='9097e2f90e66d2f6244209cb1c07f7120d17ec53'
meta=(archive/'manifest.json').read_bytes()
compose=(archive/'Compose.lean').read_bytes()
shared_meta=(archive/'linked-support'/'manifest.json').read_bytes()
shared=json.loads(shared_meta)
fingerprint=hashlib.sha256(meta+compose+shared_meta+Path(__file__).read_bytes()).hexdigest()
work=args.build.resolve()/fingerprint
work.mkdir(parents=True,exist_ok=True)
manifest=json.loads(meta)
modules={}
leaves=[]
for row in manifest['files']:
    rel=Path(row['path'])
    src=(archive/rel).read_bytes()
    assert hashlib.sha256(src).hexdigest()==row['sha256']
    raw=src.decode()
    if rel.parent.name=='proofs':
        index=len(leaves)+1
        mod=f'NoeLeaf{index:02}'
        imports=re.findall(r'^import [^\n]+$',raw,re.M)
        body=re.sub(r'^import [^\n]+$','',raw,flags=re.M)
        assert re.search(r'^(?:theorem|lemma) OMA\.solution\b',body,re.M)
        raw='\n'.join(imports)+'\nnamespace '+mod+'\n'+body+'\nend '+mod+'\n'
        cfg=shared['proof_bodies'].get(str(index))
        if cfg:
            original=src.decode()
            a,b=cfg['bounds']
            proof=original[a:b]
            assert hashlib.sha256(proof.encode()).hexdigest()==cfg['body_sha256']
            end=original[original.index('theorem OMA.solution',b):]
            assert re.fullmatch(r'theorem OMA\.solution[^\n]+\s*',end)
            raw='\n'.join(imports+['import '+k for k in cfg['imports']])+'\n'+proof+'\n'+end.replace('theorem OMA.solution','theorem '+mod+'.OMA.solution',1)
        leaves.append(mod)
    else:
        root='OMAStatements.S_' if rel.parent.name=='statements' else 'OMAReductions.R_'
        mod=root+re.sub('[^a-zA-Z0-9]','_',rel.stem)
    modules[mod]=raw
assert len(leaves)==57
modules['NoeCompose']=compose.decode()
linked='\n'.join('import '+n for n in ['NoeCompose',*leaves])+'\nnamespace NoeProject\n'
linked+='theorem checked : type_of% @OMA.S_oeis_a121571.main :=\n  compose\n'
linked+=''.join('    '+leaf+'.OMA.solution\n' for leaf in leaves)+'#print axioms checked\nend NoeProject\n'
modules['NoeComplete']=linked
env=dict(os.environ)
lakepath=subprocess.check_output(['lake','env','printenv','LEAN_PATH'],cwd=fc,env=env,text=True).strip()
env['LEAN_PATH']=os.pathsep.join([str(work),lakepath])
lean=subprocess.check_output(['lake','env','which','lean'],cwd=fc,env=env,text=True).strip()
shared_dir=args.shared_cache.resolve() if args.shared_cache else work/'shared'
shared_dir.mkdir(parents=True,exist_ok=True)
env['LEAN_PATH']=os.pathsep.join([str(work),str(shared_dir),lakepath])
for name,row in shared['modules'].items():
    src=archive.parent/row['path']
    assert hashlib.sha256(src.read_bytes()).hexdigest()==row['sha256']
    local=shared_dir/(name+'.lean')
    obj=local.with_suffix('.olean')
    if args.shared_cache:
        assert local.read_bytes()==src.read_bytes() and obj.is_file(), name
        continue
    if local.exists() and local.read_bytes()==src.read_bytes() and obj.exists():
        continue
    shutil.copyfile(src,local)
    stage=obj.with_suffix('.stage.olean')
    print('Checking shared module '+name,flush=True)
    subprocess.run([lean,'-j1','-s','65536','-o',str(stage),local.name],cwd=shared_dir,env=env,check=True)
    stage.replace(obj)
print(f"Verified the source hashes for {len(shared['modules'])} modular arithmetic dependencies.",flush=True)
done=set()
def compile_module(mod):
    if mod in done:
        return
    raw=modules[mod]
    for imp in re.findall(r'^import ([\w.]+)',raw,re.M):
        if imp in modules:
            compile_module(imp)
    rel=Path(*mod.split('.'))
    src=(work/rel).with_suffix('.lean')
    target=src.with_suffix('.olean')
    log=src.with_suffix('.log')
    src.parent.mkdir(exist_ok=True,parents=True)
    if args.previous_cache and (mod.startswith('OMA') or mod=='NoeCompose' or mod in leaves[:17]) and not target.exists():
        previous=(args.previous_cache/rel).with_suffix('.lean')
        old=previous.with_suffix('.olean')
        if previous.is_file() and previous.read_text()==raw and old.is_file():
            src.write_text(raw)
            os.link(old,target)
            shutil.copyfile(previous.with_suffix('.log'),log)
    if not (target.exists() and src.is_file() and src.read_text()==raw):
        src.write_text(raw)
        stage=target.with_suffix('.stage.olean')
        print('Checking '+mod,flush=True)
        with log.open('w') as out:
            cmd=[lean,'-j1','-s','65536','-o',str(stage),str(src.relative_to(work))]
            result=subprocess.run(cmd,cwd=work,env=env,stdout=out,stderr=subprocess.STDOUT)
        if result.returncode:
            print(log.read_text()[-3500:],flush=True)
            raise SystemExit(result.returncode)
        stage.replace(target)
    done.add(mod)
compile_module('NoeComplete')
report=(work/'NoeComplete.log').read_text()
audit=re.search(r"'NoeProject.checked' depends on axioms: \[([^\]]+)\]",report)
assert audit and set(a.strip() for a in audit[1].split(',')) <= {'propext','Classical.choice','Quot.sound'},report
print(report.strip(),flush=True)
print(f'{len(done)} linked Lean modules, {len(leaves)} terminal proofs, one unconditional theorem.',flush=True)

