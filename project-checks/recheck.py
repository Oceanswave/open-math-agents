"""Replay project-format proofs with the project's checker and a private Lean checkout."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('project',type=Path,help='clean pinned open-math-agents checkout')
    parser.add_argument('formal_conjectures',type=Path,help='pinned checkout with its Lake packages')
    parser.add_argument('--only',help='check this single path from manifest.json')
    args=parser.parse_args()
    archive=Path(__file__).resolve().parent
    manifest=json.loads((archive/'manifest.json').read_text())
    project=args.project.resolve()
    reference=args.formal_conjectures.resolve()
    def rev(repo):
        return subprocess.check_output(['git','-C',repo,'rev-parse','HEAD'],text=True).strip()
    if rev(project)!=manifest['checker_commit']:
        raise ValueError('expected open-math-agents at '+manifest['checker_commit'])
    pinned=json.loads((project/'data/catalog.json').read_text())['meta']['upstreamCommit']
    if rev(reference)!=pinned:
        raise ValueError('expected formal-conjectures at '+pinned)
    files=manifest['files']
    selection=[r['path'] for r in files if r['path']!=manifest['statement'] and (not args.only or args.only==r['path'])]
    if not selection:
        raise ValueError('no matching proof or reduction in the manifest')
    with tempfile.TemporaryDirectory(prefix='noe-project-checks-') as folder:
        work=Path(folder)
        for src in ['tools','data','content']:
            if (project/src).exists():
                (work/src).symlink_to(project/src,target_is_directory=True)
        for row in files:
            path=row['path']
            raw=(archive/path).read_bytes()
            if hashlib.sha256(raw).hexdigest()!=row['sha256']:
                raise ValueError('checksum mismatch for '+path)
            (work/path).parent.mkdir(exist_ok=True)
            (work/path).write_bytes(raw)
        fc=work/'formal-conjectures'
        subprocess.run(['git','init','--quiet',fc],check=True)
        objects=subprocess.check_output(['git','-C',reference,'rev-parse','--path-format=absolute','--git-path','objects'],text=True).strip()
        (fc/'.git/objects/info/alternates').write_text(objects+'\n')
        subprocess.run(['git','-C',fc,'update-ref','--no-deref','HEAD',pinned],check=True)
        subprocess.run(['git','-C',fc,'checkout','HEAD','--','lakefile.toml','lean-toolchain','lake-manifest.json'],check=True)
        (fc/'.lake').mkdir(exist_ok=True)
        (fc/'.lake/packages').symlink_to(reference/'.lake/packages',target_is_directory=True)
        env={**os.environ,'OMA_FC':str(fc),'ELAN_TOOLCHAIN':(fc/'lean-toolchain').read_text().strip()}
        for var in ['OMA_CHECK_GIT_SOURCE','OMA_FC_TEMPLATE','OMA_FC_SHARED_SOURCES']:
            env.pop(var,None)
        for name in selection:
            report=work/'verdict.json'
            print('Checking',name,flush=True)
            result=subprocess.run(['bash','tools/check.sh',name,report],cwd=work,env=env)
            verdict=json.loads(report.read_text())
            if result.returncode or verdict['verdict']!='accepted':
                raise RuntimeError(str(verdict))
            print(verdict['reason'],flush=True)
        if not args.only:
            shutil.copyfile(archive/'Compose.lean',fc/'Compose.lean')
            subprocess.run(['lake','env','lean','Compose.lean'],cwd=fc,env=env,check=True)
        print(f'Accepted {len(selection)} project files.',flush=True)

if __name__=='__main__':
    main()

