"""Replay the modular-symbol table, its identifying relations, and every quadratic twist."""
from pathlib import Path
from fractions import Fraction
import ast,json,re,shutil,subprocess
from verify_even_twist_symbols import main as check_sums
from verify_even_hecke_relations import solve,relations
d=Path(__file__).resolve().parent
data=json.loads((d/'even-twist-symbols.json').read_text())
assert [r[:2] for r in data['twists']]==json.loads((d/'height-rows.json').read_text())
check_sums()
sel=set(solve())
src=(d/'NormalizedEvenSymbol.lean').read_text().split('theorem table_satisfies')[0]
for t,i,r in relations():
    if (t,i) not in sel:continue
    line=next(s for s in src.splitlines() if s.startswith('  '+t+str(i)+' : '))
    got={int(j):int(k) for k,j in re.findall(r'\((-?\d+):ℚ\)\*x (\d+)',line)}
    assert got=={j:v for j,v in r.items() if v}
gp=shutil.which('gp')
if gp:
    proc=subprocess.run([gp,'-fq',str(d/'all_even_twists.gp')],capture_output=True,text=True,check=True)
    assert not proc.stderr.strip(),proc.stderr
    lines=proc.stdout.splitlines()
    assert ast.literal_eval(lines[0])==['level',64]
    assert [4*Fraction(t) for ln in lines[1:3] for t in ln.strip('[]').split(',')]==data['symbols']
    assert [(p,4*v) for p,v in map(ast.literal_eval,lines[3:])]==[(p,v) for p,_,v in data['twists']]
    print('PARI/GP independently reproduced the 96 table entries and 251 exact sums.')

