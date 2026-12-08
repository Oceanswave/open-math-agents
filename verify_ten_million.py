"""Replay the Lean ten-million-step terminal and digit certificate with two integer algorithms."""
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
from subprocess import run
from verify_rational_jumps import lean_cell

root=Path(__file__).resolve().parent
seed=lean_cell(root/'GapJump5000000.lean')
ref=lean_cell(root/'GapJump10000000.lean')
def cell_text(s,n):
    assert s[-1]==1<<n
    return str(n)+'\n'+''.join(format(x,'x')+'\n' for x in s[:-1])
with TemporaryDirectory() as folder:
    tmp=Path(folder)
    (tmp/'seed').write_text(cell_text(seed,5_000_000))
    for name in ('search_farey_jumps','check_farey_jump_search'):
        run(['c++','-O3','-std=c++17',root/(name+'.cpp'),'-lgmpxx','-lgmp','-o',tmp/name],check=True)
    with (tmp/'steps').open('w') as out:
        run([tmp/'search_farey_jumps',tmp/'seed','10000000',tmp/'search'],stdout=out,check=True)
    assert (tmp/'search-final.hex').read_text()==cell_text(ref,10_000_000)
    run([tmp/'check_farey_jump_search',root/'signed-digits-5000000.txt',tmp/'search-tail.txt',tmp/'steps',
         tmp/'search-final.hex',tmp/'shared',tmp/'stats'],check=True)
    assert (tmp/'stats').read_text().split()=='10000000 8 11432464 5716233 11432461 11432481'.split()
    assert sha256((tmp/'shared').read_bytes()).hexdigest()=='5075ce44aad0dcc90dae7dfa5eeb8778ba0738de27c1e4541ceca55e077bfa9e'
    h=sha256((root/'signed-digits-5000000.txt').read_bytes().strip())
    h.update((tmp/'search-tail.txt').read_bytes())
    assert h.hexdigest()=='e4aa202d8e06bbe8bd639d37179c20e78b1e831a11eeed40ba414039542fce20'

