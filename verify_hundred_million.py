"""Reproduce the 100,000,000-step integer calculation from the published Lean seed."""
from hashlib import sha256
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

from verify_rational_jumps import lean_cell

root = Path(__file__).resolve().parent
seedbits = root / 'signed-digits-5000000.txt'
assert sha256(seedbits.read_bytes()).hexdigest() == 'cf6f308df65bc3e63c4d4f5e43a3d1dd30936b7c745ed294a536922c7b2b0a46'
a,b,c,d,j,M = lean_cell(root / 'GapJump5000000.lean')
assert M == 1 << 5_000_000 and b*c - a*d == 1
with TemporaryDirectory() as directory:
    temp = Path(directory)
    seed = temp / 'seed.hex'
    seed.write_text('5000000\n' + ''.join(format(x,'x')+'\n' for x in (a,b,c,d,j)))
    for name in ('search_farey_jumps','check_farey_jump_search'):
        run(['c++','-O3','-std=c++17',str(root/(name+'.cpp')),'-lgmpxx','-lgmp','-o',str(temp/name)],check=True)
    with (temp/'checkpoints.txt').open('w') as out:
        run([temp/'search_farey_jumps',seed,'100000000',temp/'search'],stdout=out,check=True)
    run([temp/'check_farey_jump_search',seedbits,temp/'search-tail.txt',temp/'checkpoints.txt',
         temp/'search-final.hex',temp/'prefix.txt',temp/'metrics.txt'],check=True)
    assert (temp/'metrics.txt').read_text().split() == '100000000 32 114325414 57162709 114325413 114325436'.split()
    h=sha256(seedbits.read_bytes().strip())
    h.update((temp/'search-tail.txt').read_bytes().strip())
    assert h.hexdigest() == '6146bc4e952ade7dbb2e7eb42d331273f083b36fb000a31a8e183993bf456ede'
    assert sha256((temp/'prefix.txt').read_bytes()).hexdigest() == 'bccd9d5775a7ce35080f580cfd1f3fa600da66c7cc6be6a0b2a1633dd760850c'

