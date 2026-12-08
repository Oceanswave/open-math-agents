"""Replay the one-billion-level calculation, or check file digests from an existing replay."""
import argparse
from hashlib import sha256
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory
from verify_rational_jumps import lean_cell

root = Path(__file__).resolve().parent
seedbits = root / 'signed-digits-5000000.txt'
checkpoints = root / 'search-1b-checkpoints.txt'
expected = [1000000000, 56, 1143231831, 571615918, 1143231831, 1143231858]

def digest(path):
    h = sha256()
    with path.open('rb') as data:
        for chunk in iter(lambda: data.read(4<<20), b''):
            h.update(chunk)
    return h.hexdigest()

def compare(tail, shared, metrics):
    assert list(map(int,metrics.read_text().split())) == expected
    assert digest(tail) == '4d2bdc127808ea95a6d0c6fd8812cb169320be0d2ee7ebb284e3a4832fe8d57b'
    assert digest(shared) == 'f4fbdf2cad8a3af7859f632b3b4e35d1dcbb85e22a8d38c15ee5dfd8fc62b6d4'

parser = argparse.ArgumentParser(description=__doc__)
actions = parser.add_mutually_exclusive_group()
actions.add_argument('--replay',action='store_true',help='rebuild both C++ programs and replay from the Lean seed')
actions.add_argument('--existing',type=Path,help='check an existing search-1b output directory')
args = parser.parse_args()
assert digest(seedbits) == 'cf6f308df65bc3e63c4d4f5e43a3d1dd30936b7c745ed294a536922c7b2b0a46'
rows = [line.split() for line in checkpoints.read_text().splitlines()]
assert len(rows) == 56 and rows[-1] == 'end 1000000000 denominator-log2 571615918 product-log2 1143231834'.split()
assert all(row[::2] == ['end','denominator-log2','product-log2'] for row in rows)
assert all(int(a[1]) < int(b[1]) for a,b in zip(rows,rows[1:]))
if args.existing:
    prefix = args.existing
    assert (prefix/'search-1b-checkpoints.txt').read_bytes() == checkpoints.read_bytes()
    compare(prefix/'search-1b-tail.txt',prefix/'search-1b-shared.txt',prefix/'search-1b-metrics.txt')
if args.replay:
    a,b,c,d,j,M = lean_cell(root/'GapJump5000000.lean')
    assert M == 1<<5000000 and b*c-a*d == 1
    with TemporaryDirectory() as directory:
        temp = Path(directory)
        seed = temp/'seed.hex'
        seed.write_text('5000000\n'+''.join(format(x,'x')+'\n' for x in (a,b,c,d,j)))
        for name in ('search_farey_jumps','check_farey_jump_search'):
            run(['c++','-O3','-std=c++17',str(root/(name+'.cpp')),'-lgmpxx','-lgmp','-o',str(temp/name)],check=True)
        with (temp/'checkpoints.txt').open('w') as out:
            run([temp/'search_farey_jumps',seed,'1000000000',temp/'search'],stdout=out,check=True)
        assert (temp/'checkpoints.txt').read_bytes() == checkpoints.read_bytes()
        run([temp/'check_farey_jump_search',seedbits,temp/'search-tail.txt',temp/'checkpoints.txt',temp/'search-final.hex',temp/'shared.txt',temp/'metrics.txt'],check=True)
        compare(temp/'search-tail.txt',temp/'shared.txt',temp/'metrics.txt')

