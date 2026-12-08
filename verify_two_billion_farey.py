"""Verify the compact certificates or reproduce their two-billion-level GMP replay."""
import argparse
from fractions import Fraction as F
from hashlib import sha256
from shutil import copyfile
from pathlib import Path
from subprocess import run,check_output
from tempfile import TemporaryDirectory
from verify_rational_jumps import lean_cell
from verify_forbidden_covers import farey_image

root=Path(__file__).resolve().parent
expected=[2000000000,64,2286455625,1143227814,2286455623,2286455650]
tail_sha='7c27acafbce3c58fec50cea955accfe8bc16ed2730b8fb8d2b06f3aa9c138597'
prefix_sha='000702b19087d9412c8409a7dce8f822fd5e347d0b933bb2289d006dd716bba3'
def digest(path):
    h=sha256()
    with path.open('rb') as stream:
        for chunk in iter(lambda:stream.read(8<<20),b''):h.update(chunk)
    return h.hexdigest()
def compare(tail,shared,metrics):
    assert list(map(int,metrics.read_text().split()))==expected
    assert digest(tail)==tail_sha and digest(shared)==prefix_sha
def join(a,na,b,nb,out):
    with out.open('wb') as dest:
        for filename,size in [(a,na),(b,nb)]:
            with filename.open('rb') as src:
                while size:
                    chunk=src.read(min(size,8<<20))
                    assert chunk
                    size-=len(chunk);dest.write(chunk)
                assert src.read()==b'\n'
        dest.write(b'\n')
def anchor():
    centers=[F(*map(int,row.split())) for row in (root/'drift-anchor-18.txt').read_text().splitlines()]
    assert len(centers)==16
    for start,finish,part in [(F(5,12),F(0x32d,0x78e),centers[:6]),(F(0x452,0xa47),F(3,7),centers[6:])]:
        end=start
        for r in part:
            image=F(*farey_image(r.numerator,r.denominator))
            lo,hi=sorted((image,r))
            assert lo<end<hi;end=hi
        assert finish<end
parser=argparse.ArgumentParser(description=__doc__)
act=parser.add_mutually_exclusive_group()
act.add_argument('--replay',action='store_true')
act.add_argument('--existing',type=Path)
parser.add_argument('--save-prefix',type=Path,help='Save the regenerated ASCII prefix after verifying its hash.')
args=parser.parse_args()
if args.save_prefix and not args.replay: parser.error('--save-prefix requires --replay')
seedbits=root/'signed-digits-5000000.txt'
checks=root/'search-2b-all-checkpoints.txt'
assert digest(seedbits)=='cf6f308df65bc3e63c4d4f5e43a3d1dd30936b7c745ed294a536922c7b2b0a46'
assert checks.read_bytes()==(root/'search-1b-checkpoints.txt').read_bytes()+(root/'search-2b-checkpoints.txt').read_bytes()
rows=[r.split() for r in checks.read_text().splitlines()]
assert len(rows)==64 and rows[-1]==['end','2000000000','denominator-log2','1143227814','product-log2','2286455626']
assert all(r[::2]==['end','denominator-log2','product-log2'] for r in rows)
assert all(int(a[1])<int(b[1]) for a,b in zip(rows,rows[1:]))
assert list(map(int,(root/'search-2b-metrics.txt').read_text().split()))==expected
expected_sides='right 2 -2 1 1143227812\nleft 3 3 -1 1143227810\n'
assert (root/'search-2b-sides.txt').read_text()==expected_sides
anchor()
with TemporaryDirectory() as tmpdir:
    tmp=Path(tmpdir)
    def build(name):
        run(['c++','-O3','-std=c++17',str(root/(name+'.cpp')),'-lgmpxx','-lgmp','-o',str(tmp/name)],check=True)
        return tmp/name
    run([build('check_drift_seed'),seedbits,root/'drift-jumps-to-5m.txt'],check=True)
    if args.existing:
        d=args.existing
        assert (d/'search-2b-all-checkpoints.txt').read_bytes()==checks.read_bytes()
        compare(d/'search-2b-all-tail.txt',d/'search-2b-shared.txt',d/'search-2b-metrics.txt')
        assert check_output([build('check_terminal_sides'),d/'search-2b-final.hex'],text=True)==expected_sides
    if args.replay:
        a,b,c,d,j,M=lean_cell(root/'GapJump5000000.lean')
        assert M==1<<5000000 and b*c-a*d==1
        seed=tmp/'seed.hex'
        seed.write_text('5000000\n'+''.join(format(x,'x')+'\n' for x in (a,b,c,d,j)))
        generator=build('search_farey_jumps')
        for n,source,basename,reference in [(10**9,seed,'first','search-1b-checkpoints.txt'),(2*10**9,tmp/'first-final.hex','second','search-2b-checkpoints.txt')]:
            log=tmp/(basename+'.log')
            with log.open('w') as out:
                run([generator,source,str(n),tmp/basename],stdout=out,check=True)
            assert log.read_bytes()==(root/reference).read_bytes()
        tail=tmp/'tail.txt'
        join(tmp/'first-tail.txt',995000000,tmp/'second-tail.txt',1000000000,tail)
        run([build('check_farey_jump_search'),seedbits,tail,checks,tmp/'second-final.hex',tmp/'shared.txt',tmp/'metrics.txt'],check=True)
        compare(tail,tmp/'shared.txt',tmp/'metrics.txt')
        if args.save_prefix: copyfile(tmp/'shared.txt',args.save_prefix)
        assert check_output([build('check_terminal_sides'),tmp/'second-final.hex'],text=True)==expected_sides
print('64 replay checkpoints, 2,286,455,625 shared bits, 391 intervals per signed cover at cutoff 2^1,143,227,810')

