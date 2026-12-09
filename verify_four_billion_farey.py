"""Verify the compact four-billion-level certificates or rebuild the GMP computation."""
import argparse
from hashlib import sha256
from pathlib import Path
from subprocess import run,check_output
from tempfile import TemporaryDirectory
from verify_rational_jumps import lean_cell
root=Path(__file__).resolve().parent
args=argparse.ArgumentParser(description=__doc__)
args.add_argument('--replay',action='store_true')
args.add_argument('--seed',type=Path,help='Supply the hash-checked two-billion-level seed for the replay.')
args=args.parse_args()
if args.seed and not args.replay:raise SystemExit('--seed requires --replay')
def digest(p):
    h=sha256()
    with p.open('rb') as stream:
        while z:=stream.read(16<<20):h.update(z)
    return h.hexdigest()
checks=(root/'search-4b-checkpoints.txt').read_text().splitlines()
rows=[r.split() for r in checks]
assert len(rows)==8 and all(row[::2]==['end','denominator-log2','product-log2'] for row in rows)
prev=2_000_000_000
for _,n,_,q,_,a in rows:
    n,q,a=map(int,(n,q,a));assert n==min(prev+prev//10,4_000_000_000) and q*2-10<=a<=q*2
    prev=n
assert (n,q,a)==(4_000_000_000,2_286_456_908,4_572_913_814)
M=list(map(int,(root/'search-4b-metrics.txt').read_text().split()))
G=list(map(int,(root/'search-4b-gains.txt').read_text().split()))
assert M[:2]==[n,len(rows)] and M[3]==q and n<=M[2]<=a+16 and M[5]>=M[4]>=a-3
assert G[:3]==[M[2],M[2]//1024,M[2]%1024] and G[3]>M[2]
sides='right 1 -1 1 2286456905\nleft 2 2 -1 2286456905\n'
assert (root/'search-4b-sides.txt').read_text()==sides
known={name:hash_ for hash_,name in (l.split() for l in (root/'search-4b-digests.txt').read_text().splitlines())}
assert known['search-2b-final.hex']=='f52a25850ce3f064ccb2deac88cf87bf2615aed2e020d9bc4872d4b7dddb246d'
assert known['search-4b-tail.txt']=='827ab96dacba450163ba2d2b19c4ffbb20ceb4bb6ce5e5cda3a6d32b94645fdf'
assert known['search-4b-final.hex']=='871e2d223a46f9c6434c30e0268d29dfa44a6af136d94fed6fa1225fb159dbe1'
assert len(known['search-4b-shared.txt'])==64
if args.replay:
    with TemporaryDirectory() as td:
        t=Path(td)
        def build(name):
            run(['c++','-O3','-std=c++17',str(root/(name+'.cpp')),'-lgmpxx','-lgmp','-o',str(t/name)],check=True)
            return t/name
        gen=build('search_farey_jumps')
        def stage(seed,limit,stub,reference):
            with (t/(stub+'.log')).open('w') as log:
                run([gen,seed,str(limit),t/stub],stdout=log,check=True)
            assert (t/(stub+'.log')).read_bytes()==(root/reference).read_bytes()
            return t/(stub+'-final.hex')
        seed=args.seed
        if seed is None:
            a,b,c,d,j,P=lean_cell(root/'GapJump5000000.lean')
            assert P==1<<5_000_000 and b*c-a*d==1
            small=t/'seed.hex';small.write_text('5000000\n'+''.join(format(v,'x')+'\n' for v in (a,b,c,d,j)))
            mid=stage(small,10**9,'first','search-1b-checkpoints.txt')
            seed=stage(mid,2*10**9,'second','search-2b-checkpoints.txt')
        assert digest(seed)==known['search-2b-final.hex']
        end=stage(seed,4*10**9,'search-4b','search-4b-checkpoints.txt')
        tail=t/'search-4b-tail.txt';shared=t/'search-4b-shared.txt';metrics=t/'metrics.txt'
        assert digest(end)==known[end.name] and digest(tail)==known[tail.name]
        run([build('check_farey_extension'),seed,tail,root/'search-4b-checkpoints.txt',end,shared,metrics],check=True)
        assert list(map(int,metrics.read_text().split()))==M and digest(shared)==known[shared.name]
        assert list(map(int,check_output([build('prefix_gain_scan'),shared],text=True).split()))==G
        assert check_output([build('check_terminal_sides'),end],text=True)==sides
print('Farey levels',n,'common digits',M[2],'minimum logarithmic block gain',G[3])
print('signed cover length',16+2*(123+64+8)+1,'cutoff exponent',2286456905)
print('full-seed secant cover slope exponent',4572913814-4000000000,'radius exponent',4572913814)
