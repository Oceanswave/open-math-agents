"""Use finite sign and exclusion certificates to locate every lower fixed point."""
from argparse import ArgumentParser
from hashlib import sha256
from json import dumps
from pathlib import Path

def branches(reg):
    b,d,a,c = reg
    e = 2*a-2*c+d-b
    return (b,b+d,2*a,-e), (b+d,d,e,2*c)

def decide_cell(reg):
    wave = [reg]
    visited = 0
    depth = 0
    while wave:
        more = []
        for b,d,a,c in wave:
            visited += 1
            if a > b or c > d:
                continue
            if a*c >= 0:
                return True, visited, depth
            more.extend(branches((b,d,a,c)))
        wave = more
        depth += 1
    return False, visited, depth

def census(depth, save_at=()):
    if depth < 16:
        raise ValueError('choose depth >= 16')
    # At depth 16 the unique seed is [27549/65536,27550/65536].
    active = [(27549,(1237,697,607,302))]
    max_states = 0
    max_depth = 0
    total = 0
    cuts = {}
    for n in range(16,depth+1):
        if n in save_at or n == depth:
            words = [i.to_bytes((n+7)//8,'big') for i,_ in active]
            cuts[n] = dict(occupied=len(words), first_hex=hex(active[0][0]) if n<=256 else None,
                           last_hex=hex(active[-1][0]) if n<=256 else None,
                           concatenated_prefix_sha256=sha256(b''.join(words)).hexdigest())
        if n == depth:
            break
        next_active = []
        for j, box in active:
            for digit, child in enumerate(branches(box)):
                yes, states, extra = decide_cell(child)
                total += states
                max_states = max(max_states, states)
                max_depth = max(max_depth, extra)
                if yes:
                    next_active.append((2*j+digit, child))
        if not next_active:
            raise AssertionError('lost the known seed crossing')
        active = next_active
    return dict(depth=depth, checkpoints=cuts, states=total,
                maximum_states_in_one_decision=max_states, maximum_extra_depth=max_depth)

if __name__ == '__main__':
    parser=ArgumentParser()
    parser.add_argument('--depth',type=int,default=4096)
    parser.add_argument('--verify',type=Path)
    args=parser.parse_args()
    result=census(args.depth,(16,32,64,128,256,1024))
    data=dumps(result,sort_keys=True,indent=2)+'\n'
    if args.verify is None and args.depth == 4096:
        args.verify = Path(__file__).resolve().with_name('fixed-enclosures-4096.json')
    if args.verify:
        assert args.verify.read_text()==data
    print(data,end='')

