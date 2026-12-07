"""Independently check the published finite product bound on the signed bisection."""
from pathlib import Path
import re
from verify_rational_jumps import lean_cell,advance
ROOT=Path(__file__).resolve().parent
bits=(ROOT/'signed-digits-3000000.txt').read_text().strip()
b,d,l,h=1237,697,607,302
for n in range(16,204):
    assert b*d>6*(1<<n)
    g=2*l-2*h+d-b
    assert bits[n]==('1' if g>0 else '0')
    if g>0:b,l,h=b+d,g,2*h
    else:d,l,h=b+d,2*l,-g
rows={}
for file in ROOT.glob('Lock*.lean'):
    for end,prior in re.findall(r'theorem locked(\d+)\s*:\s*Locked [\w.]+\s*:=\s*lock locked(\d+)',file.read_text()):
        rows[int(end)]=int(prior)
old=203
s=advance((0,1,1,1,0,1),bits[:old])
count=0
for end in sorted(e for e in rows if old<e<=3_000_000):
    assert rows[end]==old, (old,end)
    assert s[1]*s[3]>6*(1<<end)
    s=advance(s,bits[old:end]) if end<=8192 else lean_cell(ROOT/f'GapJump{end}.lean')
    old=end
    count+=1
assert old==3_000_000 and count==98
b,d=s[1],s[3]
assert b*d>6*(1<<3_429_734)
assert b*d+429735*min(b,d)**2>6*(1<<3_429_751)
print(f"Verified the signed seed, {count} interval bounds, and all depths through 3,429,751.")

