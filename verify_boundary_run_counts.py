"""Replay the aggregate and each additional boundary-window count against two complete tables."""
import csv,re
from pathlib import Path
p=Path(__file__).resolve().parent
def rows(name):
    with (p/name).open() as f:return list(csv.DictReader(f,delimiter='\t'))
def run(size):
    columns=rows('fourth-run-columns.tsv')
    assert columns==rows('fourth-run-words.tsv') and len(columns)==240
    windows=rows('boundary-windows.tsv')
    entries={}
    def add(i,v):
        assert i not in entries and v==int(columns[i]['run_starts'])
        entries[i]=v
    for src in p.glob('RunRows*Group*.lean'):
        for i,v in re.findall(r'\((\d+),(\d+)\)',src.read_text().split('set_option')[0]):add(int(i),int(v))
    s=(p/f'AdjacentColumnCounts{size}.lean').read_text()
    for i,v in re.findall(r'\((\d+),(\d+)\)',s.split('def extra:',1)[1].split('theorem extra_exact')[0]):add(int(i),int(v))
    rest=sorted(set(range(240))-entries.keys())
    assert rest==([86,87,231,232] if size==236 else [])
    assert len(entries)==size
    assert sum(entries.values())==int(re.search(r'\(entries.map Prod.snd\).sum=(\d+):=',s)[1])
    expected={236:2611338755,240:2840984453}[size]
    assert sum(entries.values())==expected
    for r in ([85] if size==236 else [85,86,87]):
        loss='gained' if r==85 else 'lost'
        pieces=[v for v in windows if int(v['residue'])==r]
        for file in p.glob(f'RunSlice{r}x*.lean'):
            m=re.search(r'\(boundaryWindow \d+ \d+ \d+ \d+ \d+ (\d+) (\d+)\)=(\d+)',file.read_text())
            if m is None:continue
            lo,w,val=map(int,m.groups())
            # The published independent table splits each large window into 2^24-index pieces.
            hit=[z for z in pieces if lo<=int(z['start'])<lo+w]
            assert hit and sum(int(z[loss]) for z in hit)==val,(file.name,lo,val)
    print(f'{size} exact residue counts give {expected:,} starts. Outstanding classes {rest}. Independent per-window and complete tables agree.')
if __name__=='__main__':run(236)
