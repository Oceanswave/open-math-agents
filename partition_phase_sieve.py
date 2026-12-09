"""Partition costly verified rows into independent bounded sections without changing the old theorem."""
from pathlib import Path
from collections import defaultdict,Counter
from screen_continuant_phases import candidates
import re
p=Path(__file__).resolve().parent
counts=defaultdict(Counter)
U=2147483647
for m,r,_,_ in candidates(10**15):
    j=(r+31*m)//U
    lo=((400*68719476769+41*31)*m)//(41*U+400*69273665)+1
    counts[m][(j-lo)//64]+=1
ns='MinkowskiSeparation.MixedGrowth.Chords.BirthFan'
head='import QuickPhaseSieve\nnamespace '+ns+'\n'
opts='set_option maxRecDepth 50000 in\nset_option maxHeartbeats 0 in\n'
def slices(m):
    if sum(counts[m].values())<100:
        return opts+f'theorem checkRow{m} : slicePass sieveCap {m}=true := quick_slice_sound (by decide +kernel)\n'
    lo=((400*68719476769+41*31)*m)//(41*U+400*69273665)+1
    hi=((400*68719476769+39*31)*m-1)//(39*U+400*69273665)
    total=(hi+1-lo+63)//64
    groups=[];a=0;size=0
    for j in range(total):
        if size>=80 or j-a>=64:
            groups.append((a,j));a=j;size=0
        size+=counts[m][j]
    groups.append((a,total))
    out=''
    for a,b in groups:
        out+=opts+f'private theorem cert{m}_{a}:sectionPass {m} {a} {b-a}=true := by decide +kernel\n'
    out+=f'theorem checkRow{m}:slicePass sieveCap {m}=true:=by\n  apply slice_of_segments\n  intro j H\n  change j<{total} at H\n'
    for a,b in groups[:-1]:
        out+=f'  by_cases h{b}:j<{b}\n  · exact section_at cert{m}_{a} (by omega) (by omega)\n'
    a,b=groups[-1];out+=f'  exact section_at cert{m}_{a} (by omega) (by omega)\n'
    return out
for path in sorted(p.glob('ContinuantSieveBlock*.lean')):
    start=int(path.stem[-4:])
    if start<597:continue
    s=path.read_text()
    n=int(re.search(r'blockPass '+str(start)+r' (\d+)',s)[1])
    rows=list(range(start,start+n))
    dense=[m for m in rows if counts[m]]
    if not dense:continue
    for m in dense:
        (p/f'ByteRow{m:04}.lean').write_text(head+slices(m)+'end '+ns+'\n')
    out='import QuickPhaseSieve\n'+''.join(f'import ByteRow{m:04}\n' for m in dense)+'namespace '+ns+'\n'
    for m in rows:
        if m not in dense:out+=slices(m)
    out+=f'theorem sieveBlock{start:04} : blockPass {start} {n}=true := by\n  apply List.all_eq_true.mpr\n  intro j H\n  have size:j<{n}:=List.mem_range.mp H\n  interval_cases j\n'
    for m in rows:out+=f'  · exact checkRow{m}\n'
    path.write_text(out+'end '+ns+'\n')
print('Verified row sections prepared.',flush=True)
