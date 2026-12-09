"""Replay the eight archived project leaves and the odd residue-field coordinate change."""
from pathlib import Path
import re
from link_twist_arithmetic import outputs,leaves
from verify_complete_twist_values import main as replay
from prepare_twist_theta_table import joint

def points(p):
    return {(x,y) for x in range(p) for y in range(p) if (y*y-x**3+4*x)%p==0}

def main():
    root=Path(__file__).resolve().parent
    for name,source in outputs():
        assert (root/(name+'.lean')).read_text()==source,name
    recorded={}
    for tag in leaves:
        source=(root/('LinkedTwist'+tag+'.lean')).read_text()
        for b,v in re.findall(r'theorem value\s*:\s*twist (\d+)\s*=\s*(\d+)',source):
            assert int(b) not in recorded
            recorded[int(b)]=int(v)
    assert recorded=={b:v for b,v,a,d in joint()}
    replay()
    checked=0
    for p in (3,5,7,11,13,17,19,23,29,31):
        base=points(p)
        for i in range(12):
            u=1+i%(p-1);r,s,t=(3*i+1)%p,(i*i+2)%p,(7*i+5)%p
            U=pow(u,-1,p)
            a1,a2,a3,a4,a6=(2*s*U,(3*r-s*s)*U**2,2*t*U**3,
                 (-4+3*r*r-2*s*t)*U**4,(r**3-4*r-t*t)*U**6)
            curve={(x,y) for x in range(p) for y in range(p) if
                (y*y+a1*x*y+a3*y-x**3-a2*x*x-a4*x-a6)%p==0}
            image={((u*u*x+r)%p,(u**3*y+s*u*u*x+t)%p) for x,y in curve}
            assert image==base and len(curve)==len(base)
            checked+=1
        if p in (3,5):
            a=p-len(base)
            assert a=={3:0,5:2}[p]
            v=[1,a]
            for n in range(2,12):v.append(a*v[-1]-p*v[-2])
            assert all(v[n]-a*v[n-1]+p*v[n-2]==0 for n in range(2,12))
    print(f'All 251 leaf values and {checked} residue-field isomorphisms replayed.')
if __name__=='__main__':main()
