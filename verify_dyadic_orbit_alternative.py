"""Check the five exclusion triples and the nine iterate inequalities over exact fractions."""
from fractions import Fraction as Q
from pathlib import Path
import re
import verify_full_farey_history as history

def check():
    history.C=Q(49,400)
    angles=(Q(13971,16384),Q(6993,8192))
    rows=history.fan(4,False,False,*angles)
    cases=[((1,0,Q(1,8)),(5,0,6)),((0,-1,-Q(121,100)),(3,0,6)),
           ((0,1,Q(63,50)),(1,0,3)),((-1,Q(39,400),0),(1,0,3)),
           ((1,-Q(41,400),0),(5,0,6))]
    def det(u,v):return u[0]*v[1]-u[1]*v[0]
    for row,indices in cases:
        a,b,c=([row,*rows][i] for i in indices)
        weights=(det(b,c),det(c,a),det(a,b))
        dots=[sum(w*v[j] for w,v in zip(weights,(a,b,c))) for j in range(3)]
        assert min(weights)>=0 and dots[:2]==[0,0] and dots[2]>0
    src=Path(__file__).with_name('OrbitSixSteps.lean').read_text().split('theorem advance_six_from')[0]
    calls=re.findall(r'have z:=advance_(lower|upper).*?\(a:=(\d+(?:/\d+)?)\) \(d:=(\d+(?:/\d+)?)\) \[([a-z,]*)\]',src)
    assert len(calls)==9
    ends={}
    for direction,l,u,bits in calls:
        l,u=Q(l),Q(u)
        assert l==ends.get(direction,Q(0))
        left,right=(1,-1,-1),(0,1,1)
        def mid(l,r):return l[0]+r[0],l[1]+r[1],Q(l[2]+r[2],2)
        for bit in bits.split(','):
            if bit=='true':left=mid(left,right)
            elif bit=='false':right=mid(left,right)
            else:raise ValueError(bit)
        a,h,j=mid(left,right)
        assert j==u
        for angle in angles:
            den=a+h*angle
            assert den>0
            if direction=='lower':assert Q(h,den)<=Q(49,400)+Q(121,100)*l
            else:assert Q(h,den)>=Q(1,8)+Q(63,50)*l
        ends[direction]=u
    assert ends=={'lower':Q(3,256),'upper':Q(225,16384)}
    assert (Q(1,8)+Q(63,50)/64)*(angles[1]+6)<1
    print('Verified five infeasible linear systems and nine signed graph enclosures. Sixth iterate lower bound 3/256, all-iterate upper bound 1/64.')
if __name__=='__main__':check()
