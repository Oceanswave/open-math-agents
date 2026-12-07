"""Recheck each face of the projective coefficient box with exact integers."""
from pathlib import Path
import json

def vertices(depth):
    row=[(0,1),(1,1)]
    for _ in range(depth):
        nxt=[row[0]]
        for (a,b),(c,d) in zip(row,row[1:]):nxt.extend(((a+c,b+d),(c,d)))
        row=nxt
    return row

def main():
    paths=json.loads(Path(__file__).with_name('box-tree-8-64.json').read_text())
    assert len(paths)==6
    v=vertices(8);scale=1<<28;rows=[]
    for i in range(256):
        def coeff(a,b,j):return 256*(b-a),256*a,-j*(b-a),-j*a
        rows.append(tuple(coeff(*v[h],j) for j in (i,i+1) for h in (i,i+1)))
    nodes=leaves=worst=0
    def dot(x,c):return x[0]*c[0]+x[1]*c[1]+x[2]*c[2]+x[3]*c[3]
    def walk(text,k,lo,hi,active):
        nonlocal nodes,leaves,worst
        nodes+=1
        maximum=(hi[0],hi[1],lo[2],lo[3]);minimum=(lo[0],lo[1],hi[2],hi[3])
        active=[row for row in active if (dot(maximum,row[0])>=0 or dot(maximum,row[1])>=0)
                and (dot(minimum,row[2])<=0 or dot(minimum,row[3])<=0)]
        c=text[k]
        if c=='x':
            assert len(active)<=64
            leaves+=1;worst=max(worst,len(active));return k+1
        assert c in '0123'
        i=int(c);mid=(lo[i]+hi[i])//2
        left=hi.copy();left[i]=mid
        right=lo.copy();right[i]=mid
        k=walk(text,k+1,lo,left,active)
        return walk(text,k,right,hi,active)
    for text,(axis,sign) in zip(paths,[(0,-1),(0,1),(1,-1),(1,1),(2,1),(3,1)]):
        lo=[-scale,-scale,0,0];hi=[scale]*4;lo[axis]=hi[axis]=sign*scale
        assert walk(text,0,lo,hi,rows)==len(text)
    print(f'Checked all six faces, {nodes} nodes, {leaves} leaves, maximum surviving subintervals {worst}.')
if __name__=='__main__':main()
