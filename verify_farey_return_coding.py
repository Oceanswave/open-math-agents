from collections import defaultdict
from math import gcd

def verify():
    cases=0
    starts=0
    arcs=0
    for L in range(4,50):
        for k in range(1,L):
            if gcd(k,L)!=1:continue
            m=(-pow(k,-1,L))%L
            n=L-m
            a=(k*m+1)//L
            b=k-a
            if m<2:continue
            assert a*n-b*m==1 and 0<a<=m and 0<=b<n
            profiles=[tuple((h+t*k)//L for t in range(L)) for h in range(L)]
            assert len(set(profiles))==L
            vertices=defaultdict(list)
            for h,counts in enumerate(profiles):vertices[counts[:-1]].append(h)
            assert sorted(q for q in vertices.values() if len(q)>1)==[[k-1,k]]
            for h,period,label in ((k,m,1),(k-1,n,0)):
                returns=[t for t in range(1,L) if (h+t*k)%L in (k-1,k)]
                assert returns==[period]
                counts=profiles[h]
                assert counts[-1]-counts[-2]==counts[period]-counts[period-1]==label
                reference=[((t+1)*a-1)//m if label else (t+1)*b//n for t in range(period+1)]
                assert list(counts[:period+1])==reference
                arcs+=1
            # Realize an interior Farey slope exactly and reconstruct each local state.
            num,den=a+2*b,m+2*n
            index={v:h for h,v in enumerate(profiles)}
            for intercept in range(0,den,max(1,den//7)):
                residue=intercept
                states=[]
                seq=[(intercept+t*num)//den for t in range(3*L)]
                for t in range(2*L):
                    counts=tuple(x-seq[t] for x in seq[t:t+L])
                    states.append(index[counts]);starts+=1
                for h,g in zip(states,states[1:]):
                    s=(h+k)%L
                    assert g==s or {g,s}=={k-1,k}
                hits=[j for j,h in enumerate(states) if h in (k-1,k)]
                assert hits and hits[0]<L
                assert all(j-i==(m if states[i]==k else n) for i,j in zip(hits,hits[1:]))
            cases+=1
    print(f'Checked {cases} Farey brackets, {arcs} exact return words and {starts} overlapping legal factors.')
if __name__=='__main__':verify()

