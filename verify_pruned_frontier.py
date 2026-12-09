"""Compare clipped index scans, closed-cell enumeration, and pruning from the actual parent."""
from fractions import Fraction as Q
from verify_arithmetic_split import cell
from verify_row_sweeps import row,near,LazyRow
from verify_relative_overlap import keep

def children(s):
    a,b,c,d,i,M=s
    return (a,b,a+c,b+d,2*i,2*M),(a+c,b+d,c,d,2*i+1,2*M)

def local(s,k,L,U):
    if not keep(*s,L,U):return False
    if not k:return True
    return any(local(v,k-1,L,U) for v in children(s))

def clipped(V,h,L,U):
    M=1<<h
    start=max(0,-((-L.numerator*M)//L.denominator)-1)
    stop=min(M,U.numerator*M//U.denominator+1)
    return any(max(L,Q(j,M),V[j])<=min(U,Q(j+1,M),V[j+1]) for j in range(start,stop))

def main():
    comparisons=0;intervals=0;singletons=0
    for n in range(7):
        for i in range(1<<n):
            M=1<<n;a,b,c,d=cell(n,i);s=(a,b,c,d,i,M)
            L=max(Q(i,M),Q(a,b));U=min(Q(i+1,M),Q(c,d))
            if U<L:continue
            # Test singleton contacts, reversed intervals and interiors.
            points=sorted({L,U,(L+U)/2,(3*L+U)/4,(L+3*U)/4})
            for k in range(5):
                h=n+k;V=row(h)
                for lo in points:
                    for hi in points:
                        expected=not (near(V,hi,lo,True) or near(V,lo,hi,False))
                        assert expected==clipped(V,h,lo,hi)==local(s,k,lo,hi)
                        comparisons+=1;singletons+=lo==hi
                intervals+=1
    first=[]
    for n,i in [(5,13),(9,215),(10,430),(14,6887),(16,27549)]:
        M=1<<n;a,b,c,d=cell(n,i);s=(a,b,c,d,i,M)
        L=max(Q(5,12),Q(i,M),Q(a,b));U=min(Q(3,7),Q(i+1,M),Q(c,d));z=Q(2*i+1,2*M)
        for k in range(12):
            h=n+k;V=LazyRow(h)
            sides=[(L,z),(z,U)]
            yes=any(not local(s,k,x,y) for x,y in sides)
            assert yes==any(not clipped(V,h,x,y) for x,y in sides)
            if yes:first.append(k);break
        else:raise AssertionError((n,i))
    assert first==[5,2,2,2,2],first
    print(f'{comparisons} localized interval comparisons in {intervals} parent/depth cases, {singletons} singleton queries; first refinements {first}.')

if __name__=='__main__':main()

