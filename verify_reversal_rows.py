"""Check the exact vertex signs and interlacing of the first seventeen complete Farey meshes."""
from itertools import pairwise


def verify():
    row=[(0,1),(1,1)]
    total=window=0
    for n in range(17):
        M=1<<n
        assert len(row)==M+1
        previous=False
        for i,(a,b) in enumerate(row):
            if 5*b<12*a and 7*a<3*b:
                signed=i*b-M*a
                assert signed!=0
                if signed>0:
                    previous=True
                else:
                    assert not previous
                window+=1
        new=[]
        for j,((a,b),(c,d)) in enumerate(pairwise(row)):
            assert b*c-a*d==1
            left=j*b-M*a
            right=(j+1)*d-M*c
            mid=(2*j+1)*(b+d)-2*M*(a+c)
            assert mid==2*(left+right)+b-d
            assert d*left-b*right==M-b*d
            new.extend(((a,b),(a+c,b+d)))
            total+=1
        row=new+[row[-1]]
    assert total==131071
    print(f"{total:,} Farey edges; {window:,} strict interior vertex tests; no reversed pair through depth 16.")


if __name__=='__main__':
    verify()

