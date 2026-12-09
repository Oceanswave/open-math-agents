"""Certify finite rational steep endpoints by exact interval comparisons."""
from fractions import Fraction as Q
from hashlib import sha256
def run(N=4096):
    a,b,c,d,j,M=520,1237,293,697,27549,65536
    probes=[]
    for k in range(N+65):
        assert b*c-a*d==1 and j*b<=M*a and M*c<=(j+1)*d
        if k<N:probes.append((a,b,c,d,j,M))
        L=2*M*(a+c)<=(2*j+1)*(b+d)
        if L:c,d=a+c,b+d
        else:a,b=a+c,b+d
        j=2*j+int(not L);M*=2
    # The final dyadic cell encloses the canonical point. A linear inequality
    # valid at both ends holds for every possible fixed point in this bracket.
    low=j;hi=j+1;mask=[]
    for a,b,c,d,i,m in probes:
        def check(p,q,h):
            u=p*M;v=h*M
            return all(10*q*abs(v-z*m)>37*m*abs(u-z*q) for z in (low,hi)) and (v<=low*m or hi*m<=v)
        code=int(check(a,b,i))+2*int(check(c,d,i+1))
        mask.append(code)
    assert all(any(mask[k:k+35]) for k in range(N-34))
    print('levels',N,'consecutive windows',N-34)
    print('left only, right only, both, neither',*(mask.count(i) for i in (1,2,3,0)))
    print('endpoint mask digest',sha256(bytes(mask)).hexdigest())
if __name__=='__main__':run()
