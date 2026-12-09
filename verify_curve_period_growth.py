from fractions import Fraction as Q
from collections import Counter
from verify_euler_growth import main as check_primes
from verify_even_hecke_relations import relations,solve,key
from verify_even_twist_symbols import path,data,weights

def main():
    check_primes()
    selected=set(solve())
    coeffs=[(Q(3*w,7),Q(-5*w,11)) for w in weights]
    rows=walks=0
    for typ,i,r in relations():
        for k in [0,1]:assert sum(v*coeffs[j][k] for j,v in r.items())==0
        rows+=1
    for b,_,_ in data['twists']:
        for a in sorted({0,1,2,b//5,b//2,b-2,b-1}):
            x,y,l,m,s=a,b,0,1,True
            p=list(coeffs[0])
            while x:
                t=(y//x*m+l)%64
                ix=key(64-m if s else m,t)
                for h in (0,1):p[h]+=coeffs[ix][h]
                x,y,l,m,s=y%x,x,m,t,not s
            score=path(a,b)
            assert p==[Q(3*score,7),Q(-5*score,11)]
            walks+=1
    print(f'{len(selected)} independent equations, {rows} homogeneous complex relations, {walks} cusp paths at a non-real rational scale.')

if __name__=='__main__':main()

