from fractions import Fraction
from itertools import product


def apply(word, x, y):
    for i in range(9,-1,-1):
        if word >> i & 1:
            x += y
        else:
            y += x
    return x,y


def check():
    for side in (False, True):
        flat,plain,turn=(31,31,543) if side else (0,992,480)
        for word in range(1024):
            for x,y in [(1,0),(0,1),*product((1,5,26),(1,4,5,26))]:
                u,v=apply(word,x,y)
                major,minor=(u,v) if side else (v,u)
                if 5*major>26*minor:
                    assert word%32==flat and word!=plain
                if word%32==flat and 150*major<781*minor:
                    prev_major,prev_minor=(y,x) if side else (x,y)
                    assert word==plain or (word==turn and 5*prev_major>26*prev_minor)
        for k,period in [(10,plain),(20,(turn<<10)+(480 if side else 543))]:
            assert 0<period<2**k-1
            for s in range(1,9):
                numerator=period*(2**(k*s)-1)//(2**k-1)
                assert numerator*(2**k-1)<=period*2**(k*s)<(numerator+1)*(2**k-1)
    ratio=Fraction(781,150)
    score=ratio/(1+ratio**2)
    assert score==Fraction(117150,632461)
    assert 1160*score**2+352*score<105
    print('Both column rays and 12 interior pairs checked for all 2,048 word orientations. Endpoint score',score)


if __name__=='__main__':
    check()

