"""Verify the published partial quotients against the Stern–Brocot midpoint exactly."""
from hashlib import sha256
from itertools import groupby
from pathlib import Path
import sys

def multiply(L, R):
    a,b,c,d=L
    e,f,g,h=R
    return a*e+b*g,a*f+b*h,c*e+d*g,c*f+d*h

def product(matrices):
    # Maintain products for successively larger power-of-two blocks.
    stack=[]
    for mat in matrices:
        level=0
        while stack and stack[-1][0]==level:
            _,left=stack.pop()
            mat=multiply(left,mat)
            level+=1
        stack.append((level,mat))
    result=(1,0,0,1)
    for _,right in stack:
        result=multiply(result,right)
    return result

def main(binary_path, coefficient_path):
    binary=binary_path.read_bytes()
    if sha256(binary).hexdigest()!='57b92341fd441b5132865128c99422cf351c7bb55ad2d40626e2255491e48a08':
        raise ValueError('binary prefix checksum differs')
    bits=binary.rstrip(b'\n')
    values=[int(z) for z in coefficient_path.read_bytes().split()]
    if len(values)!=1000252 or min(values)<1:
        raise ValueError('invalid coefficient count or sign')
    def branches():
        for bit,group in groupby(bits):
            length=sum(1 for _ in group)
            yield (1,length,0,1) if bit==48 else (1,0,length,1)
    a,b,c,d=product(branches())
    # Start between 0/1 and 1/1; take their image mediant.
    numerator=c+d
    denominator=a+b+c+d
    e,f,g,h=product((0,1,1,q) for q in values)
    # The remaining tail is 1/2, whose question-mark ordinate is also 1/2.
    if (numerator,denominator)!=(e+2*f,g+2*h):
        raise ValueError('rational midpoint and finite continued fraction differ')
    print(f'Exact Stern–Brocot midpoint agrees with {len(values):,} partial quotients followed by 2.')

if __name__=='__main__':
    folder=Path(__file__).resolve().parent
    main(*(map(Path,sys.argv[1:]) if len(sys.argv)>1 else (folder/'binary-digits.txt',folder/'continued-fraction-prefix.txt')))

