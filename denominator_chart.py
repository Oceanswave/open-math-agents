"""Exact one-pass tree for the expanded diagonal interval and its denominator floor."""
from pathlib import Path
import json,sys
def track(depth):
    nodes=[(0,1,1,1,0)]
    last_fail=None;largest=0;minimum_margin=None;at_maxdepth=None
    M=1;samples=[]
    for n in range(1,depth+1):
        M*=2
        nxt=[]
        for a,b,c,d,i in nodes:
            for aa,bb,cc,dd,j in ((a,b,a+c,b+d,2*i),(a+c,b+d,c,d,2*i+1)):
                if 27549*M>65536*(j+2) or 65536*j>27550*M+65536:continue
                if aa*M>(j+2)*bb or j*dd>M*cc+dd:continue
                nxt.append((aa,bb,cc,dd,j))
        nodes=nxt
        if not nodes:raise ValueError('all cells lost')
        if n%2:continue
        e=n//2;floor=min(min(t[1],t[3]) for t in nodes)
        margin=floor.bit_length()-1-(e+1)
        if margin<0:last_fail=e
        if e>=64:minimum_margin=margin if minimum_margin is None else min(margin,minimum_margin)
        largest=max(largest,len(nodes))
        if e&(e-1)==0 or n==depth:samples.append([e,len(nodes),floor.bit_length()-1,margin])
    print(json.dumps({'through_exponent':depth//2,'last_failing_exponent':last_fail,'largest_even_layer':largest,'minimum_binary_margin_from_64':minimum_margin,'samples':samples},indent=2))
if __name__=='__main__':track(int(sys.argv[1]))

