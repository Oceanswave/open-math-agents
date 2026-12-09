"""Find certified angular boxes; retain a finite explicit exception set at fixed precision."""
from fractions import Fraction as Q
from itertools import product
from pathlib import Path
from generate_full_history_cover import arm
import json,sys

def cover(c,limit,probes):
    entries=[]
    for t in range(1,9):
        for p,s in product((False,True),repeat=2):
            accepted=[];unresolved=[]
            def tree(a,b,d):
                proof=arm(c,t,p,s,a,b,probes)
                if proof:
                    accepted.append((a,b))
                    return '(.done '+proof+')'
                if d==limit:
                    unresolved.append((a,b))
                    return '.keep'
                m=(a+b)/2
                return '(.split '+tree(a,m,d+1)+' '+tree(m,b,d+1)+')'
            tr=tree(Q(0),Q(1),0)
            bands=[]
            for a,b in unresolved:
                if bands and bands[-1][1]==a:bands[-1]=(bands[-1][0],b)
                else:bands.append((a,b))
            entries.append((t,p,s,tr,bands,len(accepted)))
            if bands:print(t,p,s,len(accepted),len(unresolved),[(str(a),str(b)) for a,b in bands][:25],flush=True)
    return entries

if __name__=='__main__':
    c=Q(sys.argv[1]);limit=int(sys.argv[2]);probes=int(sys.argv[3])
    entries=cover(c,limit,probes)
    report=[{'age':t,'opposite':p,'future':s,'witness':w,'bands':[(str(a),str(b)) for a,b in B],'certified':N} for t,p,s,w,B,N in entries]
    Path(sys.argv[4]).write_text(json.dumps(report)+'\n')
    print('boxes',sum(e[-1] for e in entries),'bands',sum(len(e[-2]) for e in entries))
