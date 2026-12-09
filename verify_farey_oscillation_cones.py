"""Prove each finite Farey path leaves a prescribed area band, for all positive initial pairs."""
from collections import Counter
def certify(p,q,level,depth):
    tally=Counter()
    def below(a,b):return all(q*x<=p*y for x,y in zip(a,b))
    def walk(a,b,c,d,history,n):
        tally[n]+=1
        v=(a*c,a*d+b*c,b*d)
        if any(below(v,w) or below(w,v) for w in history):return True
        if n==depth:return False
        h=[(2*x,2*y,2*z) for x,y,z in [v,*history]]
        return walk(a,b,a+c,b+d,h,n+1) and walk(a+c,b+d,c,d,h,n+1)
    def cone(a,b,c,d,n):
        if n==0:return [walk(a,b,c,d,[],0)]
        return cone(a,a+b,c,c+d,n-1)+cone(a+b,b,c+d,d,n-1)
    results=cone(1,0,0,1,level)
    return all(results),len(results)-sum(results),sum(tally.values()),max(tally)
if __name__=='__main__':
    for v in [(1,3,4,25),(3,10,5,32),(7,25,6,40),(27,100,2,34)]:
        print(*v,*certify(*v),flush=True)
