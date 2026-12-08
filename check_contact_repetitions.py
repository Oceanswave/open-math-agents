"""Compute minimal forced repetitions among surviving contact words by integer comparisons."""
from adaptive_tangent_hull import rows
from sys import argv
def prune(nodes,n,past):
    mask=(1<<(n-1))-1
    words={j for j in nodes if '00' not in format(j,f'0{n}b') and '111111' not in format(j,f'0{n}b')}
    while True:
        left={e>>1 for e in words}
        new={e for e in words if e&mask in left}
        if new==words:break
        words=new
    for _ in range(past):
        right={e&mask for e in words}
        words={e for e in words if e>>1 in right}
    return words
def best(j,n):
    tops=(-n,0,0,0)
    for b in range(1,n):
        width=n-b
        if width-b<=tops[0]:break
        suffix=j&((1<<width)-1)
        for a in range(b):
            length=width-((((j>>(b-a))&((1<<width)-1))^suffix).bit_length())
            tops=max(tops,(length-b,a,b,length))
    return tops
if __name__=='__main__':
    stop=int(argv[1])
    for n,h,cells in rows(stop):
        if n>=10 and (n in (16,22,28,36,44,56,68,80,100,120,145) or n==stop):
            words=prune(cells,n,7)
            v=min((best(j,n),j) for j in words)
            print(n,'words',len(words),'repeat excess',v[0][0],'example',v[0][1:],flush=True)

