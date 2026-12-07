"""Choose two primitive conic points with prescribed opposite polar at one prime."""
from prime_conic_charts import *
from sympy import factorint

def valuation(n,q):
    assert n
    v=0
    while n%q==0:v+=1;n//=q
    return v

def rotate(b,P,Q,pt,q,other):
    s,t,w=pt
    assert t!=0 and w!=0
    Z=P*s-Q*t
    e=min(valuation(w,q),valuation(Z,q)) if Z else valuation(w,q)
    Z0=Z//q**e;W0=w//q**e
    assert W0%q and Z0%q
    root=(-Z0*pow(W0,-1,q))%q
    assert (root**2-P)%q==0
    L=4+2*valuation(t,q)
    modulus=q
    for _ in range(1,L):
        root+=modulus*((-(root*root-P)//modulus)*pow(2*root,-1,q)%q)
        modulus*=q
    root+=modulus*((-root)*pow(modulus,-1,other)%other)
    norm=root**2-P
    assert norm and norm%modulus==0 and norm%other
    Zp=Z*(root**2+P)+2*P*w*root
    wp=w*(root**2+P)+2*Z*root
    tp=t*norm
    s,t,w=primitive(Zp+Q*tp,P*tp,P*wp)
    assert w%q and gcd(s,t)==1 and P*(s*s-t*t)-2*Q*s*t==w*w
    return s,t,w

def points(b,P,Q,p,q):
    h=isqrt(P)
    if h*h==P:
        out=[]
        for u in [1,p**3]:
            v=b**3//u
            out.append(primitive(h*(u+v+2*Q),2*P,h*(u-v)))
        return out
    sol=diop_ternary_quadratic(P*x*x-2*Q*x*y-P*y*y-z*z)
    if sol[0] is None:return None
    pt=primitive(*map(int,sol))
    for r,o in [(p,q),(q,p)]:
        if pt[2]%r==0:pt=rotate(b,P,Q,pt,r,o)
    second=rotate(b,P,Q,pt,p,q)
    def polar(q,pt):
        s,t,w=pt
        return (P*s-Q*t)*pow(w,-1,q)%q,(-Q*s-P*t)*pow(w,-1,q)%q
    assert polar(q,pt)==polar(q,second)
    assert polar(p,pt)==tuple((-v)%p for v in polar(p,second))
    return [pt,second]

@cache
def orbits(b):
    return sorted({tuple(sorted([abs(a*(a*a-3*c*c)),abs(c*(3*a*a-c*c))])) for a in range(1,isqrt(b)+1) for c in [isqrt(b-a*a)] if c*c+a*a==b and c})
def composite(b):
    p,q=sorted(factorint(b))
    assert p*q==b
    out=[]
    for A,B in orbits(b):
        obstruction=next(((P,Q,r) for P,Q in [(A,B),(B,A)] for r in [p,q] if pow(P,(r-1)//2,r)==r-1),None)
        if obstruction:out.append(('bad',obstruction));continue
        choices=[]
        for P,Q in [(A,B),(B,A)]:
            try:pts=points(b,P,Q,p,q)
            except (AssertionError,TypeError,ValueError,ZeroDivisionError):continue
            if pts:
                shapes=[make(b,P,Q,*pt) for pt in pts]
                choices.append(shapes)
        assert choices,('missing',b,A,B)
        out.append(('charts',min(choices,key=lambda group:sum((2*c[-2]+1)*(c[-1]+1) for c in group))))
    return out

def table(b,suffix,h):
    tag=str(b)+'a'+str(suffix);V=h[-1];vals=','.join(map(str,h))
    cells=(2*h[-2]+1)*(V+1)
    # For the smallest rectangles testing the primitive survivors directly is faster.
    return f'''private def curve{tag} : Chart := ⟨{vals}⟩
private def box{tag} := curve{tag}.asBox
private theorem pass{tag} : window curve{tag} box{tag} qs29 0 {V+1}=true := by decide +kernel
private theorem no{tag} {{u v:ℤ}} : ¬ Parameters curve{tag} u v := by
  apply misses (b:=box{tag}) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤{V} at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass{tag}
'''

def emit(b):
    factors=sorted(factorint(b))
    n=0;s='';shapes=[]
    if len(factors)==1:
        s+=table(b,0,chart(b))
        name=f'shape{b}o0';shapes=[name]
        s+=f'private def {name} : Shape {b}:=primeShape curve{b}a0 (by\n  constructor\n  · change Nat.Prime {b};norm_num\n  · decide +kernel) no{b}a0\n'
    else:
        p,q=factors;idx=0
        for kind,args in composite(b):
            name=f'shape{b}o{idx}';shapes.append(name);idx+=1
            if kind=='bad':
                P,Q,r=args
                s+=f'private def {name} : Shape {b}:=badShape {b} {r} {P} {Q} (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)\n'
            else:
                for h in args:s+=table(b,n,h);n+=1
                left=str(b)+'a'+str(n-2);right=str(b)+'a'+str(n-1)
                s+=f'private def {name} : Shape {b}:=doubleShape curve{left} curve{right} {p} {q} (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) no{left} no{right}\n'
    s+=f'theorem viaConic{b} : PowerfulEuclid.Cube.Primitive.SquareGoal {b}:=squareGoal (by decide +kernel) (clearNorm {b} {factors[0]} (by norm_num) (by decide) (by decide) ['+','.join(shapes)+'] (by decide +kernel))\n'
    return s
if __name__=='__main__':
    import sys
    for v in sys.argv[1:]:
        q=int(v);body=emit(q)
        name=f'MixedConic{q}'
        (pdir/(name+'.lean')).write_text('import WiderConicSearch\nnamespace PrimeQuartic191889.AllSmall\nset_option maxHeartbeats 0\nset_option maxRecDepth 100000\n'+body+f'#print axioms viaConic{q}\nend PrimeQuartic191889.AllSmall\n')
        print(q,len(body),flush=True)

