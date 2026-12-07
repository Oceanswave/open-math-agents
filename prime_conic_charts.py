"""Generate exact reduced conic charts for prime squarefree parts."""
from pathlib import Path
from math import isqrt,gcd
from functools import cache
from sympy import isprime
from sympy.abc import x,y,z
from sympy.solvers.diophantine.diophantine import diop_ternary_quadratic

pdir=Path(__file__).resolve().parent
CAP=3088257489493360278725196965477359217

def primitive(s,t,w):
    g=gcd(gcd(s,t),w)
    assert g
    return s//g,t//g,w//g

def base_point(p,P,Q):
    sol=diop_ternary_quadratic(P*x*x-2*Q*x*y-P*y*y-z*z)
    if sol[0] is None:return None
    s,t,w=primitive(*map(int,sol))
    assert P*(s*s-t*t)-2*Q*s*t==w*w
    if w%p==0:
        # On the singular reduction both w and Ps-Qt are divisible by p.
        # Dividing by p gives a point of norm p*t² in Q(sqrt(P)).
        # Cubing yields norm p³*t⁶ with unit sqrt(P)-coordinate at p.
        assert (P*s-Q*t)%p==0 and t%p and P%p
        Z=(P*s-Q*t)//p;W=w//p
        assert Z*Z-P*W*W==p*t*t and W%p
        Z3=Z*(Z*Z+3*P*W*W);W3=W*(3*Z*Z+P*W*W)
        s,t,w=primitive(Z3+Q*t**3,P*t**3,P*W3)
    assert w%p and gcd(s,t)==1 and P*(s*s-t*t)-2*Q*s*t==w*w
    return s,t,w

def bezout(a,b):
    d,e=abs(a),abs(b);u,v,U,V=1,0,0,1
    while e:
        q,r=divmod(d,e);d,e=e,r;u,U=U,u-q*U;v,V=V,v-q*V
    assert d==1
    return u if a>=0 else -u,v if b>=0 else -v

def make(p,P,Q,s,t,w):
    c,ma=bezout(s,t);a=-ma
    A=P*s-Q*t;C=-Q*s-P*t;g=A*a+C*c
    def L(v):return g*v[0]-w*v[1]
    def dot(l,r):return L(l)*L(r)+p**3*l[0]*r[0]
    v1,v2=(1,0),(0,1)
    while True:
        if dot(v1,v1)>dot(v2,v2):v1,v2=v2,v1
        den=dot(v1,v1);num=dot(v1,v2)
        if 2*abs(num)<=den:break
        n=(2*num+den)//(2*den)
        v2=(v2[0]-n*v1[0],v2[1]-n*v1[1])
    det=v1[0]*v2[1]-v1[1]*v2[0];assert abs(det)==1
    delta=L(v1)*v2[0]-L(v2)*v1[0]
    R=isqrt(isqrt((CAP-1)//p**3));limit=(abs(A)+abs(C))*2*R
    U=isqrt(dot(v2,v2)*limit//(delta**2*p**3));V=isqrt(dot(v1,v1)*limit//(delta**2*p**3))
    return [p,P,Q,s,t,w,a,c,*v1,*v2,R,U,V]

@cache
def chart(p):
    assert isprime(p) and p%8==1
    a,b=next((a,isqrt(p-a*a)) for a in range(1,isqrt(p)+1) if isqrt(p-a*a)**2==p-a*a)
    A,B=abs(a*(a*a-3*b*b)),abs(b*(3*a*a-b*b))
    options=[]
    for P,Q in [(A,B),(B,A)]:
        try:st=base_point(p,P,Q)
        except (TypeError,ValueError,ZeroDivisionError,AssertionError) as e:
            continue
        if st:options.append(make(p,P,Q,*st))
    assert options,('uncovered conic',p)
    return min(options,key=lambda h:(2*h[-2]+1)*(h[-1]+1))

def write(p):
    h=chart(p);U,V=h[-2:]
    name='ConicValue'+str(p);values=','.join(map(str,h))
    s=f'''import WiderConicSearch
namespace PrimeQuartic191889.AllSmall
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def curve : Chart := ⟨{values}⟩
private def box := curve.asBox
private theorem accepted : window curve box qs29 0 {V+1}=true := by decide +kernel
private theorem no {{u v:ℤ}} : ¬ Parameters curve u v := by
  apply misses (b:=box) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤{V} at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq accepted
private def shape : Shape {p} := primeShape curve (by
  constructor
  · change Nat.Prime {p};norm_num
  · decide +kernel) no
theorem conicValue{p} : PowerfulEuclid.Cube.Primitive.SquareGoal {p}:=by
  apply squareGoal (by decide +kernel)
  exact clearNorm {p} {p} (by norm_num) (by decide) (by decide) [shape] (by decide +kernel)
#print axioms conicValue{p}
end PrimeQuartic191889.AllSmall
'''
    (pdir/(name+'.lean')).write_text(s);return name,U,V
if __name__=='__main__':
    import sys
    for q in map(int,sys.argv[1:]):print(write(q),flush=True)

