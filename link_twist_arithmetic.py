"""Give the verified project leaves distinct Lean names and assemble the finite arithmetic theorem."""
from pathlib import Path
import re,sys
root=Path(__file__).resolve().parent
r='mo-191889.R1.H1.R1.H1.R2'
p=r+'.H2.R1'
g=p+'.H2.R1'
s=g+'.H4.R1'
reductions=(r,p,g,s)
leaves={'Walk':p+'.H1','Inputs':p+'.H4','Composite':p+'.H3','PrimeOne':g+'.H1','PrimeTwo':g+'.H2','PrimeThree':g+'.H3','PrimeFourA':s+'.H1','PrimeFourB':s+'.H2'}
def ns(x):return 'OMA.R_'+x.replace('-','_').replace('.','_')
def module(x):return ns(x).replace('OMA.','OMAReductions/')
def source(id,where):
    f=root/'project-even-tunnell'/(id+'.lean')
    if not f.exists():f=root.parent/'client'/where/(id+'.lean')
    return f.read_text()
def outputs():
    for red in reductions:
        yield module(red),source(red,'reductions')
    for tag,id in leaves.items():
        src=source(id,'proofs')
        assert src.count('theorem OMA.solution')==1
        s1,n=re.subn(r'PowerfulEuclid\.TwistCertificate\d+', 'PowerfulEuclid.LinkedTwist'+tag,src)
        assert n>=3
        yield 'LinkedTwist'+tag,s1.replace('theorem OMA.solution','theorem PowerfulEuclid.VerifiedTwists.'+tag)
    yield 'CompleteTwistArithmetic',''.join('import LinkedTwist'+tag+'\n' for tag in leaves)+f"""
namespace PowerfulEuclid.VerifiedTwists
theorem prime_nonvanishing:{ns(p)}.H2:=
  {ns(g)}.main PrimeOne PrimeTwo PrimeThree ({ns(s)}.main PrimeFourA PrimeFourB)
theorem all_twist_arithmetic:{ns(r)}.H2:=
  {ns(p)}.main Walk prime_nonvanishing Composite Inputs
#print axioms prime_nonvanishing
#print axioms all_twist_arithmetic
end PowerfulEuclid.VerifiedTwists
"""
if __name__=='__main__':
    for name,value in outputs():
        dest=root/(name+'.lean')
        if '--verify' in sys.argv:
            assert dest.read_text()==value,name
        else:
            dest.parent.mkdir(parents=True,exist_ok=True)
            if not dest.exists() or dest.read_text()!=value:dest.write_text(value)
    print('Verified project reductions, eight distinct leaf names and the final arithmetic assembly.')

