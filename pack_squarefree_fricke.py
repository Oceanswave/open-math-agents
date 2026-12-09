"""Give the actual central series used by the split-modulus rank implication."""
from pathlib import Path
p=Path(__file__).resolve().parent
client=p.parent/'client'
parent='mo-191889.R1.H1.R1.H1.R2.H1.R1.H1.R1.H1.R1.H1.R1'
red=parent+'.H2.R2'
def ns(s):return 'R_'+s.replace('-','_').replace('.','_')
def header(par,desc):return 'import OMAReductions.'+ns(par)+'\nimport Mathlib\n/-! '+desc+' Credit: @Oceanswave. -/\n'
def body(m):
    lines=[l for l in (p/(m+'.lean')).read_text().splitlines() if not l.startswith(('import ','#print axioms','open private ','local notation'))]
    return '\n'.join(lines).replace('v₀','(IsDiscreteValuationRing.maximalIdeal R)')+'\n'
src=header(parent,'Identify the central value of each squarefree quadratic twist of residue one modulo eight with an absolutely convergent series before the rank implication.')
src+='namespace OMA.'+ns(red)+'\nopen Filter Topology Finset\n'
pre='let W:=(⟨0,0,0,-4,0⟩:WeierstrassCurve ℚ);let a:=fun (b n:ℕ)=>(jacobiSym (n:ℤ) b:ℂ)*((W.LFunction n:ℂ)/n);\n'
curve='let E:=fun b:ℕ=>(⟨0,0,0,-(2*(b:ℚ))^2,0⟩:WeierstrassCurve ℚ);\n'
base='∀b:ℕ,0<b → Squarefree b → b%8=1 → '
split='(∃h:ZMod b,h^2= -1)'
exp='2*∑\'n:ℕ,a b n*(Real.exp (-(Real.pi/(4*b))*(n:ℝ)):ℝ)'
ord='Tendsto (fun k=>∑n∈range k,a b n) atTop (𝓝 L)'
rank='∀P:(E b).toAffine.Point,IsOfFinAddOrder P'
src+='def H1 : Prop := '+pre+base+'∀L:ℂ,'+ord+' → L='+exp+'\n'
src+='def H2 : Prop := '+pre+curve+base+'('+exp+')≠0 → '+rank+'\n'
src+='theorem main:H1 → H2 → OMA.'+ns(parent)+'.H2:=by\n  intro ident good b bp sq mod L ne ordinary\n  exact good b bp sq mod ((ident b bp sq mod L ordinary) ▸ ne)\nend OMA.'+ns(red)+'\n'
(client/'reductions'/(red+'.lean')).write_text(src)
basefile='mo-191889.R1.H1.R1.H1.R2.H1.R1.H1.R1.H1.R1.H2.R1.H2.R2.H2.R1.H1'
baseproof=(client/'proofs'/(basefile+'.lean')).read_text()
start=baseproof.index('namespace ')
baseproof=baseproof[start:].rsplit('\nopen PowerfulEuclid.CoefficientGrowth PowerfulEuclid.CoefficientGrowth.GaussianShells Filter Topology',1)[0]+'\n'
s=header(red,'Prove the ordinary central value formula by Abel convergence, Poisson summation and quadratic Fourier duality.')+baseproof
s+=body('PrimitiveJacobiTwists')
s+=body('JacobiFourierPeriods').split('theorem twistGauss_ne_zero',1)[0]+'end PowerfulEuclid.TwistSymbols\n'
s+=body('ReflectedTwistLimits').split('theorem plus_weighted',1)[0]
# Only the two character-reflection lemmas from this module enter the proof.
s=s.split('noncomputable def plusPart',1)[0] if 'noncomputable def plusPart' in s else s
s+='end PowerfulEuclid.TwistSymbols\n'
for mod in ['BinaryJacobiFourier','CosetHeatDuality','QuarterResidueTransform','TwistResiduePhases','ReflectedTwistHeat','SplitTwistFricke','AcceleratedTwistPeriod','OrdinaryFrickeValue']:
    s+=body(mod).replace(' PowerfulEuclid.RadialLimits','').replace('private def X (','def X (').replace('private def Y (','def Y (').replace('private noncomputable def twistPair (','noncomputable def twistPair (').replace('private theorem pair_sum ','theorem pair_sum ')
for mod in ['ProjectiveNormBalance','ProjectiveNormFourier','PrimeNormEigenvalue','CoprimeNormFourier','SquarefreeNormEigenvalue','SquarefreeTwistPeriods']:
    s+=body(mod).replace(' PowerfulEuclid.RadialLimits','').replace('private ','')
s+=body('SquarefreeCentralCuts').split('open Real')[0].replace(' PowerfulEuclid.RadialLimits','')+'end PowerfulEuclid.CoefficientGrowth.GaussianShells\n'
s+='''open PowerfulEuclid.CoefficientGrowth PowerfulEuclid.CoefficientGrowth.GaussianShells Filter Topology
theorem OMA.solution : OMA.'''+ns(red)+'''.H1:=by
  intro b bp sq res L ord
  letI:NeZero b:=⟨bp.ne'⟩
  exact squarefree_ordinary_to_fricke (k:=b/4) (by omega) sq ord
'''
(client/'proofs'/(red+'.H1.lean')).write_text(s)
print(red,len(s.encode()))
