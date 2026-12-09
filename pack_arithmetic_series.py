"""Use finite residue-field counts and integer recurrences in the central sum."""
from pathlib import Path
p=Path(__file__).resolve().parent
c=p.parent/'client'
parent='mo-191889.R1.H1.R1.H1.R2.H1.R1.H1.R1.H1.R1.H1.R1'
child=parent+'.H1.R1'
def namespace(s):return 'R_'+s.replace('-','_').replace('.','_')
def header(parent):
    return 'import OMAReductions.'+namespace(parent)+'\nimport Mathlib\n/-! Reduce ordinary quadratic twist convergence to coefficients obtained by counting points modulo primes and applying integral Euler recurrences. Credit: @Oceanswave. -/\n'
arithmetic="""let T:=fun p:ℕ=>if hp:p.Prime then
    letI : Fact p.Prime:=⟨hp⟩
    (p:ℤ)-((Finset.univ:Finset (ZMod p×ZMod p)).filter (fun z=>z.2^2=z.1^3-4*z.1)).card else 0;
  let V:=fun p e:ℕ=>if p=2 then (if e=0 then (1:ℤ) else 0) else
    (Nat.rec (motive:=fun _=>ℤ×ℤ) ((1:ℤ),T p) (fun _ v=>(v.2,T p*v.2-p*v.1)) e).1;
  let A:=fun n:ℕ=>if n=0 then (0:ℤ) else n.factorization.prod V;
  """
W='(⟨0,0,0,-4,0⟩:WeierstrassCurve ℚ)'
h1=arithmetic+'∀b:ℕ,0<b → Squarefree b → b%8=1 → ∃L:ℂ,Filter.Tendsto (fun k=>∑n∈Finset.range k,(jacobiSym (n:ℤ) b:ℂ)*((A n:ℂ)/n)) Filter.atTop (nhds L)'
h2=arithmetic+'∀n:ℕ,'+W+'.LFunction n=A n'
s=header(parent)+'namespace OMA.'+namespace(child)+'\ndef H1 : Prop := '+h1+'\ndef H2 : Prop := '+h2+'\ntheorem main:H1 → H2 → OMA.'+namespace(parent)+'.H1:=by\n'
s+='  intro conv coefficient b pos sq res\n  obtain ⟨L,limit⟩:=conv b pos sq res\n  refine ⟨L,limit.congr (fun k=>Finset.sum_congr rfl (fun n _=>?_))⟩\n  dsimp only\n  rw [coefficient n]\nend OMA.'+namespace(child)+'\n'
(c/'reductions'/(child+'.lean')).write_text(s)
modules='EllipticCoefficientGrowth QuadraticEulerBounds LocalEllipticEulerBounds PrimeIndexedEulerProduct RationalCurveEulerGrowth OddGoodCurveModels OddAffineTraces IntegralScaleChange IntegralShortCurveChange OddMinimalReduction AffineChangeCardinality OddPrimeCurveCoefficients InertPrimeTwists TwoSquareCoefficientSupport TwoAdicInvariantObstruction EvenCurveCoefficients ArithmeticCurveCoefficients'.split()
def body(name):return '\n'.join(l for l in (p/(name+'.lean')).read_text().splitlines() if not l.startswith(('import ','#print axioms','local notation')))+'\n'
src=header(child)+''.join(map(body,modules)).replace('v₀','(IsDiscreteValuationRing.maximalIdeal R)')+'theorem OMA.solution:OMA.'+namespace(child)+'.H2:=PowerfulEuclid.CoefficientGrowth.arithmetic_correct\n'
(c/'proofs'/(child+'.H2.lean')).write_text(src)
print(child)
