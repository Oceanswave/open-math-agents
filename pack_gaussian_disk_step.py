"""Package the exact weighted-disk formula and the disk cancellation reduction."""
from pathlib import Path
p=Path(__file__).resolve().parent;c=p.parent/'client'
parent='mo-191889.R1.H1.R1.H1.R2.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1'
child=parent+'.H1.R1'
def ns(s):return 'R_'+s.replace('-','_').replace('.','_')
def header(id,desc):return f'import OMAReductions.{ns(id)}\nimport Mathlib\n/-! {desc} Credit: @Oceanswave. -/\n'
old=(c/'reductions'/(parent+'.lean')).read_text()
arith=old.split('def H1 : Prop := ')[1].split('∀b:ℕ')[0]
S="""let S:=fun n:ℕ=>
    ((((Icc (-(n:ℤ)) (n:ℤ)) ×ˢ (Icc (-(n:ℤ)) (n:ℤ))).image
      (fun v:ℤ×ℤ=>(⟨v.1,v.2⟩:GaussianInt))).filter (fun z=>z.norm=(n:ℤ) ∧ (z.re%4=1 ∧ z.im%2=0)));
  let D:=fun N:ℕ=>(range (N+1)).biUnion S;
  """
disk='∑z∈D n,(jacobiSym z.norm b:ℂ)*(z.re:ℂ)'
src=header(parent,'Reduce the central coefficient estimate to cancellation over explicitly normalized Gaussian lattice points.')
src+='namespace OMA.'+ns(child)+'\nopen Filter Finset Asymptotics\n'
src+='def H1 : Prop := '+S+'∀b:ℕ,0<b → Squarefree b → b%8=1 → ∃r:ℝ,0≤r ∧ r<1 ∧\n    (fun n:ℕ=>'+disk+') =O[atTop] (fun n:ℕ=>(n:ℝ)^r)\n'
src+='def H2 : Prop := '+arith+S+'∀b n:ℕ,(∑k∈Icc 0 n,(jacobiSym (k:ℤ) b:ℂ)*(A k:ℂ))='+disk+'\n'
src+='theorem main:H1 → H2 → OMA.'+ns(parent)+'.H1:=by\n  intro bound formula b pos sq ar\n  obtain ⟨r,hr,lt,G⟩:=bound b pos sq ar\n  refine ⟨r,hr,lt,?_⟩\n  exact G.congr_left (fun n=>(formula b n).symm)\nend OMA.'+ns(child)+'\n'
(c/'reductions'/(child+'.lean')).write_text(src)
modules=[]
def add(m):
 if m in modules:return
 for line in (p/(m+'.lean')).read_text().splitlines():
  if line.startswith('import '):
   for n in line.split()[1:]:
    if (p/(n+'.lean')).is_file():add(n)
 modules.append(m)
add('WeightedGaussianDisks')
def body(m):
 lines=[l for l in (p/(m+'.lean')).read_text().splitlines() if not l.startswith(('import ','#print axioms','open private ','local notation'))]
 return '\n'.join(lines).replace('v₀','(IsDiscreteValuationRing.maximalIdeal R)')+'\n'
src=header(child,'Identify every twisted partial sum with a weighted Gaussian disk using normalized prime factors and the elliptic point counts.')+''.join(map(body,modules))
src+='''open PowerfulEuclid.CoefficientGrowth PowerfulEuclid.CoefficientGrowth.GaussianShells Finset
theorem OMA.solution:OMA.'''+ns(child)+'''.H2:=by
  intro b n
  change (∑k∈Icc 0 n,(jacobiSym (k:ℤ) b:ℂ)*(arithmeticCoeff k:ℂ))=∑z∈disk n,(jacobiSym z.norm b:ℂ)*(z.re:ℂ)
  have E:=weighted_disk (fun k=>jacobiSym (k:ℤ) b) n
  have F:=congrArg (fun a:ℤ=>(a:ℂ)) E
  push_cast at F
  simp only [Nat.range_succ_eq_Icc_zero,arithmetic_correct,Int.toNat_of_nonneg (GaussianInt.norm_nonneg _)] at F
  exact F
'''
(c/'proofs'/(child+'.H2.lean')).write_text(src)
print(child,len(modules),len(src.encode()),flush=True)
