"""Prepare the half-disk discrepancy reduction and the proved finite-reflection identity."""
from pathlib import Path
import re
p=Path(__file__).resolve().parent;c=p.parent/'client'
par='mo-191889.R1.H1.R1.H1.R2.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1'
red=par+'.H1.R1'
def ns(i):return 'R_'+i.replace('-','_').replace('.','_')
def header(i,desc):return 'import OMAReductions.'+ns(i)+'\nimport Mathlib\n/-! '+desc+' Credit: @Oceanswave. -/\n'
prior=(c/'reductions'/(par+'.lean')).read_text()
disk=prior.split('def H1 : Prop := ')[1].split('∀b:ℕ')[0].strip()
D='''let P:=fun (L:ℕ) (r:ZMod L × ZMod L) (N:ℕ)=>
    let T:=(((Icc (-(N:ℤ)) (N:ℤ)) ×ˢ (Icc (-(N:ℤ)) (N:ℤ))).image
      (fun v:ℤ×ℤ=>(⟨v.1,v.2⟩:GaussianInt))).filter (fun z=>z.norm≤(N:ℤ));
    ∑z ∈ T.filter (fun z=>((z.re:ZMod L),(z.im:ZMod L))=r),max z.re 0;'''
W='''let W:=fun (b:ℕ) (r:ZMod (4*b) × ZMod (4*b))=>
    let z:GaussianInt:=⟨(r.1.val:ℤ),(r.2.val:ℤ)⟩;
    if z.re%4=1 ∧ z.im%2=0 then jacobiSym z.norm b else 0;'''
V='let V:=fun (L N:ℕ)=>(2/3:ℝ)*(Real.sqrt N)^3/(L:ℝ)^2;'
g='(fun N:ℕ=>(N:ℝ)^(5/6:ℝ))'
h1='∀L:ℕ,0<L → ∀r:ZMod L × ZMod L,(fun N:ℕ=>(P L r N:ℝ)-V L N) =O[atTop] '+g
h2='∀(b:ℕ) [NeZero (4*b)] (N:ℕ),∑z∈D N,jacobiSym z.norm b*z.re = ∑ r:ZMod (4*b) × ZMod (4*b),W b r*(P (4*b) r N - P (4*b) (-r.1,r.2) N)'
decl='namespace OMA.'+ns(red)+'\nopen Filter Finset Asymptotics\n'
src=header(par,'Deduce cancellation of the signed disk sum from reflected residue-class pairs and a translated half-disk estimate.')+decl
src+='def H1 : Prop := '+D+'\n  '+V+'\n  '+h1+'\ndef H2 : Prop := '+disk+'\n  '+D+'\n  '+W+'\n  '+h2+'\n'
src+='theorem main : H1 → H2 → OMA.'+ns(par)+'.H1 := by\n  intro bound formula b hb _ _\n'
for d in [D,V,W,disk]:src+='  '+d.rstrip(';').replace(';\n  let D','\n  let D')+'\n'
src+='''  change '''+h1+''' at bound
  change '''+h2+''' at formula
  refine ⟨5/6,by norm_num,by norm_num,?_⟩
  change (fun N:ℕ=>∑z∈D N,(jacobiSym z.norm b:ℂ)*(z.re:ℂ)) =O[atTop] _
  have pos:0<4*b:=by omega
  letI : NeZero (4*b):=⟨pos.ne'⟩
  let term:=fun (r:ZMod (4*b) × ZMod (4*b)) (N:ℕ)=>
    (W b r:ℝ)*((P (4*b) r N:ℝ)-(P (4*b) (-r.1,r.2) N:ℝ))
  have each (r:ZMod (4*b) × ZMod (4*b)) : term r =O[atTop] '''+g+''' := by
    have diff: (fun N:ℕ=>(P (4*b) r N:ℝ)-(P (4*b) (-r.1,r.2) N:ℝ)) =O[atTop] _ :=
      ((bound _ pos r).sub (bound _ pos (-r.1,r.2))).congr_left (fun N=>by ring)
    exact diff.const_mul_left _
  have all : (fun N:ℕ=>∑r,term r N) =O[atTop] '''+g+''' :=
    (IsBigO.sum (s:=Finset.univ) (fun r _=>each r)).congr_left (fun N=>by simp only [Finset.sum_apply])
  have complex : (fun N:ℕ=>((∑r,term r N:ℝ):ℂ)) =O[atTop] '''+g+''' := by
    apply isBigO_norm_left.mp
    simpa only [Complex.norm_real,Real.norm_eq_abs] using isBigO_norm_left.mpr all
  apply complex.congr_left
  intro N
  have H:=congrArg (fun a:ℤ=>(a:ℂ)) (formula b N)
  push_cast at H
  simpa [term] using H.symm
end OMA.'''+ns(red)+'\n'
(c/'reductions'/(red+'.lean')).write_text(src)
geo='PowerfulEuclid.CoefficientGrowth.GaussianShells'
def body(m):
    return re.sub(r'^(import .*|#print axioms .*)\n','',(p/(m+'.lean')).read_text(),flags=re.M)
src=header(red,'Decompose the signed disk exactly using the vertical reflection involution and Jacobi congruence.')
src+=body('GaussianNormShells').split('theorem normalized_star')[0]+'end '+geo+'\n'
src+=body('WeightedGaussianDisks').split('theorem real_coefficient')[0]+'end '+geo+'\n'
src+=body('ReflectedGaussianFibers')+body('PeriodicGaussianWeights')
src+='open '+geo+'\ntheorem OMA.solution : OMA.'+ns(red)+'.H2 := by\n  intro b inst N\n  exact weighted_fibers (b:=b) N\n'
(c/'proofs'/(red+'.H2.lean')).write_text(src)
print(red,flush=True)
