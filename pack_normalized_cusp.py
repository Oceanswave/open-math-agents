"""Build the normalized table reduction and the unconditional proof of its scalar period."""
from pathlib import Path
p=Path(__file__).resolve().parent
client=p.parent/'client'
par='mo-191889.R1.H1.R1.H1.R2.H1.R1.H1.R1.H1.R1.H2.R1'
red=par+'.H2.R2'
def ns(name):
    return 'R_'+name.replace('-','_').replace('.','_')
def header(parent,summary):
    return 'import OMAReductions.'+ns(parent)+'\nimport Mathlib\n/-! '+summary+' Credit: @Oceanswave. -/\n'
prev=(client/'reductions'/(par+'.lean')).read_text()
law=prev.split('def H2 : Prop := ')[1].split('  let W:=')[0]
coefs='let W:=(⟨0,0,0,-4,0⟩:WeierstrassCurve ℚ);let a:=fun n:ℕ=>(W.LFunction n:ℂ)/n;let u:=fun (m n:ℕ)=>a n*((m:ℂ)/(m+1))^n;'
V='let V:=fun (m:ℕ) (j:ZMod b)=>∑\'n,u m n*ZMod.stdAddChar ((n:ZMod b)*j);'
K='((2+w b j.val 0 1 true:ℤ):ℂ)'
src=header(par,'Normalize the reflected cusp identities by the positive untwisted radial period.')
src+='namespace OMA.'+ns(red)+'\nopen Filter Topology\n'
src+='def H1 : Prop := '+coefs+'∃L:ℝ,0<L ∧ Tendsto (fun m=>∑\'n,u m n) atTop (𝓝 (L:ℂ))\n'
src+='def H2 : Prop := '+law+'  '+coefs+'∀ w,law w → ∀ (b:ℕ) (hb:0<b),letI : NeZero b:=⟨hb.ne\'⟩;Squarefree b → b%8=1 → '+V+'∀j:ZMod b,Tendsto (fun m=>(V m j+V m (-j))-'+K+'*(∑\'n,u m n)) atTop (𝓝 0)\n'
src+='''theorem main:H1 → H2 → OMA.'''+ns(par)+'''.H2:=by
  intro h1 h2 w law b pos
  dsimp only
  letI:NeZero b:=⟨pos.ne'⟩
  intro sq res
  obtain ⟨L,Lp,A⟩:=h1
  refine ⟨(L:ℂ)/2,div_ne_zero (by exact_mod_cast Lp.ne') (by norm_num),fun j=>?_⟩
  let K:ℂ:='''+K+'''
  have T:=((h2 w law b pos sq res j).add (A.const_mul K)).div_const 2
  rw [zero_add,show K*(L:ℂ)/2=(L:ℂ)/2*K by ring] at T
  apply T.congr
  intro m
  dsimp only [K]
  ring
end OMA.'''+ns(red)+'\n'
(client/'reductions'/(red+'.lean')).write_text(src)
mods=[]
def add(m):
    if m in mods or m in {'CuspHeckeOrbit','BaseCuspPositive'}:return
    for line in (p/(m+'.lean')).read_text().splitlines():
        if line.startswith('import '):
            for n in line.split()[1:]:
                if (p/(n+'.lean')).is_file():add(n)
    mods.append(m)
add('PositiveCentralPeriod')
add('CentralFrickePeriod')
def body(m):
    lines=[l for l in (p/(m+'.lean')).read_text().splitlines() if not l.startswith(('import ','#print axioms','open private ','local notation'))]
    return '\n'.join(lines).replace('v₀','(IsDiscreteValuationRing.maximalIdeal R)')+'\n'
proof=header(red,'Prove the positive radial normalization from the actual curve coefficients by quarter-theta reflection.')
proof+=''.join(map(body,mods))
proof+='''open PowerfulEuclid.CoefficientGrowth PowerfulEuclid.CoefficientGrowth.GaussianShells Filter Topology
theorem OMA.solution:OMA.'''+ns(red)+'''.H1:=by
  refine ⟨basePeriod,basePeriod_pos,?_⟩
  have H:=(Complex.continuous_ofReal.tendsto _).comp positive_base_radial
  apply H.congr
  intro m
  dsimp only [Function.comp_apply]
  rw [Complex.ofReal_tsum]
  apply tsum_congr
  intro n
  simp [heatCoeff,baseCurve]
'''
(client/'proofs'/(red+'.H1.lean')).write_text(proof)
print(red,len(mods),len(proof.encode()))
