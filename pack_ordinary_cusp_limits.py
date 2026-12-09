"""Separate ordinary cusp convergence, period normalization, and the full Abel limit."""
from pathlib import Path
p=Path(__file__).resolve().parent
c=p.parent/'client'
par='mo-191889.R1.H1.R1.H1.R2.H1.R1.H1.R1.H1.R1.H2.R1'
red=par+'.H2.R1'
def ns(s):return 'R_'+s.replace('-','_').replace('.','_')
def header(parent,msg):return 'import OMAReductions.'+ns(parent)+'\nimport Mathlib\n/-! '+msg+' Credit: @Oceanswave. -/\n'
prev=(c/'reductions'/(par+'.lean')).read_text()
law=prev.split('def H2 : Prop := ')[1].split('  let W:=')[0]
wa='let W:=(⟨0,0,0,-4,0⟩:WeierstrassCurve ℚ);let a:=fun n:ℕ=>(W.LFunction n:ℂ)/n;'
S='let S:=fun (j:ZMod b) (N:ℕ)=>∑n∈Finset.range N,a n*ZMod.stdAddChar ((n:ZMod b)*j);'
src=header(par,'Identify reflected full Abel limits using the ordinary additive periods and isolate their normalization.')+'namespace OMA.'+ns(red)+'\nopen Filter Finset Topology\n'
src+='def H1 : Prop := '+wa+'\n  ∀(b:ℕ) [NeZero b],'+S+'∀j:ZMod b,∃L:ℂ,Tendsto (S j) atTop (𝓝 L)\n'
src+='def H2 : Prop := '+law+'  '+wa+'\n  ∀w,law w → ∀ (b:ℕ) (hb:0<b),letI : NeZero b:=⟨hb.ne\'⟩;Squarefree b → b%8=1 → '+S+'\n    ∃s:ℂ,s≠0 ∧ ∀j:ZMod b,(limUnder atTop (S j)+limUnder atTop (S (-j)))/2=s*((2+w b j.val 0 1 true:ℤ):ℂ)\n'
src+='''def H3 : Prop := ∀(u:ℕ→ℂ) (L:ℂ),Tendsto (fun N:ℕ=>∑n∈range N,u n) atTop (𝓝 L) →
  Tendsto (fun m:ℕ=>∑'n,u n*((m:ℂ)/(m+1))^n) atTop (𝓝 L)
theorem main:H1 → H2 → H3 → OMA.'''+ns(par)+'''.H2 := by
  intro ordinary values abel w law b pos
  dsimp only
  letI:NeZero b:=⟨pos.ne'⟩
  intro sq res
  obtain ⟨s,nz,table⟩:=values w law b pos sq res
  refine ⟨s,nz,fun j=>?_⟩
  let W:=(⟨0,0,0,-4,0⟩:WeierstrassCurve ℚ)
  let a:=fun n:ℕ=>(W.LFunction n:ℂ)/n
  let u:=fun (j:ZMod b) (n:ℕ)=>a n*ZMod.stdAddChar ((n:ZMod b)*j)
  let S:=fun (j:ZMod b) (N:ℕ)=>∑n∈range N,u j n
  have T (k:ZMod b) := abel (u k) _ (tendsto_nhds_limUnder (ordinary b k))
  have H:=((T j).add (T (-j))).div_const 2
  rw [←table j]
  apply H.congr
  intro m
  dsimp only [u,a,W]
  congr 1 <;> congr 1 <;> apply tsum_congr <;> intro n <;> ring
end OMA.'''+ns(red)+'\n'
(c/'reductions'/(red+'.lean')).write_text(src)
proof=header(red,'Apply the complex Abel limit theorem to the radial parameters m/(m+1).')+'open Finset Filter Topology\ntheorem OMA.solution : OMA.'+ns(red)+'''.H3 := by
  intro u L limit
  let r:=fun m:ℕ=>(m:ℝ)/(m+1)
  have R:Tendsto r atTop (𝓝[<] (1:ℝ)):=by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨tendsto_natCast_div_add_atTop (1:ℝ),Eventually.of_forall (fun m=>?_)⟩
    exact (div_lt_one (by positivity : 0<(m:ℝ)+1)).mpr (by linarith)
  have H:=(Complex.tendsto_tsum_powerSeries_nhdsWithin_lt limit).comp (Filter.tendsto_map.comp R)
  simpa [Function.comp_def,r] using H
'''
(c/'proofs'/(red+'.H3.lean')).write_text(proof)
print(red)
