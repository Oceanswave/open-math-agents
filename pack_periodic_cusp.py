"""Separate existence of additive radial periods from their arithmetic identification."""
from pack_normalized_cusp import p,client,ns,red as grand,header,law,coefs,V,K,body,mods
par=grand+'.H2'
red=par+'.R1'
src=header(grand,'Separate unconditional existence of every rational additive period from its table identity.')
src+='namespace OMA.'+ns(red)+'\nopen Filter Topology\n'
src+='def H1 : Prop := '+coefs+'∀ (b:ℕ) (hb:0<b),letI : NeZero b:=⟨hb.ne\'⟩;'+V+'∀j:ZMod b,∃L:ℂ,Tendsto (fun m=>V m j) atTop (𝓝 L)\n'
src+='def H2 : Prop := '+law+'  '+coefs+'∀ w,law w → ∀ (b:ℕ) (hb:0<b),letI : NeZero b:=⟨hb.ne\'⟩;Squarefree b → b%8=1 → '+V+'∀j:ZMod b,limUnder atTop (fun m=>V m j)+limUnder atTop (fun m=>V m (-j))='+K+'*limUnder atTop (fun m=>∑\'n,u m n)\n'
src+='''theorem main:H1 → H2 → OMA.'''+ns(grand)+'''.H2:=by
  intro ex ident w law b pos
  dsimp only
  letI:NeZero b:=⟨pos.ne'⟩
  intro sq res j
  have A:=fun j:ZMod b=>tendsto_nhds_limUnder (ex b pos j)
  have zero:=ex b pos (0:ZMod b)
  simp only [mul_zero,AddChar.map_zero_eq_one,mul_one] at zero
  have Z:=tendsto_nhds_limUnder zero
  let K:ℂ:='''+K+'''
  have E:=ident w law b pos sq res j
  have H:=((A j).add (A (-j))).sub (Z.const_mul K)
  rw [E,sub_self] at H
  exact H
end OMA.'''+ns(red)+'\n'
(client/'reductions'/(red+'.lean')).write_text(src)
proof=header(red,'Prove every additive radial integral has a finite boundary value using translated Gaussian sums.')
proof+=''.join(map(body,mods))
N='PowerfulEuclid.CoefficientGrowth.GaussianShells'
proof+='namespace '+N+'\nnoncomputable def seriesTerm (n:ℕ):ℂ:=((baseCurve ℚ).LFunction n:ℂ)/(n:ℂ)\nend '+N+'\n'
for m in ['ResidueKernelDecay','CosetHeatExpansion','WeightedCosetHeat','UnconditionalPeriodicLimits']:
    proof+=body(m)
proof+=body('AllCuspRadialLimits').split('theorem all_square_cutoffs')[0].replace(' Set PowerfulEuclid.RadialLimits',' Set')+'end '+N+'\n'
proof+='''open PowerfulEuclid.CoefficientGrowth PowerfulEuclid.CoefficientGrowth.GaussianShells Filter Topology
theorem OMA.solution:OMA.'''+ns(red)+'''.H1:=by
  intro b pos
  letI:NeZero b:=⟨pos.ne'⟩
  dsimp only
  intro j
  let w:=fun k:ZMod b=>ZMod.stdAddChar (k*j)
  refine ⟨radialValue w,(all_radial_cusps w).congr ?_⟩
  intro m
  apply tsum_congr
  intro n
  simp only [seriesTerm,baseCurve,w]
  ring
'''
(client/'proofs'/(red+'.H1.lean')).write_text(proof)
print(red,len(proof.encode()))
