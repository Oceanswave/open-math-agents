import QuarterResidueTransform
namespace PowerfulEuclid.CoefficientGrowth.GaussianShells
open Complex ZMod Finset PowerfulEuclid.TwistSymbols
private def X (b u:ℕ):ZMod b:=4*(u:ZMod b)+1
private def Y (b v:ℕ):ZMod b:=2*(v:ZMod b)
private noncomputable def twistPair (b:ℕ) [NeZero b] (i j x y:ZMod b):ℂ:=
  jacChar b (x^2+y^2)*stdAddChar (i*x+j*y)

theorem entry_phase {b k:ℕ} [NeZero b] (eq:b=4*k+1) (r:HeatClasses b) (z:ℤ×ℤ):
    jacChar b (classIndex r)*heatPhase b r z=
      phase 4 z.1*phase 4 (2*(z.2*r.2.val))*twistPair b (-(k:ZMod b)*z.1) (-(k:ZMod b)*z.2) (X b r.1) (Y b r.2):=by
  let x:=classX r
  let y:=classY r
  have S:phase 4 (z.1*x+z.2*y)=phase 4 z.1*phase 4 (2*(z.2*r.2.val)):=by
    rw [←phase_add];unfold phase
    congr 1
    dsimp [x,y,classX,classY]
    push_cast
    rw [show (4:ZMod 4)=0 by decide];ring
  have Px:(x:ZMod b)=X b r.1:=by simp [x,classX,X]
  have Py:(y:ZMod b)=Y b r.2:=by simp [y,classY,Y]
  change jacChar b ((x^2+y^2:ℤ):ZMod b)*phase (4*b) (z.1*x+z.2*y)=_
  rw [phase_four_split eq,S]
  dsimp only [twistPair,phase]
  push_cast
  rw [Px,Py,show -(k:ZMod b)*((z.1:ZMod b)*X b r.1+z.2*Y b r.2)=(-(k:ZMod b)*z.1)*X b r.1+(-(k:ZMod b)*z.2)*Y b r.2 by ring]
  ring

private theorem pair_sum {b:ℕ} [NeZero b] (t:ZMod b) (T:2*t=1) (g:ZMod b→ZMod b→ℂ):
    (∑u∈range b,∑v∈range b,g (X b u) (Y b v))=∑z:ZMod b×ZMod b,g z.1 z.2:=by
  let e:ZMod b×ZMod b≃ZMod b×ZMod b:={
    toFun:=fun z=>(4*z.1+1,2*z.2)
    invFun:=fun z=>(t^2*(z.1-1),t*z.2)
    left_inv:=by
      intro ⟨x,y⟩
      apply Prod.ext
      · change t^2*(4*x+1-1)=x
        linear_combination (2*t+1)*x*T
      · change t*(2*y)=y
        linear_combination y*T
    right_inv:=by
      intro ⟨x,y⟩
      apply Prod.ext
      · change 4*(t^2*(x-1))+1=x
        linear_combination (2*t+1)*(x-1)*T
      · change 2*(t*y)=y
        linear_combination y*T }
  have inner (u:ℕ):(∑v∈range b,g (X b u) (Y b v))=∑y:ZMod b,g (X b u) (2*y):=sum_fin_residues (fun y=>g (X b u) (2*y))
  simp_rw [inner]
  rw [show (∑u∈range b,∑y:ZMod b,g (X b u) (2*y))=∑x:ZMod b,∑y:ZMod b,g (4*x+1) (2*y) from sum_fin_residues (fun x=>∑y:ZMod b,g (4*x+1) (2*y))]
  simpa only [Fintype.sum_prod_type,e,Equiv.coe_fn_mk] using Equiv.sum_comp e (fun z:ZMod b×ZMod b=>g z.1 z.2)

theorem twist_residue_transform {b k:ℕ} [NeZero b] (eq:b=4*k+1) (sq:Squarefree b)
    (h t:ZMod b) (H:h^2= -1) (T:2*t=1) (z:ℤ×ℤ):
    residueTransform b (jacChar b) z=
      if Even z.2 then phase 4 z.1*(2*(b:ℂ))*jacChar b ((z.1^2+z.2^2:ℤ):ZMod b) else 0:=by
  let i:ZMod b:= -(k:ZMod b)*(z.1:ZMod b)
  let j:ZMod b:= -(k:ZMod b)*(z.2:ZMod b)
  have odd:b%2=1:=by omega
  have P (u:ℕ): (∑v∈range (2*b),phase 4 (2*(z.2*v))*twistPair b i j (X b u) (Y b v))=
      if Even z.2 then 2*∑v∈range b,twistPair b i j (X b u) (Y b v) else 0:=
     double_period_sum odd z.2 (fun y=>twistPair b i j (X b u) (2*y))
  unfold residueTransform
  simp_rw [entry_phase eq]
  simp only [Fintype.sum_prod_type,HeatClasses]
  change (∑u:Fin b,∑v:Fin (2*b),phase 4 z.1*phase 4 (2*(z.2*(v.val:ℤ)))*twistPair b i j (X b u) (Y b v))=_
  simp_rw [mul_assoc,←mul_sum]
  have E (u:Fin b):(∑v:Fin (2*b),phase 4 (2*(z.2*(v.val:ℤ)))*twistPair b i j (X b u) (Y b v))=
     if Even z.2 then 2*∑v∈range b,twistPair b i j (X b u) (Y b v) else 0:=by
    exact (Fin.sum_univ_eq_sum_range (fun v:ℕ=>phase 4 (2*(z.2*(v:ℤ)))*twistPair b i j (X b u) (Y b v)) (2*b)).trans (P u)
  simp_rw [E]
  by_cases even:Even z.2
  · simp only [even,if_true,←mul_sum]
    rw [Fin.sum_univ_eq_sum_range (fun u:ℕ=>∑v∈range b,twistPair b i j (X b u) (Y b v)) b,pair_sum t T]
    change phase 4 z.1*(2*(∑v:ZMod b×ZMod b,jacChar b (v.1^2+v.2^2)*stdAddChar (i*v.1+j*v.2)))=_
    rw [norm_jacobi_fourier (by omega) sq h t H T]
    have K4:4*(k:ZMod b)= -1:=by
      have A:((b:ℕ):ZMod b)=4*(k:ZMod b)+1:=by simpa using congrArg (fun v:ℕ=>(v:ZMod b)) eq
      rw [ZMod.natCast_self] at A
      linear_combination -A
    have unit:jacChar b (k:ZMod b)≠0:=by
      have A:=congrArg (jacChar b) K4
      rw [map_mul, jacChar_reflect (by omega),map_one] at A
      intro bad;rw [bad,mul_zero] at A;exact zero_ne_one A
    have unit2:jacChar b (k:ZMod b)^2=1:=by
      rw [jacChar_nat] at unit ⊢
      rcases jacobiSym.trichotomy (k:ℤ) b with g|g|g
      · exact (unit (by rw [g];norm_num)).elim
      · rw [g];norm_num
      · rw [g];norm_num
    have normId:i^2+j^2=(k:ZMod b)^2*((z.1^2+z.2^2:ℤ):ZMod b):=by dsimp [i,j];push_cast;ring
    rw [normId,map_mul,map_pow,unit2,one_mul]
  · simp [even]
#print axioms entry_phase
#print axioms twist_residue_transform
end PowerfulEuclid.CoefficientGrowth.GaussianShells
