import SquarefreeTwistPeriods
import GeometricTwistTail
open private PowerfulEuclid.CoefficientGrowth.GaussianShells.X PowerfulEuclid.CoefficientGrowth.GaussianShells.Y PowerfulEuclid.CoefficientGrowth.GaussianShells.twistPair PowerfulEuclid.CoefficientGrowth.GaussianShells.pair_sum from TwistResiduePhases
namespace PowerfulEuclid.CoefficientGrowth.GaussianShells
open Complex ZMod Finset PowerfulEuclid.TwistSymbols Filter Topology
theorem negative_phase_four_split {b k:ℕ} [NeZero b] (eq:b=4*k+3) (N:ℤ):
    phase (4*b) N=phase 4 (-N)*phase b (((k:ℤ)+1)*N):=by
  dsimp only [phase]
  rw [ZMod.stdAddChar_coe,ZMod.stdAddChar_coe,ZMod.stdAddChar_coe,←Complex.exp_add]
  congr 1
  have E:(b:ℂ)=4*k+3:=by exact_mod_cast eq
  have B:(b:ℂ)≠0:=by exact_mod_cast NeZero.ne b
  push_cast
  field_simp
  rw [E];ring

theorem negative_entry_phase {b k:ℕ} [NeZero b] (eq:b=4*k+3) (r:HeatClasses b) (z:ℤ×ℤ):
    jacChar b (classIndex r)*heatPhase b r z=
      phase 4 (-z.1)*phase 4 (2*(z.2*r.2.val))*PowerfulEuclid.CoefficientGrowth.GaussianShells.twistPair b (((k:ZMod b)+1)*z.1) (((k:ZMod b)+1)*z.2) (PowerfulEuclid.CoefficientGrowth.GaussianShells.X b r.1) (PowerfulEuclid.CoefficientGrowth.GaussianShells.Y b r.2):=by
  let x:=classX r
  let y:=classY r
  have S:phase 4 (-(z.1*x+z.2*y))=phase 4 (-z.1)*phase 4 (2*(z.2*r.2.val)):=by
    rw [←phase_add];unfold phase
    congr 1
    dsimp [x,y,classX,classY]
    push_cast
    rw [show (4:ZMod 4)=0 by decide]
    apply sub_eq_zero.mp
    rw [show -(↑z.1*(0*(r.1.val:ZMod 4)+1)+↑z.2*(2*(r.2.val:ZMod 4)))-(-↑z.1+2*(↑z.2*(r.2.val:ZMod 4)))= -(↑z.2*(r.2.val:ZMod 4)*4) by ring]
    rw [show (4:ZMod 4)=0 by decide,mul_zero,neg_zero]
  have Px:(x:ZMod b)=PowerfulEuclid.CoefficientGrowth.GaussianShells.X b r.1:=by simp [x,classX,PowerfulEuclid.CoefficientGrowth.GaussianShells.X]
  have Py:(y:ZMod b)=PowerfulEuclid.CoefficientGrowth.GaussianShells.Y b r.2:=by simp [y,classY,PowerfulEuclid.CoefficientGrowth.GaussianShells.Y]
  change jacChar b ((x^2+y^2:ℤ):ZMod b)*phase (4*b) (z.1*x+z.2*y)=_
  rw [negative_phase_four_split eq,S]
  dsimp only [PowerfulEuclid.CoefficientGrowth.GaussianShells.twistPair,phase]
  push_cast
  rw [Px,Py,show ((k:ZMod b)+1)*((z.1:ZMod b)*PowerfulEuclid.CoefficientGrowth.GaussianShells.X b r.1+z.2*PowerfulEuclid.CoefficientGrowth.GaussianShells.Y b r.2)=(((k:ZMod b)+1)*z.1)*PowerfulEuclid.CoefficientGrowth.GaussianShells.X b r.1+(((k:ZMod b)+1)*z.2)*PowerfulEuclid.CoefficientGrowth.GaussianShells.Y b r.2 by ring]
  ring

theorem negative_twist_residue_transform {b k:ℕ} [NeZero b] (eq:b=4*k+3) (sq:Squarefree b)
    (z:ℤ×ℤ):
    residueTransform b (jacChar b) z=
      if Even z.2 then phase 4 (-z.1)*(2*(b:ℂ))*jacChar b ((z.1^2+z.2^2:ℤ):ZMod b) else 0:=by
  let t:ZMod b:=(2*k+2:ℕ)
  have T:2*t=1:=by
    have Z:((4*k+3:ℕ):ZMod b)=0:=by rw [←eq,ZMod.natCast_self]
    dsimp only [t];push_cast at Z ⊢;linear_combination Z
  let i:ZMod b:= ((k:ZMod b)+1)*(z.1:ZMod b)
  let j:ZMod b:= ((k:ZMod b)+1)*(z.2:ZMod b)
  have odd:b%2=1:=by omega
  have P (u:ℕ): (∑v∈range (2*b),phase 4 (2*(z.2*v))*PowerfulEuclid.CoefficientGrowth.GaussianShells.twistPair b i j (PowerfulEuclid.CoefficientGrowth.GaussianShells.X b u) (PowerfulEuclid.CoefficientGrowth.GaussianShells.Y b v))=
      if Even z.2 then 2*∑v∈range b,PowerfulEuclid.CoefficientGrowth.GaussianShells.twistPair b i j (PowerfulEuclid.CoefficientGrowth.GaussianShells.X b u) (PowerfulEuclid.CoefficientGrowth.GaussianShells.Y b v) else 0:=
     double_period_sum odd z.2 (fun y=>PowerfulEuclid.CoefficientGrowth.GaussianShells.twistPair b i j (PowerfulEuclid.CoefficientGrowth.GaussianShells.X b u) (2*y))
  unfold residueTransform
  simp_rw [negative_entry_phase eq]
  simp only [Fintype.sum_prod_type,HeatClasses]
  change (∑u:Fin b,∑v:Fin (2*b),phase 4 (-z.1)*phase 4 (2*(z.2*(v.val:ℤ)))*PowerfulEuclid.CoefficientGrowth.GaussianShells.twistPair b i j (PowerfulEuclid.CoefficientGrowth.GaussianShells.X b u) (PowerfulEuclid.CoefficientGrowth.GaussianShells.Y b v))=_
  simp_rw [mul_assoc,←mul_sum]
  have E (u:Fin b):(∑v:Fin (2*b),phase 4 (2*(z.2*(v.val:ℤ)))*PowerfulEuclid.CoefficientGrowth.GaussianShells.twistPair b i j (PowerfulEuclid.CoefficientGrowth.GaussianShells.X b u) (PowerfulEuclid.CoefficientGrowth.GaussianShells.Y b v))=
     if Even z.2 then 2*∑v∈range b,PowerfulEuclid.CoefficientGrowth.GaussianShells.twistPair b i j (PowerfulEuclid.CoefficientGrowth.GaussianShells.X b u) (PowerfulEuclid.CoefficientGrowth.GaussianShells.Y b v) else 0:=by
    exact (Fin.sum_univ_eq_sum_range (fun v:ℕ=>phase 4 (2*(z.2*(v:ℤ)))*PowerfulEuclid.CoefficientGrowth.GaussianShells.twistPair b i j (PowerfulEuclid.CoefficientGrowth.GaussianShells.X b u) (PowerfulEuclid.CoefficientGrowth.GaussianShells.Y b v)) (2*b)).trans (P u)
  simp_rw [E]
  by_cases even:Even z.2
  · simp only [even,if_true,←mul_sum]
    rw [Fin.sum_univ_eq_sum_range (fun u:ℕ=>∑v∈range b,PowerfulEuclid.CoefficientGrowth.GaussianShells.twistPair b i j (PowerfulEuclid.CoefficientGrowth.GaussianShells.X b u) (PowerfulEuclid.CoefficientGrowth.GaussianShells.Y b v)) b,PowerfulEuclid.CoefficientGrowth.GaussianShells.pair_sum t T]
    change phase 4 (-z.1)*(2*(∑v:ZMod b×ZMod b,jacChar b (v.1^2+v.2^2)*stdAddChar (i*v.1+j*v.2)))=_
    rw [odd_norm_fourier odd sq]
    have K4:4*((k+1:ℕ):ZMod b)=1:=by
      have A:((b:ℕ):ZMod b)=4*(k:ZMod b)+3:=by simpa using congrArg (fun v:ℕ=>(v:ZMod b)) eq
      rw [ZMod.natCast_self] at A
      push_cast
      linear_combination -A
    have unit:jacChar b ((k+1:ℕ):ZMod b)≠0:=by
      have A:=congrArg (jacChar b) K4
      rw [map_mul,map_one] at A
      intro bad;rw [bad,mul_zero] at A;exact zero_ne_one A
    have unit2:jacChar b ((k+1:ℕ):ZMod b)^2=1:=by
      rw [jacChar_nat] at unit ⊢
      rcases jacobiSym.trichotomy ((k+1:ℕ):ℤ) b with g|g|g
      · exact (unit (by rw [g];norm_num)).elim
      · rw [g];norm_num
      · rw [g];norm_num
    have normId:i^2+j^2=((k+1:ℕ):ZMod b)^2*((z.1^2+z.2^2:ℤ):ZMod b):=by dsimp [i,j];push_cast;ring
    rw [normId,map_mul,map_pow,unit2,one_mul]
  · simp [even]
#print axioms negative_twist_residue_transform
end PowerfulEuclid.CoefficientGrowth.GaussianShells
