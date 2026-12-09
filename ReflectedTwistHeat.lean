import TwistResiduePhases
namespace PowerfulEuclid.CoefficientGrowth.GaussianShells
open Complex PowerfulEuclid.TwistSymbols Set

def flipX:(ℤ×ℤ)≃(ℤ×ℤ) where
  toFun z:=(-z.1,z.2)
  invFun z:=(-z.1,z.2)
  left_inv z:=by simp
  right_inv z:=by simp
noncomputable def twistRaw (b:ℕ) [NeZero b] (t:ℝ) (z:ℤ×ℤ):ℂ:=
  jacChar b ((z.1^2+z.2^2:ℤ):ZMod b)*(z.1:ℂ)*(Real.exp (-t*((z.1:ℝ)^2+(z.2:ℝ)^2)):ℝ)
noncomputable def primaryTerm (b:ℕ) [NeZero b] (t:ℝ) (z:ℤ×ℤ):ℂ:=
  if z.1%4=1 ∧ Even z.2 then twistRaw b t z else 0
noncomputable def fourTerm (b:ℕ) [NeZero b] (t:ℝ) (z:ℤ×ℤ):ℂ:=
  if Even z.2 then (-I*phase 4 z.1)*twistRaw b t z else 0

theorem phase_four_table (i:ℤ):phase 4 i=if i%4=0 then 1 else if i%4=1 then I else if i%4=2 then -1 else -I:=by
  have A:phase 4 i=phase 4 (i%4):=by
    unfold phase
    congr 1
    exact (ZMod.intCast_mod i 4).symm
  have B:phase 4 1=I:=by
    unfold phase
    rw [ZMod.stdAddChar_coe]
    norm_num only [Int.cast_one,Nat.cast_ofNat]
    rw [show 2*(Real.pi:ℂ)*I*1/4=Real.pi/2*I by ring,Complex.exp_pi_div_two_mul_I]
  have C:phase 4 2= -1:=by simpa using phase_half_four 1
  rw [A]
  have R:i%4=0 ∨ i%4=1 ∨ i%4=2 ∨ i%4=3:=by omega
  rcases R with h|h|h|h
  · simp [h,phase]
  · simp [h,B]
  · simp [h,C]
  · simp only [h,show (3:ℤ)≠0 by decide,show (3:ℤ)≠1 by decide,show (3:ℤ)≠2 by decide,if_false]
    rw [show (3:ℤ)=1+2 by decide,phase_add,B,C,mul_neg_one]

theorem primary_full_sum (b:ℕ) [NeZero b] {t:ℝ} (tp:0<t):
    HasSum (primaryTerm b t) (periodicHeat (jacChar b) t):=by
  let g:ℤ×ℤ→ℤ×ℤ:=fun v=>(4*v.1+1,2*v.2)
  have inj:Function.Injective g:=by
    intro ⟨x,y⟩ ⟨u,v⟩ H
    have A:=congrArg Prod.fst H
    have B:=congrArg Prod.snd H
    change 4*x+1=4*u+1 at A
    change 2*y=2*v at B
    exact Prod.ext (by omega) (by omega)
  apply (inj.hasSum_iff (f:=primaryTerm b t) (fun z absent=>?_)).mp
  · apply (periodic_point_heat (jacChar b) tp).congr_fun
    intro v
    have N:((heatIndex v:ℕ):ℤ)=(4*v.1+1)^2+(2*v.2)^2:=
      (Int.toNat_of_nonneg (GaussianInt.norm_nonneg _)).trans (norm_squares _)
    have R:(heatIndex v:ℝ)=(4*(v.1:ℝ)+1)^2+(2*(v.2:ℝ))^2:=by exact_mod_cast N
    have Z:(heatIndex v:ZMod b)=(((4*v.1+1)^2+(2*v.2)^2:ℤ):ZMod b):=by
      exact_mod_cast congrArg (fun j:ℤ=>(j:ZMod b)) N
    symm
    change weightedPoint (jacChar b) t v=if (4*v.1+1)%4=1 ∧ Even (2*v.2) then twistRaw b t (g v) else 0
    rw [if_pos (And.intro (by omega) (even_two_mul _))]
    simp only [weightedPoint,twistRaw,Z,R,g,primaryPoint,Complex.ofReal_mul]
    push_cast
    ring
  · unfold primaryTerm
    rw [if_neg]
    rintro ⟨hc,he⟩
    apply absent
    exact ⟨(z.1/4,z.2/2),Prod.ext (by change 4*(z.1/4)+1=z.1;omega)
      (by obtain ⟨k,h⟩:=he;change 2*(z.2/2)=z.2;omega)⟩

theorem folded_terms (b:ℕ) [NeZero b] (t:ℝ) (z:ℤ×ℤ):
    fourTerm b t z+fourTerm b t (flipX z)=2*(primaryTerm b t z+primaryTerm b t (flipX z)):=by
  have N:twistRaw b t (flipX z)= -twistRaw b t z:=by
    simp [twistRaw,flipX,neg_sq]
  simp only [fourTerm,primaryTerm,N]
  change (if Even z.2 then (-I*phase 4 z.1)*twistRaw b t z else 0)+
    (if Even z.2 then (-I*phase 4 (-z.1))*(-twistRaw b t z) else 0)=
    2*((if z.1%4=1 ∧ Even z.2 then twistRaw b t z else 0)+(if (-z.1)%4=1 ∧ Even z.2 then -twistRaw b t z else 0))
  by_cases E:Even z.2
  · rw [phase_four_table,phase_four_table]
    have R:z.1%4=0 ∨ z.1%4=1 ∨ z.1%4=2 ∨ z.1%4=3:=by omega
    rcases R with h|h|h|h
    all_goals first | have r:(-z.1)%4=0:=by omega | have r:(-z.1)%4=1:=by omega | have r:(-z.1)%4=2:=by omega | have r:(-z.1)%4=3:=by omega
    all_goals simp [E,h,r,Complex.I_mul_I] <;> ring
  · simp [E]
#print axioms phase_four_table
#print axioms primary_full_sum
#print axioms folded_terms
end PowerfulEuclid.CoefficientGrowth.GaussianShells
