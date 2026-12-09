import GaussianJacobiCoordinates
import GaussianNormDescent
namespace PowerfulEuclid.CoefficientGrowth

private theorem nonzero_second {p:ℕ} [Fact p.Prime] {x y:ℤ} (H:(p:ℤ)=x^2+y^2):¬(p:ℤ)∣y:=by
  intro d
  have hp:p.Prime:=Fact.out
  have pos:0<(p:ℤ):=by exact_mod_cast hp.pos
  have zero:((y:ZMod p))=0:=(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr d
  have cast:=congrArg (fun z:ℤ=>(z:ZMod p)) H
  push_cast at cast
  rw [ZMod.natCast_self,zero,zero_pow (by decide),add_zero] at cast
  have dx:((p:ℤ)∣x):=(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (sq_eq_zero_iff.mp cast.symm)
  obtain ⟨a,A⟩:=dx;obtain ⟨b,B⟩:=d
  have id:(p:ℤ)*(p*(a^2+b^2))=p*1:=by rw [A,B] at H;linear_combination -H
  have unit:=mul_left_cancel₀ pos.ne' id
  have D:(p:ℤ)∣1:=⟨_,unit.symm⟩
  have cap:=Int.le_of_dvd (by decide : (0:ℤ)<1) D
  have :=hp.two_le;omega

private theorem second_even {p m:ℕ} {x y:ℤ} (form:p=4*m+1) (H:(p:ℤ)=x^2+y^2)
    (sign:x≡1 [ZMOD 4]):y%2=0:=by
  have xpar:x%2=1:=by change x%4=1 at sign;omega
  have ppar:(p:ℤ)%2=1:=by omega
  have h:=congrArg (fun a:ℤ=>a%2) H
  change (p:ℤ)%2=(x^2+y^2)%2 at h
  rw [ppar,Int.add_emod,pow_two,pow_two,Int.mul_emod x x,Int.mul_emod y y,xpar] at h
  rcases Int.emod_two_eq_zero_or_one y with eq|eq
  · exact eq
  · rw [eq] at h;norm_num at h

theorem split_trace_from_squares {p m:ℕ} [Fact p.Prime] {x y:ℤ} (form:p=4*m+1)
    (rep:(p:ℤ)=x^2+y^2) (sign:x≡1 [ZMOD 4]):arithmeticTrace p=2*x:=by
  obtain ⟨a,b,ab,choose,trace⟩:=split_gaussian_trace form
  let q:PowerfulGaussian.SplitPrime:=⟨p,a,b,Fact.out,ab.symm,nonzero_second ab⟩
  have hit: (x,y)∈PowerfulGaussian.forms [q]:=(PowerfulGaussian.forms_complete [q] (x,y)).mp
    (by simpa [PowerfulGaussian.norm,PowerfulGaussian.size,q] using rep.symm)
  have B:=second_even form ab choose
  change a%4=1 at choose
  change x%4=1 at sign
  simp [PowerfulGaussian.forms,PowerfulGaussian.mul,q] at hit
  have id:a=x:=by rcases hit with h|h|h|h|h|h|h|h <;> omega
  rwa [←id]

theorem curve_split_from_squares {p m:ℕ} (hp:p.Prime) {x y:ℤ} (form:p=4*m+1)
    (rep:(p:ℤ)=x^2+y^2) (sign:x≡1 [ZMOD 4]):(baseCurve ℚ).LFunction p=2*x:=by
  letI : Fact p.Prime:=⟨hp⟩
  have E:=powers_arithmetic p hp 1
  simp [tracePower,show p≠2 by omega] at E
  exact E.trans (split_trace_from_squares form rep sign)

#print axioms split_trace_from_squares
#print axioms curve_split_from_squares
end PowerfulEuclid.CoefficientGrowth
