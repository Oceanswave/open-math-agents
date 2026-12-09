import PrimarySplitPrimeSign
namespace PowerfulEuclid.CoefficientGrowth
open Finset Complex

def GaussianCoordinates (z:ℂ):Prop:=∃a b:ℤ,z=(a:ℂ)+(b:ℂ)*I

private theorem gaussian_add {u v:ℂ} (U:GaussianCoordinates u) (V:GaussianCoordinates v):
    GaussianCoordinates (u+v):=by
  obtain ⟨a,b,rfl⟩:=U;obtain ⟨c,d,rfl⟩:=V
  exact ⟨a+c,b+d,by push_cast;ring⟩

private theorem gaussian_times_int {u:ℂ} (U:GaussianCoordinates u) (v:ℤ):
    GaussianCoordinates (u*v):=by
  obtain ⟨a,b,rfl⟩:=U
  exact ⟨a*v,b*v,by push_cast;ring⟩

private theorem quartic_value {p:ℕ} [Fact p.Prime] (χ:MulChar (ZMod p) ℂ)
    (power:χ^4=1) (x:ZMod p):GaussianCoordinates (χ x):=by
  by_cases zero:x=0
  · subst x;exact ⟨0,0,by simp [MulChar.map_zero]⟩
  have X:=congrArg (fun f:MulChar (ZMod p) ℂ=>f x) power
  have four:(χ x)^4=1:=by simpa only [MulChar.pow_apply' χ (by decide : 4≠0),MulChar.one_apply (isUnit_iff_ne_zero.mpr zero)] using X
  have half:(χ x)^2=1 ∨ (χ x)^2= -1:=sq_eq_one_iff.mp (by convert four using 1 <;> ring)
  rcases half with pos|neg
  · rcases sq_eq_one_iff.mp pos with plus|minus
    · exact ⟨1,0,by simp [plus]⟩
    · exact ⟨-1,0,by simp [minus]⟩
  · have H:(χ x)^2=I^2:=neg.trans I_sq.symm
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp H with plus|minus
    · exact ⟨0,1,by simp [plus]⟩
    · exact ⟨0,-1,by simp [minus]⟩

theorem quartic_jacobi_gaussian {p:ℕ} [Fact p.Prime] (χ:MulChar (ZMod p) ℂ) (power:χ^4=1):
    GaussianCoordinates (jacobiSum χ (legendreC (ZMod p))):=by
  classical
  have S (t:Finset (ZMod p)):GaussianCoordinates (∑x∈t,χ x*legendreC _ (1-x)):=by
    induction t using Finset.induction_on with
    | empty=>exact ⟨0,0,by simp⟩
    | insert a t miss ih=>
      rw [Finset.sum_insert miss]
      exact gaussian_add (gaussian_times_int (quartic_value χ power a) _) ih
  exact S univ

theorem split_gaussian_trace {p m:ℕ} [Fact p.Prime] (form:p=4*m+1):
    ∃x y:ℤ,(p:ℤ)=x^2+y^2 ∧ x≡1 [ZMOD 4] ∧ arithmeticTrace p=2*x:=by
  have hp:p.Prime:=Fact.out
  have odd:p≠2:=by omega
  let eta:=legendreC (ZMod p)
  obtain ⟨χ,O,sq⟩:=quartic_sqrt p (by omega)
  change χ^2=eta at sq
  have char_ne:ringChar ℂ≠ringChar (ZMod p):=by rw [ringChar.eq_zero,ZMod.ringChar_zmod_n];exact hp.ne_zero.symm
  have non (k:ℕ) (small:0<k) (less:k<4):χ^k≠1:=by
    intro h
    have d:=orderOf_dvd_of_pow_eq_one h
    rw [O] at d
    exact (Nat.le_of_dvd small d).not_gt less
  have X:χ≠1:=by simpa using non 1 (by decide) (by decide)
  have Y:eta≠1:=sq ▸ non 2 (by decide) (by decide)
  have cube:χ*eta=χ^3:=by rw [←sq];group
  have pow4:χ^4=1:=O ▸ pow_orderOf_eq_one χ
  have XY:χ*eta≠1:=cube ▸ non 3 (by decide) (by decide)
  let J:=jacobiSum χ eta
  have absolute:‖J‖=Real.sqrt p:=by simpa [J,ZMod.card] using jacobi_absolute char_ne χ eta X Y XY
  obtain ⟨a,b,H⟩:=quartic_jacobi_gaussian χ pow4
  change J=(a:ℂ)+(b:ℂ)*I at H
  have ar:J.re=a:=by rw [H];simp
  have bi:J.im=b:=by rw [H];simp
  have norm:=congrArg (fun u:ℝ=>u^2) absolute
  change ‖J‖^2=(Real.sqrt p)^2 at norm
  rw [Complex.sq_norm,Complex.normSq_apply,ar,bi,Real.sq_sqrt (Nat.cast_nonneg _)] at norm
  have sums:(p:ℤ)=a^2+b^2:=by exact_mod_cast (show (p:ℝ)=(a:ℝ)^2+(b:ℝ)^2 by nlinarith only [norm])
  have inv1:χ⁻¹=χ*eta:=by apply (inv_eq_iff_mul_eq_one).mpr;rw [←sq];calc
            _=χ^4:=by group
            _=1:=pow4
  have inv2:eta⁻¹=eta:=by apply (inv_eq_iff_mul_eq_one).mpr;rw [←sq];calc
            _=χ^4:=by group
            _=1:=pow4
  have conj:star J=jacobiSum (χ*eta) eta:=by
    change star (jacobiSum χ eta)=_
    rw [←inv1,←inv2]
    simp only [jacobiSum,star_sum,star_mul,MulChar.star_apply',mul_comm,inv2]
  let sign:ℤ:=quadraticChar (ZMod p) (-8)
  have nz:(-8:ZMod p)≠0:=by
    intro Z
    have v:(8:ZMod p)=0:=neg_eq_zero.mp Z
    have d:=(ZMod.natCast_eq_zero_iff 8 p).mp v
    have small:=Nat.le_of_dvd (by decide : 0<8) d
    have:=hp.two_le
    have eq:p=5:=by omega
    rw [eq] at d;norm_num at d
  have unit:sign^2=1:=quadraticChar_sq_one nz
  have trace:=split_jacobi_trace p odd χ sq
  change (arithmeticTrace p:ℂ)= -(sign:ℂ)*(J+jacobiSum (χ*eta) eta) at trace
  rw [←conj,Complex.star_def,Complex.add_conj,ar] at trace
  have val:arithmeticTrace p=2*(-sign*a):=by
    exact_mod_cast (show (arithmeticTrace p:ℂ)=2*(-(sign:ℂ)*(a:ℂ)) by rw [trace];push_cast;ring)
  have C:=split_trace_mod_eight form
  rw [val] at C
  refine ⟨-sign*a,b,?_,?_,val⟩
  · rw [mul_pow,neg_sq,unit,one_mul,sums]
  · change _%4=1
    change _%8=2 at C
    omega

#print axioms quartic_jacobi_gaussian
#print axioms split_gaussian_trace
end PowerfulEuclid.CoefficientGrowth
