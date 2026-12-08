import FourthPowerScalingConverse
namespace PowerfulEuclid.EqualityCase

/-- For odd m this is (3*m^2+1)/4, an inverse of four modulo m^2. -/
def quarterInverse (m:ℕ):ℕ:=3*(m/2)*(m/2+1)+1

theorem inverse_four {m:ℕ} (odd:Odd m):4*quarterInverse m=3*m^2+1:=by
  obtain ⟨k,rfl⟩:=odd
  unfold quarterInverse
  rw [show (2*k+1)/2=k by omega]
  ring

def quarticLift (m x:ℕ):ℕ:=x*(1+quarterInverse m*(x^4+1))

theorem lift_odd_square {m x:ℕ} (odd:Odd m) (hit:m∣x^4+1):
    m^2∣(quarticLift m x)^4+1 ∧ quarticLift m x ≡ x [MOD m]:=by
  let u:=x^4+1
  let c:=quarterInverse m
  have uc:m∣u:=hit
  have sq:m^2∣u^2:=pow_dvd_pow_of_dvd uc 2
  have eq:4*c=3*m^2+1:=inverse_four odd
  have id:(quarticLift m x)^4+1+3*m^2*u=
      u^2*(4*c+6*c^2*x^4+4*c^3*x^4*u+c^4*x^4*u^2):=by
    unfold quarticLift
    change (x*(1+c*u))^4+1+3*m^2*u=_
    apply Nat.add_right_cancel (m:=u)
    calc (x*(1+c*u))^4+1+3*m^2*u+u=(x*(1+c*u))^4+1+(3*m^2+1)*u:=by ring
         _=(x*(1+c*u))^4+1+(4*c)*u:=by rw [eq]
         _=_:=by dsimp [u];ring
  have offset:m^2∣3*m^2*u:=by exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have both:m^2∣(quarticLift m x)^4+1+3*m^2*u:=id ▸ dvd_mul_of_dvd_left sq _
  constructor
  · exact (Nat.dvd_add_iff_left offset).mpr both
  · obtain ⟨k,eqk⟩:=uc
    change (x*(1+c*u))%m=x%m
    rw [eqk,show x*(1+c*(m*k))=x+(x*c*k)*m by ring,Nat.add_mul_mod_self_right]

def liftedRoot (m x:ℕ):ℕ→ℕ
  | 0=>x
  | k+1=>let d:=m^(2^k);quarticLift d (liftedRoot m x k) % (d^2)

theorem lifted_root_spec {m x:ℕ} (odd:Odd m) (hit:m∣x^4+1) (k:ℕ):
    m^(2^k)∣(liftedRoot m x k)^4+1 ∧ liftedRoot m x k ≡ x [MOD m]:=by
  induction k with
  | zero=>simpa [liftedRoot] using And.intro hit (Nat.ModEq.refl x (n:=m))
  | succ k ih=>
    let d:=m^(2^k)
    let t:=quarticLift d (liftedRoot m x k)
    obtain ⟨pow_,same⟩:=lift_odd_square (show Odd d from odd.pow) ih.1
    have mp:m∣d:=dvd_pow_self _ (by positivity)
    have red:t%d^2 ≡ t [MOD d^2]:=Nat.mod_modEq _ _
    have mod_:t%d^2 ≡ t [MOD m]:=red.of_dvd (mp.trans (dvd_pow_self _ (by decide : 2≠0)))
    have hh:(t%d^2)^4+1 ≡ t^4+1 [MOD d^2]:=(red.pow 4).add_right 1
    have pow2:m^(2^(k+1))=d^2:=by dsimp[d];rw [pow_succ,pow_mul]
    rw [pow2]
    exact ⟨Nat.dvd_of_mod_eq_zero (hh.trans (Nat.modEq_zero_iff_dvd.mpr pow_)),mod_.trans ((same.of_dvd mp).trans ih.2)⟩

theorem prime_power_root {p e:ℕ} (prime:p.Prime) (mod_:p%8=1):
    ∃ x:ℕ,p^e∣x^4+1:=by
  obtain ⟨x,hit⟩:=prime_fourth_root prime mod_
  have odd:Odd p:=prime.odd_of_ne_two (by rintro rfl;norm_num at mod_)
  have le_:e≤2^e:=Nat.le_of_lt (Nat.lt_two_pow_self)
  exact ⟨_,(pow_dvd_pow p le_).trans (lifted_root_spec odd hit e).1⟩

#print axioms inverse_four
#print axioms lift_odd_square
#print axioms lifted_root_spec
#print axioms prime_power_root
end PowerfulEuclid.EqualityCase

