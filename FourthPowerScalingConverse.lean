import FourthPowerScaling
namespace PowerfulEuclid.EqualityCase

theorem prime_fourth_root {p:ℕ} (prime:p.Prime) (mod_:p%8=1):∃ x:ℕ,p∣x^4+1:=by
  letI:Fact p.Prime:=⟨prime⟩
  obtain ⟨g,hg⟩:=IsCyclic.exists_ofOrder_eq_natCard (α:=(ZMod p)ˣ)
  have order:orderOf (g:ZMod p)=p-1:=by rw [orderOf_units,hg,Nat.card_eq_fintype_card,ZMod.card_units_eq_totient,Nat.totient_prime prime]
  let k:=p/8
  have h:8*k=p-1:=by have:=Nat.mod_add_div p 8;dsimp[k];omega
  have kp:0<k:=by have:=prime.two_le;omega
  let u:ZMod p:=(g:ZMod p)^k
  have sq:(u^4)^2=1:=by
    change (((g:ZMod p)^k)^4)^2=1
    rw [←pow_mul,←pow_mul,show k*(4*2)=orderOf (g:ZMod p) by rw [order];omega,pow_orderOf_eq_one]
  have neg:u^4= -1:=by
    rcases sq_eq_one_iff.mp sq with bad|good
    · have sm:orderOf (g:ZMod p)≤k*4:=orderOf_le_of_pow_eq_one (by omega) (by rw [pow_mul];exact bad)
      omega
    · exact good
  refine ⟨u.val,(ZMod.natCast_eq_zero_iff _ _).mp ?_⟩
  push_cast;rw [ZMod.natCast_zmod_val,neg];ring

def liftFirst (x y:ℕ):ℕ:=x*(4*y^4+(x^4+y^4))
def liftSecond (y:ℕ):ℕ:=4*y^5

theorem double_divisibility {m x y:ℕ} (div:m∣x^4+y^4):m^2∣(liftFirst x y)^4+(liftSecond y)^4:=by
  have identity:(liftFirst x y)^4+(liftSecond y)^4=(x^4+y^4)^2*
      (160*y^12+80*y^8*(x^4+y^4)+15*y^4*(x^4+y^4)^2+(x^4+y^4)^3):=by unfold liftFirst liftSecond;ring
  rw [identity]
  exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd div 2) _

theorem split_prime_obstruction {p:ℕ} (prime:p.Prime) (mod_:p%8=1):
    ∃ x:ℕ,p^4∣x^4+4096^4 ∧ ¬p∣4096:=by
  obtain ⟨s,hit⟩:=prime_fourth_root prime mod_
  have d:p∣s^4+1^4:=by simpa using hit
  have next:=double_divisibility (double_divisibility d)
  have same:(p^2)^2=p^4:=by ring
  rw [same] at next
  refine ⟨_,next,?_⟩
  intro dvd
  have two:p∣2:=prime.dvd_of_dvd_pow (show p∣2^12 from dvd)
  have eq:p=2:=(Nat.prime_dvd_prime_iff_eq prime Nat.prime_two).mp two
  rw [eq] at mod_;contradiction

theorem scale_support_iff (t:ℕ) (tp:0<t):
    scalePrimes t ↔ ∀ x y:ℕ,t^4∣x^4+y^4 → t∣x ∧ t∣y:=by
  constructor
  · rintro sup x y ⟨N,eq⟩
    obtain ⟨a,b,xa,yb,_⟩:=divide_fourth_scale N t tp sup eq
    exact ⟨⟨a,xa⟩,⟨b,yb⟩⟩
  · intro rule p prime pt bad
    obtain ⟨s,h,nod⟩:=split_prime_obstruction prime bad
    obtain ⟨u,tu⟩:=pt
    have up:0<u:=Nat.pos_of_ne_zero (fun z=>by rw [z,mul_zero] at tu;omega)
    have large:t^4∣(u*s)^4+(u*4096)^4:=by
      obtain ⟨v,eq⟩:=h
      refine ⟨v,?_⟩
      calc (u*s)^4+(u*4096)^4=u^4*(s^4+4096^4):=by ring
           _ = t^4*v:=by rw [eq,tu];ring
    obtain ⟨k,hk⟩:=(rule _ _ large).2
    apply nod;refine ⟨k,?_⟩
    apply Nat.eq_of_mul_eq_mul_left up
    simpa only [tu,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using hk

#print axioms prime_fourth_root
#print axioms double_divisibility
#print axioms split_prime_obstruction
#print axioms scale_support_iff
end PowerfulEuclid.EqualityCase

