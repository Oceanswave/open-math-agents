import MinimumRepresentation
import OMAReductions.R_mo_191889_R1
open private OMA.R_mo_191889_R1.prime_residue OMA.R_mo_191889_R1.not_four from OMAReductions.R_mo_191889_R1
namespace PowerfulEuclid.EqualityCase

theorem inert_fourth_divides_gcd {x y p:ℕ} (hp:p.Prime) (inert:p%8≠1)
    (div:p^4∣x^4+y^4):p∣x.gcd y:=by
  by_contra no
  let g:=x.gcd y
  let a:=x/g
  let b:=y/g
  have gp:0<g:=Nat.pos_of_ne_zero (fun z=>no (show p∣g by rw [z];exact dvd_zero _))
  have A:a*g=x:=Nat.div_mul_cancel (Nat.gcd_dvd_left x y)
  have B:b*g=y:=Nat.div_mul_cancel (Nat.gcd_dvd_right x y)
  have cop:a.Coprime b:=Nat.coprime_div_gcd_div_gcd gp
  have fg:x^4+y^4=g^4*(a^4+b^4):=by rw [←A,←B];ring
  rw [fg] at div
  have pg:p.Coprime g:=hp.coprime_iff_not_dvd.mpr no
  have core:p^4∣a^4+b^4:=(pg.pow 4 4).dvd_of_dvd_mul_left div
  by_cases two:p=2
  · rw [two] at core
    exact OMA.R_mo_191889_R1.not_four cop (dvd_trans (by decide : 4∣2^4) core)
  · exact inert (OMA.R_mo_191889_R1.prime_residue cop hp two ((dvd_pow_self p (by decide : 4≠0)).trans core))

def scalePrimes (t:ℕ):Prop:=∀ p:ℕ,p.Prime → p∣t → p%8≠1

theorem divide_fourth_scale (N t:ℕ) (tp:0<t) (support:scalePrimes t) {x y:ℕ}
    (eq:x^4+y^4=t^4*N):∃ a b:ℕ,x=t*a ∧ y=t*b ∧ a^4+b^4=N:=by
  induction t using Nat.strong_induction_on generalizing x y with
  | h t ih=>
    by_cases unit:t=1
    · subst t;exact ⟨x,y,by simp,by simp,by simpa using eq⟩
    obtain ⟨p,hp,pt⟩:=Nat.exists_prime_and_dvd unit
    obtain ⟨u,tu⟩:=pt
    have up:0<u:=Nat.pos_of_ne_zero (fun z=>by rw [z,mul_zero] at tu;omega)
    have ut:u<t:=by rw [tu];simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right hp.one_lt up
    have pd:p∣t:=⟨u,tu⟩
    have div:p^4∣x^4+y^4:=by rw [eq,tu,mul_pow,Nat.mul_assoc];exact dvd_mul_right _ _
    have gcd_:=inert_fourth_divides_gcd hp (support p hp pd) div
    obtain ⟨v,xv⟩:=gcd_.trans (Nat.gcd_dvd_left x y)
    obtain ⟨w,yw⟩:=gcd_.trans (Nat.gcd_dvd_right x y)
    have supp:scalePrimes u:=fun r prime d=>support r prime (d.trans (tu ▸ dvd_mul_left u p))
    have next:v^4+w^4=u^4*N:=by
      apply Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos 4)
      calc p^4*(v^4+w^4) = x^4+y^4:=by rw [xv,yw];ring
           _ = p^4*(u^4*N):=by rw [eq,tu];ring
    obtain ⟨a,b,va,wb,form⟩:=ih u ut up supp next
    exact ⟨a,b,by rw [tu,xv,va,mul_assoc],by rw [tu,yw,wb,mul_assoc],form⟩

theorem scaled_minimum_iff {t:ℕ} (tp:0<t) (support:scalePrimes t) (x y:ℕ):
    x^4+y^4=t^4*minimum ↔ (x=t*first ∧ y=t*second) ∨ (x=t*second ∧ y=t*first):=by
  constructor
  · intro eq
    obtain ⟨a,b,xa,yb,rep⟩:=divide_fourth_scale minimum t tp support eq
    rw [xa,yb]
    rcases (representation_iff a b).mp rep with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact Or.inl ⟨rfl,rfl⟩
    · exact Or.inr ⟨rfl,rfl⟩
  · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · have eq: first^4+second^4=minimum:=(representation_iff first second).mpr (Or.inl ⟨rfl,rfl⟩)
      rw [←eq];ring
    · have eq:second^4+first^4=minimum:=(representation_iff second first).mpr (Or.inr ⟨rfl,rfl⟩)
      rw [←eq];ring

#print axioms inert_fourth_divides_gcd
#print axioms divide_fourth_scale
#print axioms scaled_minimum_iff
end PowerfulEuclid.EqualityCase

