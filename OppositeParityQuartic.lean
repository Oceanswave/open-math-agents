import PrimitiveTriangleQuartic
namespace PowerfulEuclid.CongruentFilter

def normalized (b:ℕ):Prop:=∃u v:ℕ,0<u ∧ u<v ∧ u.Coprime v ∧ (v+u)%2=1 ∧ IsSquare (b*quartic u v)

theorem square_four {n:ℕ} (h:IsSquare (4*n)):IsSquare n:=by
  obtain ⟨w,e⟩:=h
  have d:2∣w*w:=e ▸ ⟨2*n,by ring⟩
  have dw:2∣w:=(Nat.prime_two.dvd_mul.mp d).elim id id
  obtain ⟨j,rfl⟩:=dw
  exact ⟨j,by nlinarith only [e]⟩

theorem normalized_iff {b:ℕ}:represented b ↔ normalized b:=by
  constructor
  · rintro ⟨u,v,up,uv,co,sq⟩
    by_cases odd:(v+u)%2=1
    · exact ⟨u,v,up,uv,co,odd,sq⟩
    have u1:u%2=1:=by
      by_contra! even
      have a:2∣u:=by omega
      have d:2∣v:=by omega
      have g:=Nat.dvd_gcd a d
      change u.gcd v=1 at co
      rw [co] at g;omega
    let a:=(v-u)/2
    let d:=(v+u)/2
    have A:2*a=v-u:=by dsimp[a];omega
    have D:2*d=v+u:=by dsimp[d];omega
    have add:d+a=v:=by omega
    have sub:d-a=u:=by omega
    have cop:a.Coprime d:=by
      apply Nat.coprime_of_dvd
      intro p pp pa pd
      have pu:p∣u:=sub ▸ Nat.dvd_sub pd pa
      have pv:p∣v:=add ▸ dvd_add pd pa
      have g:=Nat.dvd_gcd pu pv
      change u.gcd v=1 at co
      rw [co,Nat.dvd_one] at g
      exact pp.ne_one g
    have scale:b*quartic u v=4*(b*quartic a d):=by
      unfold quartic
      rw [←A,←D,sub,add];ring
    refine ⟨a,d,by omega,by omega,cop,by omega,square_four (scale ▸ sq)⟩
  · rintro ⟨u,v,up,uv,co,_,sq⟩
    exact ⟨u,v,up,uv,co,sq⟩

theorem quartic_coprimality {u v:ℕ} (uv:u<v) (co:u.Coprime v) (odd:(v+u)%2=1):
    u.Coprime (v-u) ∧ u.Coprime (v+u) ∧ v.Coprime (v-u) ∧ v.Coprime (v+u) ∧
    (v-u).Coprime (v+u):=by
  have A:u.Coprime (v-u):=(Nat.coprime_sub_self_right uv.le).mpr co
  have B:u.Coprime (v+u):=by simpa using co
  have C:v.Coprime (v-u):=by
    apply Nat.coprime_of_dvd
    intro p pp pv pd
    have h:p∣v-(v-u):=Nat.dvd_sub pv pd
    have pu:p∣u:=(show v-(v-u)=u by omega) ▸ h
    have g:=Nat.dvd_gcd pu pv
    rw [show u.gcd v=1 from co,Nat.dvd_one] at g
    exact pp.ne_one g
  have D:v.Coprime (v+u):=by simpa using co.symm
  refine ⟨A,B,C,D,Nat.coprime_of_dvd ?_⟩
  intro p pp pm ps
  have dbl:p∣2*u:=by
    rw [show 2*u=(v+u)-(v-u) by omega]
    exact Nat.dvd_sub ps pm
  rcases pp.dvd_mul.mp dbl with two|pu
  · have peq:= (Nat.dvd_prime Nat.prime_two).mp two
    rcases peq with one|two
    · exact pp.ne_one one
    · subst p;omega
  · have g:=Nat.dvd_gcd pu pm
    rw [show u.gcd (v-u)=1 from A,Nat.dvd_one] at g
    exact pp.ne_one g

#print axioms normalized_iff
#print axioms quartic_coprimality
end PowerfulEuclid.CongruentFilter

