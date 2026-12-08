import QuadraticNormResidues
namespace PowerfulEuclid.CongruentFilter

theorem half_sum_difference {a b:ℕ} (lt:b<a) (ao:a%2=1) (bo:b%2=1) (co:a.Coprime b):
    ∃A B:ℕ,0<A ∧ 0<B ∧ A+B=a ∧ A+b=B ∧ A.Coprime B ∧ A%2≠B%2:=by
  let A:=(a-b)/2
  let B:=(a+b)/2
  have sum:A+B=a:=by dsimp[A,B];omega
  have diff:A+b=B:=by dsimp[A,B];omega
  refine ⟨A,B,by dsimp[A];omega,by dsimp[B];omega,sum,diff,?_,by omega⟩
  apply Nat.coprime_of_dvd
  intro q pr da db
  have qa:q∣a:=sum ▸ dvd_add da db
  have qb:q∣b:=(Nat.dvd_add_iff_right da).mpr (diff ▸ db)
  have g:=Nat.dvd_gcd qa qb
  rw [show a.gcd b=1 from co,Nat.dvd_one] at g
  exact pr.ne_one g

theorem factors_of_prime {a b p:ℕ} (pr:p.Prime) (h:a*b=p):
    (a=1 ∧ b=p) ∨ (a=p ∧ b=1):=by
  have d:a∣p:=⟨b,h.symm⟩
  rcases (Nat.dvd_prime pr).mp d with rfl|rfl
  · exact Or.inl ⟨rfl,by simpa using h⟩
  · exact Or.inr ⟨rfl,Nat.mul_left_cancel pr.pos (by simpa using h : a*b=a*1)⟩

theorem half_pair_coprime {A B e f r s:ℕ} (co:A.Coprime B) (a:A=e*r^2) (b:B=f*s^2):r.Coprime s:=by
  apply Nat.Coprime.of_dvd _ _ co
  · rw [a,pow_two];exact dvd_mul_of_dvd_right (dvd_mul_right r r) _
  · rw [b,pow_two];exact dvd_mul_of_dvd_right (dvd_mul_right s s) _

theorem split_unit_square {A B k:ℕ} (ap:0<A) (bp:0<B) (co:A.Coprime B) (eq:A*B=k^2):
    ∃r s:ℕ,0<r ∧ 0<s ∧ r.Coprime s ∧ A=r^2 ∧ B=s^2:=by
  obtain ⟨e,f,r,s,ef,_,rp,sp,a,b⟩:=coprime_split_square (m:=1) (by simp) co ap bp (by simpa using eq)
  have de:e∣1:=⟨f,ef.symm⟩
  obtain rfl:=Nat.dvd_one.mp de
  have one:f=1:=by simpa using ef
  subst f
  exact ⟨r,s,rp,sp,half_pair_coprime co a b,by simpa using a,by simpa using b⟩

theorem split_twice_square {A B k:ℕ} (ap:0<A) (bp:0<B) (co:A.Coprime B) (eq:A*B=2*k^2):
    ∃r s:ℕ,0<r ∧ 0<s ∧ r.Coprime s ∧
      ((A=r^2 ∧ B=2*s^2) ∨ (A=2*s^2 ∧ B=r^2)):=by
  obtain ⟨e,f,r,s,ef,_,rp,sp,a,b⟩:=coprime_split_square Nat.prime_two.squarefree co ap bp eq
  have c:=half_pair_coprime co a b
  rcases factors_of_prime Nat.prime_two ef with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨r,s,rp,sp,c,Or.inl ⟨by simpa using a,b⟩⟩
  · exact ⟨s,r,sp,rp,c.symm,Or.inr ⟨a,by simpa using b⟩⟩

#print axioms half_sum_difference
#print axioms split_unit_square
#print axioms split_twice_square
end PowerfulEuclid.CongruentFilter

