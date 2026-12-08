import HalfDifferenceFactors
namespace PowerfulEuclid.CongruentFilter

theorem factors_given_witness {p u v:ℕ} (sf:Squarefree (2*p)) (up:0<u) (uv:u<v) (co:u.Coprime v)
    (odd:(v+u)%2=1) (sq:IsSquare (p*quartic u v)):
    ∃ A B C D x y z w:ℕ,A*B*C*D=2*p ∧ A*x^2=u ∧ B*y^2=v ∧ C*z^2=v-u ∧ D*w^2=v+u:=by
  obtain ⟨A,x,ap,xp,ea,sa⟩:=Nat.sq_mul_squarefree_of_pos up
  obtain ⟨B,y,bp,yp,eb,sb⟩:=Nat.sq_mul_squarefree_of_pos (up.trans uv)
  obtain ⟨C,z,cp,zp,ec,sc⟩:=Nat.sq_mul_squarefree_of_pos (Nat.sub_pos_of_lt uv)
  obtain ⟨D,w,dp,wp,ed,sd⟩:=Nat.sq_mul_squarefree_of_pos (Nat.add_pos_left (up.trans uv) u)
  rw [mul_comm] at ea eb ec ed
  have da:A∣u:=⟨_,ea.symm⟩
  have db:B∣v:=⟨_,eb.symm⟩
  have dc:C∣v-u:=⟨_,ec.symm⟩
  have dd:D∣v+u:=⟨_,ed.symm⟩
  obtain ⟨uc,ud,vc,vd,cd⟩:=quartic_coprimality uv co odd
  have ab':=Nat.Coprime.of_dvd da db co
  have abc':=(Nat.Coprime.of_dvd da dc uc).mul_left (Nat.Coprime.of_dvd db dc vc)
  have abcd':=((Nat.Coprime.of_dvd da dd ud).mul_left (Nat.Coprime.of_dvd db dd vd)).mul_left (Nat.Coprime.of_dvd dc dd cd)
  have fs:Squarefree (A*B*C*D):=(Nat.squarefree_mul abcd').mpr
    ⟨(Nat.squarefree_mul abc').mpr ⟨(Nat.squarefree_mul ab').mpr ⟨sa,sb⟩,sc⟩,sd⟩
  have eq:p*quartic u v=((2*p)*(A*B*C*D))*(x*y*z*w)^2:=by
    unfold quartic;rw [←ec,←ed,←ea,←eb];ring
  have cert:=squarefree_match sf fs (remove_square (t:=x*y*z*w) (by positivity) (eq ▸ sq))
  exact ⟨A,B,C,D,x,y,z,w,cert.symm,ea,eb,ec,ed⟩

theorem odd_weight {t p k n:ℕ} (pr:p.Prime) (mod:p%8=1) (div:t∣2*p) (eq:t*k^2=n) (o:n%2=1):
    n%8=1:=by
  have tOdd:t%2=1:=by
    by_contra! non
    have d:2∣t:=by omega
    have g:2∣n:=eq ▸ dvd_mul_of_dvd_left d _
    omega
  have ko:k%2=1:=by
    by_contra! non
    have d:2∣k:=by omega
    have g:2∣n:=eq ▸ dvd_mul_of_dvd_right (dvd_pow d (by decide)) _
    omega
  have odds:t.Coprime 2:=Nat.coprime_two_right.mpr (Nat.odd_iff.mpr tOdd)
  have td: t∣p:=odds.dvd_of_dvd_mul_left div
  have one:t%8=1:=by rcases (Nat.dvd_prime pr).mp td with rfl|rfl <;> omega
  have K:k^2%8=1:=by
    rw [Nat.pow_mod]
    have b:=Nat.mod_lt k (by decide : 0<8)
    have o:k%8%2=1:=by omega
    interval_cases k%8 <;> omega
  rw [←eq,Nat.mul_mod,one,K]

theorem prime_four_factors {a b c d p:ℕ} (pr:p.Prime) (eq:a*b*c*d=p):
    (a=p ∧ b=1 ∧ c=1 ∧ d=1) ∨ (a=1 ∧ b=p ∧ c=1 ∧ d=1) ∨
    (a=1 ∧ b=1 ∧ c=p ∧ d=1) ∨ (a=1 ∧ b=1 ∧ c=1 ∧ d=p):=by
  have one {x y:ℕ} (h:x*y=1):x=1 ∧ y=1:=by
    have e:x=1:=Nat.dvd_one.mp ⟨y,h.symm⟩
    exact ⟨e,by simpa [e] using h⟩
  rcases factors_of_prime pr eq with ⟨h,rfl⟩|⟨h,rfl⟩
  · obtain ⟨ab,rfl⟩:=one h
    obtain ⟨rfl,rfl⟩:=one ab
    exact Or.inr (Or.inr (Or.inr ⟨rfl,rfl,rfl,rfl⟩))
  rcases factors_of_prime pr h with ⟨ab,rfl⟩|⟨ab,rfl⟩
  · obtain ⟨rfl,rfl⟩:=one ab
    exact Or.inr (Or.inr (Or.inl ⟨rfl,rfl,rfl,rfl⟩))
  rcases factors_of_prime pr ab with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact Or.inr (Or.inl ⟨rfl,rfl,rfl,rfl⟩)
  · exact Or.inl ⟨rfl,rfl,rfl,rfl⟩

theorem primitive_prime_assignments {p u v:ℕ} (pr:p.Prime) (m:p%8=1) (sf:Squarefree (2*p))
    (up:0<u) (uv:u<v) (co:u.Coprime v) (odd:(v+u)%2=1) (sq:IsSquare (p*quartic u v)):
    ∃x y z w:ℕ,v%2=1 ∧ (v-u)%2=1 ∧
    ((u=2*p*x^2 ∧ v=y^2 ∧ v-u=z^2 ∧ v+u=w^2) ∨
     (u=2*x^2 ∧ v=p*y^2 ∧ v-u=z^2 ∧ v+u=w^2) ∨
     (u=2*x^2 ∧ v=y^2 ∧ v-u=p*z^2 ∧ v+u=w^2) ∨
     (u=2*x^2 ∧ v=y^2 ∧ v-u=z^2 ∧ v+u=p*w^2)):=by
  obtain ⟨A,B,C,D,x,y,z,w,eq,a,b,c,d⟩:=factors_given_witness sf up uv co odd sq
  have cd:C∣2*p:=⟨A*B*D,by rw [←eq];ring⟩
  have dd:D∣2*p:=⟨A*B*C,by rw [←eq];ring⟩
  have minus:(v-u)%2=1:=by omega
  have c8:=odd_weight pr m cd c minus
  have d8:=odd_weight pr m dd d odd
  have vo:v%2=1:=by omega
  have even:2∣A:=by
    have E:2∣A*B*C*D:=eq ▸ dvd_mul_right 2 p
    rcases Nat.prime_two.dvd_mul.mp E with abc|d2
    · rcases Nat.prime_two.dvd_mul.mp abc with ab|c2
      · rcases Nat.prime_two.dvd_mul.mp ab with ha|hb
        · exact ha
        · have h:2∣v:=b ▸ dvd_mul_of_dvd_left hb _;omega
      · have h:2∣v-u:=c ▸ dvd_mul_of_dvd_left c2 _;omega
    · have h:2∣v+u:=d ▸ dvd_mul_of_dvd_left d2 _;omega
  obtain ⟨e,rfl⟩:=even
  have eq':e*B*C*D=p:=by nlinarith only [eq]
  refine ⟨x,y,z,w,vo,minus,?_⟩
  rcases prime_four_factors pr eq' with ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
  · exact Or.inl ⟨a.symm,by simpa using b.symm,by simpa using c.symm,by simpa using d.symm⟩
  · exact Or.inr (Or.inl ⟨by simpa using a.symm,b.symm,by simpa using c.symm,by simpa using d.symm⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨by simpa using a.symm,by simpa using b.symm,c.symm,by simpa using d.symm⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨by simpa using a.symm,by simpa using b.symm,by simpa using c.symm,d.symm⟩))

#print axioms primitive_prime_assignments
end PowerfulEuclid.CongruentFilter
