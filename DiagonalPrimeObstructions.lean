import PrimeKernelAssignments
import OddNegativeQuartic
namespace PowerfulEuclid.CongruentFilter

theorem root_odd_of_weight {p n k:ℕ} (h:n=p*k^2) (o:n%2=1):k%2=1:=by
  by_contra! notOdd
  have d:2∣k:=by omega
  have div:2∣n:=h.symm ▸ dvd_mul_of_dvd_right (dvd_pow d (by decide)) p
  omega

theorem coprime_square_roots {a b:ℕ} (co:(a^2).Coprime (b^2)):a.Coprime b:=
  Nat.Coprime.of_dvd (dvd_pow (dvd_refl a) (by decide)) (dvd_pow (dvd_refl b) (by decide)) co

theorem twice_square_gap {L l x:ℕ} (lt:l<L) (o:L%2=1) (o':l%2=1)
    (co:L.Coprime l) (gap:l^2+2*x^2=L^2):
    ∃r s:ℕ,r.Coprime s ∧ r%2=1 ∧ L^2=r^4+4*s^4+4*r^2*s^2 ∧ 2*x^2=8*r^2*s^2:=by
  obtain ⟨A,B,ap,bp,sum,diff,prim,_⟩:=half_sum_difference lt o o' co
  have g:A*B*2=x^2:=by rw [←sum,←diff] at gap;rw [←diff];nlinarith only [gap]
  have d:2∣x^2:=⟨A*B,by rw [←g];ring⟩
  obtain ⟨k,ext⟩:=Nat.prime_two.dvd_of_dvd_pow d
  have eq:A*B=2*k^2:=by rw [ext] at g;nlinarith only [g]
  obtain ⟨r,s,_,_,c,split⟩:=split_twice_square ap bp prim eq
  have step (a b:ℕ) (h:a+b=L) (prod:a*b*2=x^2) (ra:a=r^2) (sb:b=2*s^2):
      r%2=1 ∧ L^2=r^4+4*s^4+4*r^2*s^2 ∧ 2*x^2=8*r^2*s^2:=by
    rw [ra,sb] at h prod
    have ro:=root_odd_of_weight (p:=1) (n:=r^2) (k:=r) (by simp) (by omega)
    exact ⟨ro,by rw [←h];ring,by rw [←prod];ring⟩
  refine ⟨r,s,c,?_⟩
  rcases split with ⟨a,b⟩|⟨a,b⟩
  · exact step A B sum g a b
  · exact step B A (add_comm A B ▸ sum) (mul_comm A B ▸ g) b a

theorem prime_middle_square {p u v x y z w:ℕ} (up:0<u) (uv:u<v) (co:u.Coprime v)
    (odd:(v+u)%2=1) (minus:(v-u)%2=1) (a:u=2*x^2) (b:v=p*y^2)
    (c:v-u=z^2) (d:v+u=w^2):p%16=1:=by
  have cz: z%2=1:=root_odd_of_weight (p:=1) (by simpa using c) minus
  have cw: w%2=1:=root_odd_of_weight (p:=1) (by simpa using d) odd
  have cop: w.Coprime z:=coprime_square_roots (d ▸ c ▸ (quartic_coprimality uv co odd).2.2.2.2.symm)
  have gap:z^2+4*x^2=w^2:=by omega
  have wz:z<w:=by nlinarith only [gap,show z^2<w^2 by omega]
  obtain ⟨A,B,ap,bp,sum,diff,prim,_⟩:=half_sum_difference wz cw cz cop
  have prod:A*B=x^2:=by rw [←sum,←diff] at gap;rw [←diff];nlinarith only [gap]
  obtain ⟨r,s,_,_,rs,A',B'⟩:=split_unit_square ap bp prim prod
  have wsum:r^2+s^2=w:=by rwa [←A',←B']
  have op:(r+s)%2=1:=by
    have R:(r^2)%2=r%2:=by rw [Nat.pow_mod];rcases Nat.mod_two_eq_zero_or_one r with h|h <;> simp [h]
    have S:(s^2)%2=s%2:=by rw [Nat.pow_mod];rcases Nat.mod_two_eq_zero_or_one s with h|h <;> simp [h]
    omega
  have total:z^2+w^2=2*(p*y^2):=by omega
  have val:r^4+s^4=p*y^2:=by
    rw [←sum,←diff] at total
    rw [←diff] at B'
    nlinarith only [total,congrArg (fun n:ℕ=>n^2) A',congrArg (fun n:ℕ=>n^2) B']
  have yp:0<y:=by
    by_contra! zero
    have e:y=0:=by omega
    simp only [e,zero_pow (by decide : 2≠0),mul_zero] at b
    omega
  exact quartic_sum_mod_sixteen rs op yp val

theorem prime_upper_square {p u v x y z w:ℕ} (up:0<u) (uv:u<v) (co:u.Coprime v)
    (vo:v%2=1) (odd:(v+u)%2=1) (minus:(v-u)%2=1) (a:u=2*x^2) (b:v=y^2)
    (c:v-u=z^2) (d:v+u=p*w^2):p%16=1:=by
  have yo:y%2=1:=root_odd_of_weight (p:=1) (by simpa using b) vo
  have zo:z%2=1:=root_odd_of_weight (p:=1) (by simpa using c) minus
  have wo:w%2=1:=root_odd_of_weight d odd
  have cop:y.Coprime z:=coprime_square_roots (b ▸ c ▸ (quartic_coprimality uv co odd).2.2.1)
  have gap:z^2+2*x^2=y^2:=by omega
  have lt:z<y:=by nlinarith only [show z^2<y^2 by omega]
  obtain ⟨r,s,rs,ro,Y,X⟩:=twice_square_gap lt yo zo cop gap
  have q:r^4+4*s^4+12*r^2*s^2=p*w^2:=by nlinarith only [Y,X,a,b,d]
  have E:(r:ℤ)^4+4*s^4+12*(1:ℤ)*r^2*s^2=p*w^2:=by exact_mod_cast (by simpa using q : r^4+4*s^4+12*1*r^2*s^2=p*w^2)
  exact quartic_residue16 ro (norm_quartic_square_residue rs (by omega) wo (Or.inl rfl) E) (Or.inl rfl) E

theorem prime_lower_square {p u v x y z w:ℕ} (pr:p.Prime) (up:0<u) (uv:u<v) (co:u.Coprime v)
    (vo:v%2=1) (odd:(v+u)%2=1) (minus:(v-u)%2=1) (a:u=2*x^2) (b:v=y^2)
    (c:v-u=p*z^2) (d:v+u=w^2):p%16=1:=by
  have yo:y%2=1:=root_odd_of_weight (p:=1) (by simpa using b) vo
  have zo:z%2=1:=root_odd_of_weight c minus
  have wo:w%2=1:=root_odd_of_weight (p:=1) (by simpa using d) odd
  have cop:w.Coprime y:=coprime_square_roots (b ▸ d ▸ (quartic_coprimality uv co odd).2.2.2.1.symm)
  have gap:y^2+2*x^2=w^2:=by omega
  have lt:y<w:=by nlinarith only [show y^2<w^2 by omega]
  obtain ⟨r,s,rs,ro,W,X⟩:=twice_square_gap lt wo yo cop gap
  have q:r^4+4*s^4=p*z^2+12*r^2*s^2:=by nlinarith only [W,X,a,b,d,show v=p*z^2+u by omega]
  have iz:(r:ℤ)^4+4*s^4=p*z^2+12*r^2*s^2:=by exact_mod_cast q
  have E:(r:ℤ)^4+4*s^4+12*(-1:ℤ)*r^2*s^2=p*z^2:=by linarith only [iz]
  rcases Nat.mod_two_eq_zero_or_one s with se|so
  · exact quartic_residue16 ro (norm_quartic_square_residue rs (by omega) zo (Or.inr rfl) E) (Or.inr ⟨rfl,se⟩) E
  · exact (odd_negative_quartic rs ro so pr (p:=p) (x:=z) (by omega) (by linear_combination iz)).elim

#print axioms twice_square_gap
#print axioms prime_middle_square
#print axioms prime_upper_square
#print axioms prime_lower_square
end PowerfulEuclid.CongruentFilter

