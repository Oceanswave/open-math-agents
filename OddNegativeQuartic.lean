import HalfDifferenceFactors
namespace PowerfulEuclid.CongruentFilter

theorem negative_weight_obstruction {u v p x:ℕ} (co:u.Coprime v) (uo:u%2=1) (vo:v%2=1)
    (sf:Squarefree p) (splitWeight:∀ e f:ℕ,e*f=p → e%8=7 → f%8≠7) (xp:0<x)
    (eq:(u:ℤ)^4+4*v^4-12*u^2*v^2=p*x^2):False:=by
  let S:=u^2+2*v^2
  let T:=4*u*v
  have pos:(0:ℤ)<p*x^2:=by exact_mod_cast (show 0<p*x^2 from Nat.mul_pos (Nat.pos_of_ne_zero sf.ne_zero) (pow_pos xp _))
  have prod:((S:ℤ)-(T:ℤ))*((S:ℤ)+T)=p*x^2:=by
    dsimp [S,T];push_cast;linear_combination eq
  have lt:T<S:=by
    have h:0<(S:ℤ)-(T:ℤ):=by
      rcases (mul_pos_iff.mp (prod.trans_gt pos)) with h|h
      · exact h.1
      · have h0:(0:ℤ)≤(S:ℤ)+T:=by positivity
        omega
    omega
  have cop:T.Coprime S:=by
    apply Nat.coprime_of_dvd
    intro q prime qt qs
    have nq:q≠2:=by
      rintro rfl
      change 2∣u^2+2*v^2 at qs
      have a:2∣u^2:=(Nat.dvd_add_iff_left (dvd_mul_right 2 _)).mpr qs
      exact (show ¬2∣u by omega) (Nat.prime_two.dvd_of_dvd_pow a)
    have U:q∣u ∨ q∣v:=by
      rcases prime.dvd_mul.mp qt with q4u|qv
      · rcases prime.dvd_mul.mp q4u with q4|qu
        · have q2:=prime.dvd_of_dvd_pow (show q∣2^2 from q4)
          exact (nq (((Nat.dvd_prime Nat.prime_two).mp q2).resolve_left prime.ne_one)).elim
        · exact Or.inl qu
      · exact Or.inr qv
    have both:q∣u ∧ q∣v:=by
      change q∣u^2+2*v^2 at qs
      rcases U with qu|qv
      · have h: q∣2*v^2:=(Nat.dvd_add_iff_right (dvd_pow qu (by decide))).mpr qs
        rcases prime.dvd_mul.mp h with q2|qv
        · exact (nq (((Nat.dvd_prime Nat.prime_two).mp q2).resolve_left prime.ne_one)).elim
        · exact ⟨qu,prime.dvd_of_dvd_pow qv⟩
      · have h:q∣u^2:=(Nat.dvd_add_iff_left (dvd_mul_of_dvd_right (dvd_pow qv (by decide)) 2)).mpr qs
        exact ⟨prime.dvd_of_dvd_pow h,qv⟩
    have g:=Nat.dvd_gcd both.1 both.2
    rw [show u.gcd v=1 from co,Nat.dvd_one] at g
    exact prime.ne_one g
  have residues:S%8=3 ∧ T%8=4:=by
    have tab:∀i j:Fin 8,i.val%2=1 → j.val%2=1 →
        (i.val^2+2*j.val^2)%8=3 ∧ (4*i.val*j.val)%8=4:=by decide +kernel
    have g:=tab ⟨u%8,Nat.mod_lt _ (by decide)⟩ ⟨v%8,Nat.mod_lt _ (by decide)⟩ (by simpa using uo) (by simpa using vo)
    have U:Nat.ModEq 8 u (u%8):=by change u%8=(u%8)%8;simp
    have V:Nat.ModEq 8 v (v%8):=by change v%8=(v%8)%8;simp
    have h:Nat.ModEq 8 S ((u%8)^2+2*(v%8)^2):=(U.pow 2).add ((Nat.ModEq.refl 2).mul (V.pow 2))
    have h2:Nat.ModEq 8 T (4*(u%8)*(v%8)):=((Nat.ModEq.refl 4).mul U).mul V
    exact ⟨Eq.trans h g.1,Eq.trans h2 g.2⟩
  have par:(S+T)%2=1:=by omega
  have ab: (S-T)*(S+T)=p*x^2:=by exact_mod_cast (by simpa only [Nat.cast_sub lt.le,Nat.cast_add,Nat.cast_mul,Nat.cast_pow] using prod : ((S-T:ℕ):ℤ)*(S+T:ℕ)=p*x^2)
  obtain ⟨e,f,r,s,ef,_,_,_,a,b⟩:=coprime_split_square sf (quartic_coprimality lt cop par).2.2.2.2 (by omega) (by omega) ab
  have seven {a e r:ℕ} (res:a%8=7) (fac:a=e*r^2):e%8=7:=by
    have odd:r%2=1:=by
      by_contra! even
      have div:2∣r:=by omega
      have d:2∣a:=fac.symm ▸ dvd_mul_of_dvd_right (dvd_pow div (by decide)) e
      omega
    have sq:r^2%8=1:=by
      rw [Nat.pow_mod]
      have b:=Nat.mod_lt r (by decide : 0<8)
      have o:r%8%2=1:=by omega
      interval_cases r%8 <;> omega
    rwa [fac,Nat.mul_mod,sq,mul_one,Nat.mod_mod] at res
  exact splitWeight e f ef (seven (by omega) a) (seven (by omega) b)

theorem odd_negative_quartic {u v p x:ℕ} (co:u.Coprime v) (uo:u%2=1) (vo:v%2=1)
    (pr:p.Prime) (xp:0<x)
    (eq:(u:ℤ)^4+4*v^4-12*u^2*v^2=p*x^2):False:=by
  apply negative_weight_obstruction co uo vo pr.squarefree _ xp eq
  intro e f prod er fr
  rcases factors_of_prime pr prod with ⟨rfl,_⟩|⟨_,rfl⟩ <;> omega

#print axioms odd_negative_quartic
end PowerfulEuclid.CongruentFilter

