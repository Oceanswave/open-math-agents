import PrimitiveHypotenuseCover
namespace PowerfulEuclid.CongruentFilter

theorem coprime_split_square {m k A B:ℕ} (sf:Squarefree m) (co:A.Coprime B)
    (ap:0<A) (bp:0<B) (eq:A*B=m*k^2):
    ∃ e f r s:ℕ,e*f=m ∧ r*s=k ∧ 0<r ∧ 0<s ∧ A=e*r^2 ∧ B=f*s^2:=by
  obtain ⟨e,r,ep,rp,ea,se⟩:=Nat.sq_mul_squarefree_of_pos ap
  obtain ⟨f,s,fp,sp,eb,ss⟩:=Nat.sq_mul_squarefree_of_pos bp
  rw [mul_comm] at ea eb
  have da:e∣A:=⟨_,ea.symm⟩
  have db:f∣B:=⟨_,eb.symm⟩
  have sf':Squarefree (e*f):=(Nat.squarefree_mul (Nat.Coprime.of_dvd da db co)).mpr ⟨se,ss⟩
  have mul:(e*f)*(r*s)^2=m*k^2:=by rw [←eq,←ea,←eb];ring
  have match_:e*f=m:=by
    apply squarefree_match sf' sf
    apply remove_square (t:=r*s) (by positivity)
    refine ⟨m*k,?_⟩
    calc
      _=m*((e*f)*(r*s)^2):=by ring
      _=_:=by rw [mul];ring
  rw [match_] at mul
  have en:=Nat.mul_left_cancel (n:=m) (Nat.pos_of_ne_zero sf.ne_zero) mul
  have same:r*s=k:=by nlinarith only [en,Nat.zero_le (r*s),Nat.zero_le k]
  exact ⟨e,f,r,s,match_,same,rp,sp,ea.symm,eb.symm⟩

/-- Factors of the common difference determine the outer square. -/
theorem progression_factors {b x y z w:ℕ} (bp:0<b) (sf:Squarefree (2*b)) (odd:b%2=1)
    (xp:0<x) (zp:0<z) (co:y.Coprime x) (lo:z^2+2*b*x^2=y^2) (hi:y^2+2*b*x^2=w^2):
    ∃e f r s:ℕ,e*f=2*b ∧ 2*(r*s)=x ∧ 0<r ∧ 0<s ∧
      let A:=e*r^2;let B:=f*s^2;w^2=(A+B)^2+4*A*B:=by
  obtain ⟨xe,yo,zo,wo⟩:=progression_parity odd co lo hi
  let A:=(y-z)/2
  let B:=(y+z)/2
  let k:=x/2
  have yp:z<y:=by nlinarith [show 0<2*b*x^2 by positivity]
  have e1:A+B=y:=by dsimp[A,B];omega
  have e2:A+z=B:=by dsimp[A,B];omega
  have X:2*k=x:=by dsimp[k];omega
  have ap:0<A:=by dsimp[A];omega
  have bp':0<B:=by omega
  have eq:A*B=(2*b)*k^2:=by
    rw [←e1,←X,←e2] at lo
    rw [←e2]
    nlinarith only [lo]
  have prim:A.Coprime B:=by
    apply Nat.coprime_of_dvd
    intro p pp pa pd
    have py:p∣y:=e1 ▸ dvd_add pa pd
    have pz:p∣z:=(Nat.dvd_add_iff_right pa).mpr (e2 ▸ pd)
    have py2:p∣y^2:=dvd_pow py (by decide)
    have pz2:p∣z^2:=dvd_pow pz (by decide)
    have pm:p∣2*b*x^2:=(Nat.dvd_add_iff_right pz2).mpr (lo ▸ py2)
    have c:y.Coprime (2*b*x^2):=(numerator_coprime sf co lo).symm.mul_right (co.pow_right 2)
    have d:=Nat.dvd_gcd py pm
    rw [show y.gcd (2*b*x^2)=1 from c,Nat.dvd_one] at d
    exact pp.ne_one d
  obtain ⟨e,f,r,s,ef,rs,rp,sp,ea,eb⟩:=coprime_split_square sf prim ap bp' eq
  refine ⟨e,f,r,s,ef,rs ▸ X,rp,sp,?_⟩
  dsimp only
  rw [←ea,←eb,e1,←hi,←X]
  nlinarith only [eq]

#print axioms coprime_split_square
#print axioms progression_factors
end PowerfulEuclid.CongruentFilter
