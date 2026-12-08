import OppositeParityQuartic
import QuarticPrimeHeight
namespace PowerfulEuclid.CongruentFilter

theorem squarefree_match {a b:ℕ} (sa:Squarefree a) (sb:Squarefree b) (sq:IsSquare (a*b)):a=b:=by
  have eq:a.primeFactors=b.primeFactors:=by
    ext p
    rw [Nat.mem_primeFactors,Nat.mem_primeFactors]
    constructor
    · rintro ⟨pp,pa,_⟩
      exact ⟨pp,prime_forces_quartic pp sa pa sq,sb.ne_zero⟩
    · rintro ⟨pp,pb,_⟩
      exact ⟨pp,prime_forces_quartic pp sb pb (mul_comm a b ▸ sq),sa.ne_zero⟩
  calc
    a=∏p∈a.primeFactors,p:=(Nat.prod_primeFactors_of_squarefree sa).symm
    _=∏p∈b.primeFactors,p:=by rw [eq]
    _=b:=Nat.prod_primeFactors_of_squarefree sb

theorem remove_square {n t:ℕ} (ht:0<t) (sq:IsSquare (n*t^2)):IsSquare n:=by
  obtain ⟨w,e⟩:=sq
  apply Rat.isSquare_natCast_iff.mp
  refine ⟨(w:ℚ)/t,?_⟩
  have t0:(t:ℚ)≠0:=by exact_mod_cast ht.ne'
  field_simp [t0]
  exact_mod_cast (show n*t^2=w^2 by simpa [pow_two] using e)

def diagonal (A B C D:ℕ):Prop:=∃x y z w:ℕ,0<A*x^2 ∧ 0<C*z^2 ∧
  (A*x^2).Coprime (B*y^2) ∧ A*x^2+C*z^2=B*y^2 ∧ A*x^2+B*y^2=D*w^2

theorem diagonal_iff {b:ℕ} (sf:Squarefree (2*b)):represented b ↔
    ∃A B C D:ℕ,A*B*C*D=2*b ∧ diagonal A B C D:=by
  constructor
  · intro rep
    obtain ⟨u,v,up,uv,co,odd,sq⟩:=normalized_iff.mp rep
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
    have eq:b*quartic u v=((2*b)*(A*B*C*D))*(x*y*z*w)^2:=by
      unfold quartic;rw [←ec,←ed,←ea,←eb];ring
    have cert:=squarefree_match sf fs (remove_square (t:=x*y*z*w) (by positivity) (eq ▸ sq))
    refine ⟨A,B,C,D,cert.symm,x,y,z,w,ea ▸ up,ec ▸ Nat.sub_pos_of_lt uv,?_,?_,?_⟩
    · rwa [ea,eb]
    · rw [ea,eb,ec];omega
    · rw [ea,eb,ed];omega
  · rintro ⟨A,B,C,D,ab,x,y,z,w,up,room,co,plus,dbl⟩
    let u:=A*x^2
    let v:=B*y^2
    have uv:u<v:=by dsimp [u,v];omega
    have c:v-u=C*z^2:=by dsimp[u,v];omega
    have d:v+u=D*w^2:=by dsimp[u,v];omega
    refine ⟨u,v,up,uv,co,2*b*(x*y*z*w),?_⟩
    unfold quartic
    rw [c,d]
    dsimp only [u,v]
    calc
      _ = ((2*b)*(A*B*C*D))*(x*y*z*w)^2:=by ring
      _ = _:=by rw [ab];ring

#print axioms squarefree_match
#print axioms remove_square
#print axioms diagonal_iff
end PowerfulEuclid.CongruentFilter

