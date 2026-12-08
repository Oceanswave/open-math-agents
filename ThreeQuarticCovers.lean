import PrimeNineModSixteen
namespace PowerfulEuclid.CongruentFilter

def ThreeCovers (p:ℕ):Prop:=∃r s z:ℕ,0<r ∧ 0<s ∧ 0<z ∧ r.Coprime s ∧
    (((r+s)%2=1 ∧ r^4+s^4=p*z^2) ∨
      (r%2=1 ∧ r^4+4*s^4+12*r^2*s^2=p*z^2) ∨
      (r%2=1 ∧ s%2=0 ∧ r^4+4*s^4=p*z^2+12*r^2*s^2))

private theorem outer_positive {u x r s:ℕ} (up:0<u) (a:u=2*x^2) (X:2*x^2=8*r^2*s^2):0<r ∧ 0<s:=by
  constructor <;> by_contra! z
  · have h:r=0:=by omega
    have xp:0<2*x^2:=a ▸ up
    rw [X,h] at xp;norm_num at xp
  · have h:s=0:=by omega
    have xp:0<2*x^2:=a ▸ up
    rw [X,h] at xp;norm_num at xp
private theorem middle_cover {p u v x y z w:ℕ} (up:0<u) (uv:u<v) (co:u.Coprime v)
    (odd:(v+u)%2=1) (minus:(v-u)%2=1) (a:u=2*x^2) (b:v=p*y^2)
    (c:v-u=z^2) (d:v+u=w^2):ThreeCovers p:=by
  have cz: z%2=1:=root_odd_of_weight (p:=1) (by simpa using c) minus
  have cw: w%2=1:=root_odd_of_weight (p:=1) (by simpa using d) odd
  have cop: w.Coprime z:=coprime_square_roots (d ▸ c ▸ (quartic_coprimality uv co odd).2.2.2.2.symm)
  have gap:z^2+4*x^2=w^2:=by omega
  have wz:z<w:=by nlinarith only [gap,show z^2<w^2 by omega]
  obtain ⟨A,B,ap,bp,sum,diff,prim,_⟩:=half_sum_difference wz cw cz cop
  have prod:A*B=x^2:=by rw [←sum,←diff] at gap;rw [←diff];nlinarith only [gap]
  obtain ⟨r,s,rp,sp,rs,A',B'⟩:=split_unit_square ap bp prim prod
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
  exact ⟨r,s,y,rp,sp,yp,rs,Or.inl ⟨op,val⟩⟩

private theorem upper_cover {p u v x y z w:ℕ} (up:0<u) (uv:u<v) (co:u.Coprime v)
    (vo:v%2=1) (odd:(v+u)%2=1) (minus:(v-u)%2=1) (a:u=2*x^2) (b:v=y^2)
    (c:v-u=z^2) (d:v+u=p*w^2):ThreeCovers p:=by
  have yo:y%2=1:=root_odd_of_weight (p:=1) (by simpa using b) vo
  have zo:z%2=1:=root_odd_of_weight (p:=1) (by simpa using c) minus
  have wo:w%2=1:=root_odd_of_weight d odd
  have cop:y.Coprime z:=coprime_square_roots (b ▸ c ▸ (quartic_coprimality uv co odd).2.2.1)
  have gap:z^2+2*x^2=y^2:=by omega
  have lt:z<y:=by nlinarith only [show z^2<y^2 by omega]
  obtain ⟨r,s,rs,ro,Y,X⟩:=twice_square_gap lt yo zo cop gap
  have q:r^4+4*s^4+12*r^2*s^2=p*w^2:=by nlinarith only [Y,X,a,b,d]
  obtain ⟨rp,sp⟩:=outer_positive up a X
  exact ⟨r,s,w,rp,sp,by omega,rs,Or.inr (Or.inl ⟨ro,q⟩)⟩

private theorem lower_cover {p u v x y z w:ℕ} (pr:p.Prime) (up:0<u) (uv:u<v) (co:u.Coprime v)
    (vo:v%2=1) (odd:(v+u)%2=1) (minus:(v-u)%2=1) (a:u=2*x^2) (b:v=y^2)
    (c:v-u=p*z^2) (d:v+u=w^2):ThreeCovers p:=by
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
  · obtain ⟨rp,sp⟩:=outer_positive up a X
    exact ⟨r,s,z,rp,sp,by omega,rs,Or.inr (Or.inr ⟨ro,se,q⟩)⟩
  · exact (odd_negative_quartic rs ro so pr (p:=p) (x:=z) (by omega) (by linear_combination iz)).elim

theorem prime_rep_gives_cover {p:ℕ} (pr:p.Prime) (one:p%8=1) (large:41≤p):
    represented p → ThreeCovers p:=by
  have sf:Squarefree (2*p):=(Nat.squarefree_mul ((Nat.coprime_two_left).mpr (Nat.odd_iff.mpr (by omega)))).mpr
    ⟨Nat.prime_two.squarefree,pr.squarefree⟩
  have step:∀v:ℕ,normalAt p v → ThreeCovers p:=by
    intro v
    induction v using Nat.strong_induction_on with
    | h v ih=>
      rintro ⟨u,up,uv,co,odd,sq⟩
      obtain ⟨x,y,z,w,vo,minus,choice⟩:=primitive_prime_assignments pr one sf up uv co odd sq
      rcases choice with ⟨a,b,c,d⟩|⟨a,b,c,d⟩|⟨a,b,c,d⟩|⟨a,b,c,d⟩
      · obtain ⟨V,lt,norm⟩:=principal_descent large up uv a b c d
        exact ih V lt norm
      · exact middle_cover up uv co odd minus a b c d
      · exact lower_cover pr up uv co vo odd minus a b c d
      · exact upper_cover up uv co vo odd minus a b c d
  rintro ⟨u,v,up,uv,co,sq⟩
  obtain ⟨V,_,norm⟩:=normalize_with_bound up uv co sq
  exact step V norm

#print axioms prime_rep_gives_cover
end PowerfulEuclid.CongruentFilter
