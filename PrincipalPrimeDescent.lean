import PrimeKernelAssignments
namespace PowerfulEuclid.CongruentFilter

def normalAt (p v:ℕ):Prop:=∃u:ℕ,0<u ∧ u<v ∧ u.Coprime v ∧ (v+u)%2=1 ∧ IsSquare (p*quartic u v)

theorem normalize_with_bound {b u v:ℕ} (up:0<u) (uv:u<v) (co:u.Coprime v) (sq:IsSquare (b*quartic u v)):
    ∃ V:ℕ,V≤v ∧ normalAt b V:=by
  by_cases odd:(v+u)%2=1
  · exact ⟨v,le_rfl,u,up,uv,co,odd,sq⟩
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
  refine ⟨d,by dsimp[d];omega,a,by omega,by omega,cop,by omega,square_four (scale ▸ sq)⟩

theorem reduce_with_bound {p A B:ℕ} (ap:0<A) (ab:A<B) (sq:IsSquare (p*quartic A B)):
    ∃V:ℕ,V≤B ∧ normalAt p V:=by
  let g:=A.gcd B
  let a:=A/g
  let b:=B/g
  have gp:0<g:=Nat.gcd_pos_of_pos_left _ ap
  have ga:a*g=A:=Nat.div_mul_cancel (Nat.gcd_dvd_left A B)
  have gb:b*g=B:=Nat.div_mul_cancel (Nat.gcd_dvd_right A B)
  have apos:0<a:=by
    apply Nat.pos_of_ne_zero
    intro z
    have e:0=A:=by simpa only [z,zero_mul] using ga
    omega
  have lt:a<b:=by
    apply (Nat.mul_lt_mul_right gp).mp
    rwa [ga,gb]
  have eq:p*quartic A B=(p*quartic a b)*(g^2)^2:=by
    unfold quartic
    rw [←ga,←gb,←Nat.sub_mul];ring
  obtain ⟨V,small,ok⟩:=normalize_with_bound apos lt (Nat.coprime_div_gcd_div_gcd gp) (remove_square (by positivity : 0<g^2) (eq ▸ sq))
  exact ⟨V,small.trans (Nat.div_le_self ..),ok⟩

/-- When the even first factor has squarefree part 2p, the two outer roots produce a smaller parameter. -/
theorem principal_descent {p u v x y z w:ℕ} (bound:41≤p) (up:0<u) (uv:u<v)
    (a:u=2*p*x^2) (b:v=y^2) (c:v-u=z^2) (d:v+u=w^2):
    ∃ V:ℕ,V<v ∧ normalAt p V:=by
  have lo:z^2+u=v:=by omega
  have hi:v+u=w^2:=d
  have wz:z<w:=by nlinarith only [show z^2<w^2 by omega]
  have xp:0<x:=by
    by_contra! zero
    have h:x=0:=by omega
    simp only [h,zero_pow (by decide : 2≠0),mul_zero] at a
    omega
  have big:6≤y:=by
    have base:1≤x^2:=pow_pos xp _
    have h:=Nat.mul_le_mul (show 82≤2*p by omega) base
    by_contra! small
    have e:=Nat.mul_le_mul (show y≤5 by omega) (show y≤5 by omega)
    nlinarith only [h,e,a,b,uv]
  let A:=w-z
  let D:=w+z
  let B:=D+2*y
  have add:A+z=w:=by dsimp[A];omega
  have pos:0<A:=by dsimp[A];omega
  have ab:A<B:=by dsimp[A,B,D];omega
  have q:p*quartic A B=(4*p*x*B)^2:=by
    have ht:A*D=4*p*x^2:=by dsimp[D];rw [←add] at hi ⊢;nlinarith only [hi,lo,a]
    have sq:A^2+D^2=(2*y)^2:=by dsimp[D];rw [←add] at hi ⊢;nlinarith only [hi,lo,b]
    have diff:(B-A)*(B+A)=2*D*B:=by
      have e:B-A+A=B:=Nat.sub_add_cancel ab.le
      have eq:(B-A)*(B+A)+A^2=B^2:=by nth_rw 2 [←e];nlinarith only [congrArg (fun n:ℕ=>n^2) e,congrArg (fun n:ℕ=>n*A) e]
      dsimp[B] at eq ⊢
      nlinarith only [eq,sq]
    unfold quartic
    calc
      _=2*p*A*B*((B-A)*(B+A)):=by ring
      _=(4*p*x*B)^2:=by rw [diff];linear_combination (4*p*B^2)*ht
  obtain ⟨V,cap,holds⟩:=reduce_with_bound pos ab ⟨4*p*x*B,by simpa only [pow_two] using q⟩
  have wbound:w<2*y:=by nlinarith only [hi,b,uv,sq_nonneg y]
  have zbound:z<y:=by nlinarith only [lo,b,up]
  have cap':B<v:=by
    dsimp[B,D]
    have step:=Nat.mul_le_mul_right y big
    nlinarith only [wbound,zbound,step,b]
  exact ⟨V,cap.trans_lt cap',holds⟩

#print axioms normalize_with_bound
#print axioms reduce_with_bound
#print axioms principal_descent
end PowerfulEuclid.CongruentFilter
