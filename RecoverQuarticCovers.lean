import ThreeQuarticCovers
namespace PowerfulEuclid.CongruentFilter

private theorem difference_square (a b:ℕ):
    (max a b-min a b)^2+2*a*b=a^2+b^2:=by
  rcases le_total a b with h|h
  · rw [max_eq_right h,min_eq_left h]
    have eq:b-a+a=b:=Nat.sub_add_cancel h
    nlinarith only [congrArg (fun n:ℕ=>n^2) eq,congrArg (fun n:ℕ=>a*n) eq]
  · rw [max_eq_left h,min_eq_right h]
    have eq:a-b+b=a:=Nat.sub_add_cancel h
    nlinarith only [congrArg (fun n:ℕ=>n^2) eq,congrArg (fun n:ℕ=>b*n) eq]

private theorem build_weighted {p U V b c d x y z w:ℕ} (up:0<U) (uv:U<V)
    (eu:U=2*x^2) (ev:V=b*y^2) (lo:V=U+c*z^2) (hi:V+U=d*w^2) (weight:b*c*d=p):
    represented p:=by
  have diff:V-U=c*z^2:=by omega
  have sq:p*quartic U V=(2*p*x*y*z*w)^2:=by
    unfold quartic;rw [diff,hi,ev,eu,←weight];ring
  obtain ⟨_,_,u,pu,lt,co,_,sq⟩:=reduce_with_bound up uv
    (show IsSquare (p*quartic U V) from ⟨2*p*x*y*z*w,by simpa only [pow_two] using sq⟩)
  exact ⟨u,_,pu,lt,co,sq⟩

theorem represented_of_three_covers {p:ℕ} (pp:0<p) (cover:ThreeCovers p):represented p:=by
  obtain ⟨r,s,z,rp,sp,zp,co,middle|upper|lower⟩:=cover
  · obtain ⟨odd,c⟩:=middle
    let A:=r^2
    let B:=s^2
    let d:=max A B-min A B
    have gap:d^2+2*A*B=A^2+B^2:=difference_square A B
    have neq:A≠B:=by
      intro e
      have e':r=s:=by exact Nat.pow_left_injective (by decide : 2≠0) e
      omega
    have dp:0<d:=by dsimp only [d];omega
    have pro:(r*s)^2=A*B:=by dsimp[A,B];ring
    have cg:A^2+B^2=p*z^2:=by simpa only [A,B,←pow_mul] using c
    apply build_weighted (U:=2*(r*s)^2) (V:=A^2+B^2) (b:=p) (c:=1) (d:=1)
      (x:=r*s) (y:=z) (z:=d) (w:=A+B) (by positivity)
    · rw [pro];nlinarith only [gap,pow_pos dp 2]
    · rfl
    · exact cg
    · rw [pro];linarith only [gap]
    · rw [pro];ring
    · simp
  · obtain ⟨ro,c⟩:=upper
    let A:=r^2
    let B:=2*s^2
    let d:=max A B-min A B
    have eq:d^2+2*A*B=A^2+B^2:=difference_square A B
    have U:2*(2*r*s)^2=4*A*B:=by dsimp [A,B];ring
    have unequal:A≠B:=by
      intro e
      have h:r%2=1:=ro
      have even:2∣r^2:=⟨s^2,e⟩
      have er:=Nat.prime_two.dvd_of_dvd_pow even
      omega
    have pos:0<d:=by dsimp only [d];omega
    apply build_weighted (U:=2*(2*r*s)^2) (V:=(A+B)^2) (b:=1) (c:=1) (d:=p)
      (x:=2*r*s) (y:=A+B) (z:=d) (w:=z) (by positivity)
    · rw [U];nlinarith only [eq,pow_pos pos 2]
    · rfl
    · simp
    · rw [U];nlinarith only [eq]
    · dsimp only [A,B];nlinarith only [c]
    · simp
  · obtain ⟨_,_,c⟩:=lower
    let A:=r^2
    let B:=2*s^2
    let d:=max A B-min A B
    have eq:d^2+2*A*B=A^2+B^2:=difference_square A B
    have U:2*(2*r*s)^2=4*A*B:=by dsimp [A,B];ring
    have val:A^2+B^2=p*z^2+6*A*B:=by dsimp only [A,B];nlinarith only [c]
    apply build_weighted (U:=2*(2*r*s)^2) (V:=d^2) (b:=1) (c:=p) (d:=1)
      (x:=2*r*s) (y:=d) (z:=z) (w:=A+B) (by positivity)
    · rw [U];nlinarith only [eq,val,Nat.mul_pos pp (pow_pos zp 2)]
    · rfl
    · simp
    · rw [U];nlinarith only [eq,val]
    · rw [U];nlinarith only [eq]
    · simp

theorem three_quartics_iff {p:ℕ} (pr:p.Prime) (one:p%8=1) (large:41≤p):
    represented p ↔ ThreeCovers p:=⟨prime_rep_gives_cover pr one large,represented_of_three_covers pr.pos⟩

#print axioms represented_of_three_covers
#print axioms three_quartics_iff
end PowerfulEuclid.CongruentFilter

