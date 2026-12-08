import OrbitReturnThreshold
namespace MinkowskiSeparation.Stern
open MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820 Set MixedGrowth CenterGrowth

theorem parents {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f) {n j : ℕ}
    (depth : 2≤n) (odd : j%2=1) (js : j<2^n) :
    let v:=Orbit.question j (2^n)
    let l:=vertex v.2 (v.1-1)
    let r:=vertex v.2 (v.1+1)
    l.2+r.2=2^n ∧ l.2*j=l.1*2^n+1 ∧ 2^n*r.1=j*r.2+1 := by
  let v:=Orbit.question j (2^n)
  obtain ⟨more,po,sz,_⟩:=all_numerator_code hf odd depth (by omega) js
  change n<v.2 at more;change v.1%2=1 at po;change v.1<2^v.2 at sz
  have mid:vertex v.2 v.1=(j,2^n):=image_row hf depth odd js
  have p:v.1-1+1=v.1:=by omega
  have l:=oriented v.2 (v.1-1) (by omega)
  have r:=oriented v.2 v.1 sz
  rw [p,mid] at l
  rw [mid] at r
  refine ⟨?_,l,r⟩
  change (vertex v.2 (v.1-1)).2+(vertex v.2 (v.1+1)).2=2^n
  let m:=v.2-1
  let i:=v.1/2
  have e:v.2=m+1:=by dsimp[m];omega
  have t:v.1=2*i+1:=by dsimp[i];omega
  have le_:v.1-1=2*i:=by omega
  have re_:v.1+1=2*(i+1):=by omega
  rw [e,t,odd_vertex] at mid
  rw [e,le_,re_,even_vertex,even_vertex]
  exact congrArg Prod.snd mid

theorem denom_one_only_at_end {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f) {n j : ℕ}
    (depth : 2≤n) (odd : j%2=1) (js : j<2^n) (one : forwardDen n j=1) :
    j=1 ∨ j+1=2^n := by
  let v:=Orbit.question j (2^n)
  let a:=(vertex v.2 (v.1-1)).1
  let c:=(vertex v.2 (v.1+1)).1
  obtain ⟨_,left,right⟩:=parents hf depth odd js
  unfold forwardDen at one;dsimp only at one
  split at one
  · change den v.2 (v.1+1)=1 at one
    change 2^n*c=j*den v.2 (v.1+1)+1 at right
    rw [one,mul_one] at right
    have cp:0<c:=by by_contra! h;rw [show c=0 by omega,mul_zero] at right;omega
    have b:=Nat.le_mul_of_pos_right (2^n) cp
    right;omega
  · change den v.2 (v.1-1)=1 at one
    change den v.2 (v.1-1)*j=a*2^n+1 at left
    rw [one,one_mul] at left
    left;by_contra! wrong
    have ap:0<a:=by by_contra! h;rw [show a=0 by omega,zero_mul] at left;omega
    have b:=Nat.le_mul_of_pos_left (2^n) ap
    omega

theorem two_implies_half {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f) {n j : ℕ}
    (depth : 2≤n) (odd : j%2=1) (js : j<2^n) (left : j≠1) (right : j+1≠2^n) :
    let v:=Orbit.question j (2^n)
    normalizedStep f v.2 v.1<1 → normalizedStep f n j<1/2 := by
  have z:=scaled_return_iff hf depth odd js 0
  simp only [pow_zero,div_one,Nat.cast_zero,zero_mul,add_zero] at z
  change normalizedStep f _ _<1 → normalizedStep f n j<1/2
  intro next
  have small:=z.mp next
  have ne:forwardDen n j≠1:=fun e=>(denom_one_only_at_end hf depth odd js e).elim left right
  have pos:=forwardDen_pos n j
  have dp:(2:ℝ)≤forwardDen n j:=by exact_mod_cast (show 2≤forwardDen n j by omega)
  have sp:0≤normalizedStep f n j:=by unfold normalizedStep;positivity
  linarith only [small,mul_le_mul_of_nonneg_right dp sp]

theorem finite_double_exclusion {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f) {n j : ℕ}
    (depth : 2≤n) (odd : j%2=1) (js : j<2^n) (left : j≠1) (right : j+1≠2^n) :
    let v:=Orbit.question j (2^n)
    normalizedStep f v.2 v.1<1 → 11432464<n := by
  let v:=Orbit.question j (2^n)
  change normalizedStep f v.2 v.1<1 → 11432464<n
  intro next
  by_contra! cap
  have half:=two_implies_half hf depth odd js left right next
  have ls:=(global_minima hf depth odd cap js).1.mp half
  have cb:=next_level_bound hf depth odd js 0
  simp only [pow_zero,div_one,zero_mul,add_zero] at cb
  have check:=cb.mp next
  have split (a b:ℕ) (h:foldedRank n j=(a,b)) : n=a ∧ (j=b ∨ j+b=2^n):=by
    have ns:=congrArg Prod.fst h;have ms:=congrArg Prod.snd h
    change n=a at ns;change min j (2^n-j)=b at ms
    exact ⟨ns,by omega⟩
  rcases ls with h|h
  · obtain ⟨rfl,e⟩:=split _ _ h
    norm_num at e
    rcases (show j=7 ∨ j=9 by omega) with rfl|rfl <;> revert check <;> decide +kernel
  · obtain ⟨rfl,e⟩:=split _ _ h
    norm_num at e
    rcases (show j=27 ∨ j=37 by omega) with rfl|rfl <;> revert check <;> decide +kernel

#print axioms parents
#print axioms two_implies_half
#print axioms finite_double_exclusion
end MinkowskiSeparation.Stern

