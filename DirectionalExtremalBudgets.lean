import ExtremalRunBudgets
namespace MinkowskiSeparation.MixedGrowth
open MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820 Set Bisection

/-- Select the neighboring cell on the side of the strict exterior sign. -/
theorem sided_neighbor {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ}
    (win:x∈Ioo (5/12:ℝ) (3/7)) (fx:f x=x) (v:Bool)
    (out:if v then RightOuter f x else LeftOuter f x) {n:ℕ} (late:16≤n):
    let i:=address x n; 2^n≤2*meshArea n (if v then i+1 else i-1):=by
  let i:=address x n
  have half:x∈Ioo (0:ℝ) (1/2):=⟨by linarith [win.1],by linarith [win.2]⟩
  obtain ⟨pos,sz,_,_⟩:=outer_indices hf half fx late
  cases v with
  | false=>
    have h:=outer_cell_of_side hf win fx true out n
    have s:=(h.2 late).2
    simp only [if_true] at s
    have R:=h.1.2.2.2.1
    rw [mul_comm (vertex n (address x n)).1] at R
    have eq:address x n-1+1=address x n:=by omega
    apply outer_strip_area (by omega) s
    simpa only [eq,show address x n-1+2=address x n+1 by omega,den] using R
  | true=>
    have h:=outer_cell_of_side hf win fx false out n
    have s:=(h.2 late).2
    simp only [Bool.false_eq_true,if_false] at s
    have L:=h.1.2.2.2.2.1
    rw [mul_comm (vertex n (address x n+1)).1] at L
    exact outer_strip_area_right (by omega) L s

theorem sided_prefix {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ}
    (win:x∈Ioo (5/12:ℝ) (3/7)) (fx:f x=x) (v:Bool)
    (out:if v then RightOuter f x else LeftOuter f x) {n:ℕ} (late:16≤n):
    let p:=pair (bit x) n
    2^n≤2*(if v then p.2 else p.1)*(p.1+p.2):=by
  have half:x∈Ioo (0:ℝ) (1/2):=⟨by linarith [win.1],by linarith [win.2]⟩
  obtain ⟨pos,_,_,_⟩:=outer_indices hf half fx late
  have near:=sided_neighbor hf win fx v out late
  dsimp only at near ⊢
  rw [pair_address half.1.le (by linarith [half.2])]
  let i:=address x n
  cases v with
  | false=>
    have eq:i-1+1=i:=by dsimp[i];omega
    have end_:i-1+2=i+1:=by omega
    have tri:den n (i-1)≤den n i+den n (i+1):=by simpa only [eq,end_] using (denominator_triangle n (i-1)).1
    change 2^n≤2*(den n (i-1)*den n (i-1+1)) at near
    change 2^n≤2*den n i*(den n i+den n (i+1))
    rw [eq,mul_comm (den n (i-1)),←Nat.mul_assoc] at near
    exact near.trans (Nat.mul_le_mul_left _ tri)
  | true=>
    change 2^n≤2*(den n (i+1)*den n (i+2)) at near
    change 2^n≤2*den n (i+1)*(den n i+den n (i+1))
    rw [←Nat.mul_assoc] at near
    exact near.trans (Nat.mul_le_mul_left _ (denominator_triangle n i).2)

theorem exterior_run {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ}
    (win:x∈Ioo (5/12:ℝ) (3/7)) (fx:f x=x) (v:Bool)
    (out:if v then RightOuter f x else LeftOuter f x) {n t:ℕ} (late:16≤n+t)
    (word:∀j<t,bit x (n+j)=v):2^(n+t)≤2*(t+2)*maxDen (bit x) n^2:=by
  have h:=sided_prefix hf win fx v out late
  dsimp only at h
  rw [constant_pair _ _ _ _ word] at h
  let D:=maxDen (bit x) n
  let p:=pair (bit x) n
  have a:p.1≤D:=le_max_left ..;have b:p.2≤D:=le_max_right ..
  have ar:=Nat.mul_le_mul_left t a;have br:=Nat.mul_le_mul_left t b
  have key {k l:ℕ} (one:k≤D) (two:l≤D) (rep:t*k≤t*D) :
      2*k*(k+(l+t*k))≤2*(t+2)*D^2:=by
    have sum:k+(l+t*k)≤(t+2)*D:=by rw [Nat.add_mul];omega
    exact (Nat.mul_le_mul (Nat.mul_le_mul_left _ one) sum).trans_eq (by ring)
  cases v
  · exact h.trans (key a b ar)
  · simp only [if_true] at h
    exact h.trans (by simpa only [Nat.add_comm p.2 (p.1+t*p.2)] using key b a br)

theorem exterior_four_forbidden {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ}
    (win:x∈Ioo (5/12:ℝ) (3/7)) (fx:f x=x) (v:Bool)
    (out:if v then RightOuter f x else LeftOuter f x) {n:ℕ} (late:16≤n+4)
    (low:maxDen (bit x) n^2≤2^n):∃j<4,bit x (n+j)≠v:=by
  by_contra! same
  have h:=exterior_run hf win fx v out late same
  rw [pow_add] at h
  have P:=Nat.two_pow_pos n
  nlinarith only [h,low,P]

#print axioms sided_prefix
#print axioms exterior_run
#print axioms exterior_four_forbidden
end MinkowskiSeparation.MixedGrowth

