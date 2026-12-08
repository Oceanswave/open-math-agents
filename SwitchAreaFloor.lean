import OrderedOuterDecision
namespace MinkowskiSeparation.MixedGrowth
open MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820 Set Bisection

theorem large_neighbor {n i:ℕ} {side:Bool} (ip:0 < i) (sz:i+2≤2^n)
    (late:16≤n) (outer:outerCell side n i):
    ∃ j:ℕ,j<2^n ∧ (i+1=j ∨ j+1=i) ∧ 2^n≤2*meshArea n j:=by
  have s:=(outer.2 late).2
  cases side with
  | false=>
    simp only [Bool.false_eq_true,if_false] at s
    have L:=outer.1.2.2.2.2.1
    rw [mul_comm (vertex n (i+1)).1] at L
    exact ⟨i+1,by omega,Or.inl rfl,outer_strip_area_right (by omega) L s⟩
  | true=>
    simp only [if_true] at s
    have R:=outer.1.2.2.2.1
    rw [mul_comm (vertex n i).1] at R
    let j:=i-1
    have eq:j+1=i:=by dsimp [j];omega
    refine ⟨j,by omega,Or.inr eq,outer_strip_area (j:=j) (by omega) s ?_⟩
    simpa only [eq,show j+2=i+1 by omega,den] using R

private theorem neighbor_after_change {n i j:ℕ} (sw:i%4=1 ∨ i%4=2) (adj:i+1=j ∨ j+1=i):
    meshArea (n+2) j≤2*meshArea (n+2) i:=by
  let k:=i/4
  let a:=den n k
  let b:=den n (k+1)
  have d0:den (n+2) (4*k)=a:=by
    rw [show 4*k=2*(2*k) by omega,Fourfold.den_even,Fourfold.den_even]
  have d1:den (n+2) (4*k+1)=2*a+b:=by
    rw [show 4*k+1=2*(2*k)+1 by omega,Fourfold.den_mid,Fourfold.den_even,Fourfold.den_mid]
    dsimp only [a,b];omega
  have d2:den (n+2) (4*k+2)=a+b:=by
    rw [show 4*k+2=2*(2*k+1) by omega,Fourfold.den_even,Fourfold.den_mid]
  have d3:den (n+2) (4*k+3)=a+2*b:=by
    rw [show 4*k+3=2*(2*k+1)+1 by omega,Fourfold.den_mid,Fourfold.den_mid,
      show 2*k+1+1=2*(k+1) by omega,Fourfold.den_even];dsimp only [a,b];omega
  have d4:den (n+2) (4*k+4)=b:=by
    rw [show 4*k+4=2*(2*(k+1)) by omega,Fourfold.den_even,Fourfold.den_even]
  have choices:i=4*k+1 ∧ j=4*k ∨ i=4*k+1 ∧ j=4*k+2 ∨ i=4*k+2 ∧ j=4*k+1 ∨ i=4*k+2 ∧ j=4*k+3:=by dsimp [k];omega
  rcases choices with ⟨h,g⟩|⟨h,g⟩|⟨h,g⟩|⟨h,g⟩ <;> unfold meshArea <;> rw [h,g] <;>
    simp only [show 4*k+1+1=4*k+2 by omega,show 4*k+2+1=4*k+3 by omega,
      show 4*k+3+1=4*k+4 by omega,d0,d1,d2,d3,d4] <;> nlinarith

theorem switch_area_floor {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ}
    (win:x∈Ioo (5/12:ℝ) (3/7)) (fx:f x=x) (outer:LeftOuter f x ∨ RightOuter f x)
    {n:ℕ} (late:16≤n+2) (sw:bit x n≠bit x (n+1)):2^(n+2)≤4*rayArea (bit x) (n+2):=by
  have half:x∈Ioo (0:ℝ) (1/2):=⟨by linarith [win.1],by linarith [win.2]⟩
  obtain ⟨ip,sz,_,_⟩:=outer_indices hf half fx late
  obtain ⟨j,_,adj,big⟩: (∃ j:ℕ,j<2^(n+2) ∧ (address x (n+2)+1=j ∨ j+1=address x (n+2)) ∧
      2^(n+2)≤2*meshArea (n+2) j):=by
    rcases outer with l|u
    · exact large_neighbor ip sz late (outer_cell_of_side hf win fx true l (n+2))
    · exact large_neighbor ip sz late (outer_cell_of_side hf win fx false u (n+2))
  have low:address x (n+2)%4=1 ∨ address x (n+2)%4=2:=by
    rw [address_succ half.1.le (n+1),address_succ half.1.le n]
    cases a:bit x n <;> cases b:bit x (n+1) <;> simp_all <;> omega
  have cap:=neighbor_after_change (n:=n) low adj
  rw [address_area_eq half.1.le (by linarith [half.2])]
  omega
#print axioms large_neighbor
#print axioms switch_area_floor
end MinkowskiSeparation.MixedGrowth

