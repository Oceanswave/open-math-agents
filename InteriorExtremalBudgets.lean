import DirectionalExtremalBudgets
namespace MinkowskiSeparation.MixedGrowth
open MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820 Set Bisection

theorem sibling_budget {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ}
    (win:x∈Ioo (5/12:ℝ) (3/7)) (fx:f x=x) (v:Bool)
    (out:if v then RightOuter f x else LeftOuter f x) {n:ℕ} (late:16≤n+1) (move:bit x n=(!v)):
    let p:=pair (bit x) n; 2^(n+1)≤2*(if v then p.2 else p.1)*(p.1+p.2):=by
  have xp:0≤x:=by linarith [win.1]
  have near:=sided_neighbor hf win fx v out late
  dsimp only at near ⊢
  rw [pair_address xp (by linarith [win.2])]
  rw [address_succ xp n,move] at near
  let i:=address x n
  cases v with
  | false=>
    change 2^(n+1)≤2*meshArea (n+1) (2*i+1-1) at near
    rw [Nat.add_sub_cancel,meshArea,Fourfold.den_even,Fourfold.den_mid,←Nat.mul_assoc] at near
    exact near
  | true=>
    change 2^(n+1)≤2*meshArea (n+1) (2*i+0+1) at near
    rw [Nat.add_zero,meshArea,Fourfold.den_mid,show 2*i+1+1=2*(i+1) by omega,Fourfold.den_even,
      mul_comm (den n i+den n (i+1)),←Nat.mul_assoc] at near
    exact near

theorem interior_run {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ}
    (win:x∈Ioo (5/12:ℝ) (3/7)) (fx:f x=x) (v:Bool)
    (out:if v then RightOuter f x else LeftOuter f x) {n t:ℕ} (late:16≤n+t+1)
    (word:∀j<t+1,bit x (n+j)=(!v)):
    2^(n+t+1)≤2*(t+1)*(t+2)*maxDen (bit x) n^2:=by
  have h:=sibling_budget hf win fx v out late (word t (by omega))
  dsimp only at h
  rw [constant_pair _ _ _ _ (fun j hj=>word j (by omega))] at h
  let D:=maxDen (bit x) n
  let p:=pair (bit x) n
  have a:p.1≤D:=le_max_left ..;have b:p.2≤D:=le_max_right ..
  have key {a b:ℕ} (A:a≤D) (B:b≤D) :
      2*(a+t*b)*(a+t*b+b)≤2*(t+1)*(t+2)*D^2:=by
    have mult:=Nat.mul_le_mul_left t B
    have k:a+t*b≤(t+1)*D:=by rw [Nat.add_mul];omega
    have l:a+t*b+b≤(t+2)*D:=by rw [Nat.add_mul];omega
    exact (Nat.mul_le_mul (Nat.mul_le_mul_left 2 k) l).trans_eq (by ring)
  cases v with
  | false=>exact h.trans (key a b)
  | true=>
    simp only [Bool.not_true,Bool.false_eq_true,if_false,if_true] at h
    exact h.trans (by simpa only [Nat.add_comm (p.2+t*p.1) p.1] using key b a)

theorem interior_seven_forbidden {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ}
    (win:x∈Ioo (5/12:ℝ) (3/7)) (fx:f x=x) (v:Bool)
    (out:if v then RightOuter f x else LeftOuter f x) {n:ℕ} (late:16≤n+7)
    (low:maxDen (bit x) n^2≤2^n):∃j<7,bit x (n+j)≠(!v):=by
  by_contra! h
  have A:=interior_run hf win fx v out (t:=6) (by omega) h
  rw [show n+6+1=n+7 by omega,pow_add] at A
  have pp:=Nat.two_pow_pos n
  nlinarith only [low,A,pp]

#print axioms sibling_budget
#print axioms interior_run
#print axioms interior_seven_forbidden
end MinkowskiSeparation.MixedGrowth

