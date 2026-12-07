import MatrixJump
namespace MinkowskiMidpoints
open private MinkowskiMidpoints.first_left MinkowskiMidpoints.first_right from Jump

def pathOf (s j : ℕ) : JPath :=
  if h : s≤1 then (if j=0 then .left else .right) else
    let t:=s/2
    .join (pathOf (s-t) (j/2^t)) (pathOf t (j%2^t))
termination_by s
decreasing_by all_goals omega

theorem pathOf_data (s j : ℕ) (hs : 0<s) (hj : j<2^s) :
    (pathOf s j).size=s ∧ (pathOf s j).idx=j := by
  rw [pathOf]
  split
  next h =>
    have e : s=1 := by omega
    subst s
    have e : j=0 ∨ j=1 := by norm_num at hj; omega
    rcases e with e|e <;> subst j <;> decide
  next h =>
    let t:=s/2
    have ht : 0<t := by dsimp [t];omega
    have st : t<s := by dsimp [t];omega
    have sv : s-t<s := by omega
    have splitP : 2^s=(2:ℕ)^(s-t)*2^t := by rw [←pow_add,Nat.sub_add_cancel st.le]
    have pos : 0<(2:ℕ)^t := by positivity
    have hi : j/2^t<2^(s-t) := (Nat.div_lt_iff_lt_mul pos).mpr (splitP ▸ hj)
    have low := pathOf_data t (j%2^t) ht (Nat.mod_lt _ pos)
    have high := pathOf_data (s-t) (j/2^t) (by omega) hi
    change (pathOf (s-t) (j/2^t)).size+(pathOf t (j%2^t)).size=s ∧
      (pathOf (s-t) (j/2^t)).idx*2^(pathOf t (j%2^t)).size+(pathOf t (j%2^t)).idx=j
    rw [high.1,low.1,high.2,low.2,Nat.sub_add_cancel st.le,Nat.mul_comm]
    exact ⟨rfl,Nat.div_add_mod _ _⟩
termination_by s

theorem fast_jump (n s j : ℕ) (v : Residual)
    (pos : 0<s) (hi : j<2^s) (start : rowsR n=[v]) (box : inside s j v) :
    rowsR (n+s)=[(pathOf s j).mat.act s j v] := by
  obtain ⟨h,k⟩ := pathOf_data s j pos hi
  simpa only [h,k] using jump_matrix n (pathOf s j) v start (by rwa [h,k])

theorem singleton_interval (n s j : ℕ) (v : Residual) (hi : j<2^s) (start : rowsR n=[v])
    (box : inside s j v) : ∀ i ≤ s, (rowsR (n+i)).length=1 := by
  induction s generalizing n j v with
  | zero =>
    intro i h
    have z : i=0 := by omega
    simp [z,start]
  | succ s ih =>
    intro i bound
    cases i with
    | zero => simpa using congrArg List.length start
    | succ i =>
      rw [show n+(i+1)=(n+1)+i by omega]
      by_cases low : j<2^s
      · obtain ⟨step,next⟩ := MinkowskiMidpoints.first_left box low
        exact ih (n+1) j (leftR v) low (by rw [rowsR,start,step]) next i (by omega)
      · obtain ⟨step,next⟩ := MinkowskiMidpoints.first_right box (by omega) hi
        rw [pow_succ] at hi
        exact ih (n+1) (j-2^s) (rightR v) (by omega) (by rw [rowsR,start,step]) next i (by omega)

end MinkowskiMidpoints
