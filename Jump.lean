import ResidualLean

namespace MinkowskiMidpoints

/-- The target values at both endpoints are strictly inside dyadic
subinterval j of length 2^(-k), in coordinates relative to the current cell. -/
def inside (k j : ℕ) (v : Residual) : Prop :=
  0<v.t ∧ 0<v.u ∧
  (j:ℤ)*v.t < 2^k*(-v.d) ∧ 2^k*(-v.d) < (j+1:ℤ)*v.t ∧
  (j:ℤ)*v.u < 2^k*(-v.e) ∧ 2^k*(-v.e) < (j+1:ℤ)*v.u

private theorem first_left {s j : ℕ} {v : Residual} (box : inside (s+1) j v) (before : j<2^s) :
    tickR [v]=[leftR v] ∧ inside s j (leftR v) := by
  obtain ⟨t,u,al,ah,bl,bh⟩ := box
  have p : (0:ℤ)<2^s := by positivity
  have jj : (j:ℤ)+1≤2^s := by exact_mod_cast before
  have ht := mul_le_mul_of_nonneg_right jj t.le
  have hu := mul_le_mul_of_nonneg_right jj u.le
  have zt := mul_nonneg (Int.natCast_nonneg j) t.le
  have zu := mul_nonneg (Int.natCast_nonneg j) u.le
  rw [pow_succ] at al ah bl bh
  have ld : 0≤2*v.d+v.t := by
    by_contra! neg
    nlinarith [mul_nonpos_of_nonneg_of_nonpos p.le neg.le]
  have ed : 0<2*v.e+v.u := by
    by_contra! neg
    nlinarith [mul_nonpos_of_nonneg_of_nonpos p.le neg]
  have dn : v.d<0 := by
    by_contra! z
    nlinarith [mul_nonneg p.le z]
  have en : v.e<0 := by
    by_contra! z
    nlinarith [mul_nonneg p.le z]
  have l : keepR (leftR v)=true := by simp [keepR,leftR,ld,show 2*(v.d+v.e)≤0 by omega]
  have r : keepR (rightR v)=false := by simp [keepR,rightR,not_le.mpr ed]
  constructor
  · simp [tickR,l,r]
  · dsimp [inside,leftR]
    exact ⟨t,by omega,by nlinarith,by nlinarith,by nlinarith,by nlinarith⟩

private theorem first_right {s j : ℕ} {v : Residual} (box : inside (s+1) j v)
    (after : 2^s≤j) (cap : j<2^(s+1)) :
    tickR [v]=[rightR v] ∧ inside s (j-2^s) (rightR v) := by
  obtain ⟨t,u,al,ah,bl,bh⟩ := box
  have p : (0:ℤ)<2^s := by positivity
  have jj : (2:ℤ)^s≤j := by exact_mod_cast after
  have ht := mul_le_mul_of_nonneg_right jj t.le
  have hu := mul_le_mul_of_nonneg_right jj u.le
  rw [pow_succ] at al ah bl bh
  have ed : 2*v.e+v.u<0 := by
    by_contra! neg
    nlinarith [mul_nonneg p.le neg]
  have ld : 2*v.d+v.t<0 := by
    by_contra! neg
    nlinarith [mul_nonneg p.le neg]
  have l : keepR (leftR v)=false := by simp [keepR,leftR,not_le.mpr ld]
  have top : (j:ℤ)+1≤2^(s+1) := by exact_mod_cast cap
  rw [pow_succ] at top
  have th := mul_le_mul_of_nonneg_right top t.le
  have uh := mul_le_mul_of_nonneg_right top u.le
  have dt : 0≤v.d+v.t := by
    by_contra! bad
    nlinarith [mul_nonpos_of_nonneg_of_nonpos p.le bad.le]
  have eu : 0≤v.e+v.u := by
    by_contra! bad
    nlinarith [mul_nonpos_of_nonneg_of_nonpos p.le bad.le]
  have r : keepR (rightR v)=true := by simp [keepR,rightR,ed.le];omega
  constructor
  · simp [tickR,l,r]
  · dsimp [inside,rightR]
    rw [Nat.cast_sub after]
    push_cast
    exact ⟨by omega,u,by nlinarith,by nlinarith,by nlinarith,by nlinarith⟩


/-- Follow the next s binary digits of a dyadic ordinate. -/
def descendR : ℕ → ℕ → Residual → Residual
  | 0,_,v => v
  | s+1,j,v => if j<2^s then descendR s j (leftR v)
    else descendR s (j-2^s) (rightR v)

theorem jump_single (n k j : ℕ) {v : Residual}
    (single : rowsR n=[v]) (bound : j<2^k) (box : inside k j v) :
    rowsR (n+k)=[descendR k j v] := by
  induction k generalizing n j v with
  | zero => exact single
  | succ s ih =>
    rw [show n+(s+1)=(n+1)+s by omega]
    by_cases low : j<2^s
    · obtain ⟨step,next⟩ := first_left box low
      have atn : rowsR (n+1)=[leftR v] := by rw [rowsR,single,step]
      simpa only [descendR,if_pos low] using ih (n+1) j atn low next
    · obtain ⟨step,next⟩ := first_right box (by omega) bound
      have atn : rowsR (n+1)=[rightR v] := by rw [rowsR,single,step]
      rw [pow_succ] at bound
      simpa only [descendR,if_neg low] using ih (n+1) (j-2^s) atn (by omega) next

end MinkowskiMidpoints
