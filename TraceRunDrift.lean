import TraceRateGap
namespace MinkowskiSeparation.MixedGrowth.Chords.Rotation.Rauzy
open TraceBracket
noncomputable section

def upperMagnitude (v:TraceBracket):ℝ:=rate v.a v.m
def lowerMagnitude (v:TraceBracket):ℝ:= -rate v.b v.n

theorem correction_relative (i:ℕ):
    let v:=stage i
    correction v < (3/4)*upperMagnitude v ∧ correction v < (3/4)*lowerMagnitude v:=by
  let v:=stage i
  obtain ⟨a,b⟩:=parent_rate_gaps i
  have gap:= (small_correction i).2
  have h:=(stage_refines i).invariants
  have m:32≤(2:ℝ)^v.m:=by exact_mod_cast (Nat.pow_le_pow_right (by decide : 0<2) h.mp)
  have n:32≤(2:ℝ)^v.n:=by exact_mod_cast (Nat.pow_le_pow_right (by decide : 0<2) h.np)
  change correction v < 6/(2:ℝ)^(v.m+v.n) at gap
  rw [pow_add] at gap
  have compare (u w:ℝ) (up:0<u) (wp:32≤w):6/(u*w)≤(3/4)*(1/(4*u)):=by
    rw [show (3/4:ℝ)*(1/(4*u))=3/(16*u) by ring]
    apply (div_le_div_iff₀ (mul_pos up (by linarith)) (by positivity)).mpr
    nlinarith only [mul_nonneg (sub_nonneg.mpr wp) up.le]
  have ma:=compare ((2:ℝ)^v.m) ((2:ℝ)^v.n) (by positivity) n
  have mb:=compare ((2:ℝ)^v.n) ((2:ℝ)^v.m) (by positivity) m
  rw [mul_comm ((2:ℝ)^v.n)] at mb
  exact ⟨(gap.trans_le ma).trans_le (mul_le_mul_of_nonneg_left a (by norm_num)),
    (gap.trans_le mb).trans_le (mul_le_mul_of_nonneg_left b (by norm_num))⟩

theorem step_magnitude (i:ℕ):
    let v:=stage i
    if v.contracting then
      upperMagnitude v.next=upperMagnitude v ∧
      upperMagnitude v < lowerMagnitude v-lowerMagnitude v.next ∧
      lowerMagnitude v-lowerMagnitude v.next < (7/4)*upperMagnitude v
    else
      lowerMagnitude v.next=lowerMagnitude v ∧
      lowerMagnitude v/4 < upperMagnitude v-upperMagnitude v.next ∧
      upperMagnitude v-upperMagnitude v.next < lowerMagnitude v:=by
  let v:=stage i
  have add_:=mediant_rate (stage_refines i)
  have pos:0<correction v:=(small_correction i).1
  obtain ⟨a,b⟩:=correction_relative i
  change rate v.numerator v.length=rate v.a v.m+rate v.b v.n+correction v at add_
  change correction v<(3/4)*rate v.a v.m at a
  change correction v<(3/4)*(-rate v.b v.n) at b
  dsimp only
  by_cases yes:v.contracting=true
  · change (stage i).contracting=true at yes
    simp only [yes,if_true,upperMagnitude,lowerMagnitude,next]
    dsimp [v] at add_ pos a b
    exact ⟨trivial,by linarith only [add_,pos],by linarith only [add_,a]⟩
  · change ¬(stage i).contracting=true at yes
    simp only [yes,Bool.false_eq_true,if_false,upperMagnitude,lowerMagnitude,next]
    dsimp [v] at add_ pos a b
    exact ⟨trivial,by linarith only [add_,b],by linarith only [add_,pos]⟩

#print axioms correction_relative
#print axioms step_magnitude
end
end MinkowskiSeparation.MixedGrowth.Chords.Rotation.Rauzy

