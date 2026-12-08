import TraceLogDeterminant
namespace MinkowskiSeparation.MixedGrowth.Chords.Rotation.Rauzy
open TraceBracket
noncomputable section

def remainingDrift (L:ℕ):ℝ:=12*((L:ℝ)+1)/(2:ℝ)^L

theorem drift_difference (L:ℕ):
    remainingDrift L-remainingDrift (L+1)=6*(L:ℝ)/(2:ℝ)^L:=by
  unfold remainingDrift;rw [pow_succ,Nat.cast_add_one];ring

theorem drift_antitone:Antitone remainingDrift:=by
  apply antitone_nat_of_succ_le
  intro L
  have h:=drift_difference L
  have k:0≤6*(L:ℝ)/(2:ℝ)^L:=by positivity
  linarith

theorem determinant_tail_bound (i:ℕ):
    |logDet (stage i)-logDet (stage 0)|≤remainingDrift 11-remainingDrift (stage i).length:=by
  induction i with
  | zero=>change |logDet (stage 0)-logDet (stage 0)|≤remainingDrift 11-remainingDrift 11;simp
  | succ i ih=>
    let v:=stage i
    have tr:|logDet v.next-logDet (stage 0)|≤|logDet v.next-logDet v|+|logDet v-logDet (stage 0)|:=
      abs_sub_le _ _ _
    have side:=determinant_step i
    change |logDet v.next-logDet v|≤(v.length:ℝ)*correction v at side
    have cap:=mul_le_mul_of_nonneg_left (small_correction i).2.le (Nat.cast_nonneg v.length (α:=ℝ))
    change (v.length:ℝ)*correction v≤(v.length:ℝ)*(6/(2:ℝ)^v.length) at cap
    rw [show (v.length:ℝ)*(6/(2:ℝ)^v.length)=6*(v.length:ℝ)/(2:ℝ)^v.length by ring,←drift_difference] at cap
    have le_:remainingDrift v.next.length≤remainingDrift (v.length+1):=drift_antitone (next_length (stage_refines i))
    change |logDet v-logDet (stage 0)|≤remainingDrift 11-remainingDrift v.length at ih
    change |logDet v.next-logDet (stage 0)|≤remainingDrift 11-remainingDrift v.next.length
    linarith only [tr,side,cap,le_,ih]

theorem determinant_bounds (i:ℕ):
    1/5<logDet (stage i) ∧ logDet (stage i)≤logDet (stage 0)+9/128:=by
  have b:=determinant_tail_bound i
  have num:remainingDrift 11=9/128:=by norm_num [remainingDrift]
  have nonneg:0≤remainingDrift (stage i).length:=by unfold remainingDrift;positivity
  rw [abs_le,num] at b
  constructor <;> linarith only [b.1,b.2,nonneg,initial_determinant]

#print axioms stage_product_growth
#print axioms selected_energies
#print axioms small_correction
#print axioms mediant_rate
#print axioms determinant_tail_bound
#print axioms determinant_bounds
end
end MinkowskiSeparation.MixedGrowth.Chords.Rotation.Rauzy

