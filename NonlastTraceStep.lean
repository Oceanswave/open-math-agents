import FastSelectedCutoff
namespace MinkowskiSeparation.MixedGrowth.Chords.Rotation.Rauzy
open TraceBracket
noncomputable section

def retainedMagnitude (v:TraceBracket):ℝ:=if v.contracting then upperMagnitude v else lowerMagnitude v

theorem same_update_size (i:ℕ) (same:(stage (i+1)).contracting=(stage i).contracting):
    retainedMagnitude (stage i)/4 < newMagnitude (stage i):=by
  let v:=stage i
  have s:=step_magnitude (i+1)
  have p:=selected_rate_signs (i+1)
  have p2:=selected_rate_signs (i+2)
  change (if v.next.contracting then _ else _) at s
  change (v.next.contracting=v.contracting) at same
  change 0<rate v.next.a v.next.m ∧ rate v.next.b v.next.n<0 at p
  change 0<rate v.next.next.a v.next.next.m ∧ rate v.next.next.b v.next.next.n<0 at p2
  change retainedMagnitude v/4<newMagnitude v
  by_cases side:v.contracting=true
  · have next_:v.next.contracting=true:=same.trans side
    rw [if_pos next_] at s
    have drop:=s.2.1
    change upperMagnitude v.next < lowerMagnitude v.next-lowerMagnitude v.next.next at drop
    have pos:0<lowerMagnitude v.next.next:=neg_pos.mpr p2.2
    have left:0<upperMagnitude v.next:=p.1
    have cmp:upperMagnitude v.next/4 < lowerMagnitude v.next:=by linarith only [drop,pos,left]
    rw [next,if_pos side] at cmp p
    simpa only [retainedMagnitude,side,if_true,newMagnitude,abs_of_neg p.2,upperMagnitude,lowerMagnitude] using cmp
  · have next_:¬v.next.contracting=true:=fun e=>side (same ▸ e)
    rw [if_neg next_] at s
    have drop:=s.2.1
    change lowerMagnitude v.next/4 < upperMagnitude v.next-upperMagnitude v.next.next at drop
    have pos:0<upperMagnitude v.next.next:=p2.1
    have cmp:lowerMagnitude v.next/4 < upperMagnitude v.next:=by linarith only [drop,pos]
    rw [next,if_neg side] at cmp p
    simpa only [retainedMagnitude,side,Bool.false_eq_true,if_false,newMagnitude,abs_of_pos p.1,upperMagnitude,lowerMagnitude] using cmp

theorem retained_rate_gap (i:ℕ):
    1/(4*(2:ℝ)^(retainedLength (stage i))) ≤ retainedMagnitude (stage i):=by
  obtain ⟨up,dn⟩:=parent_rate_gaps i
  by_cases yes:(stage i).contracting=true
  · simpa only [retainedLength,retainedMagnitude,yes,if_true,upperMagnitude] using up
  · simpa only [retainedLength,retainedMagnitude,yes,Bool.false_eq_true,if_false,lowerMagnitude] using dn

theorem retained_length_big (i:ℕ):5 ≤ retainedLength (stage i):=by
  have law:=(stage_refines i).invariants
  unfold retainedLength
  split <;> first | exact law.mp | exact law.np

theorem nonlast_gap (i:ℕ) (same:(stage (i+1)).contracting=(stage i).contracting):
    2/(4:ℝ)^(retainedLength (stage i)+1) < newMagnitude (stage i):=by
  let b:=retainedLength (stage i)
  have p:32 ≤ (2:ℝ)^b:=by exact_mod_cast (Nat.pow_le_pow_right (by decide : 0<2) (retained_length_big i))
  have pos:0<(2:ℝ)^b:=by positivity
  have rel:(4:ℝ)^(b+1)=4*((2:ℝ)^b)^2:=by rw [pow_succ,show (4:ℝ)=2^2 by norm_num,←pow_mul, Nat.mul_comm 2 b,pow_mul];ring
  have cmp:2/(4:ℝ)^(b+1) ≤ (1/(4*(2:ℝ)^b))/4:=by
    rw [rel, div_div]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith only [mul_nonneg (sub_nonneg.mpr p) pos.le,pos]
  exact cmp.trans_lt ((div_le_div_of_nonneg_right (retained_rate_gap i) (by norm_num)).trans_lt (same_update_size i same))

#print axioms same_update_size
#print axioms nonlast_gap
end
end MinkowskiSeparation.MixedGrowth.Chords.Rotation.Rauzy

