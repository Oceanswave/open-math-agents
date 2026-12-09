import CountableStableCrossing
import SlopeTwoCriterion
namespace MinkowskiSeparation.CenterGrowth
open MinkowskiLocalSlopes.Mesh MixedGrowth.Chords Bisection OMA.S_oeis_a048820 Set

def lowerFixedSet (f:ℝ→ℝ):Set ℝ:={x∈Ioo (5/12:ℝ) (3/7) | f x=x}

theorem reverse_countable_stable {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f)
    (count:(lowerFixedSet f).Countable) (rev:reversedRow):
    ∃x∈Ioo (5/12:ℝ) (3/7),f x=x ∧ (∃u:ℕ,x∉bracket u) ∧ ∃δ:ℝ,0<δ ∧
      ∀t∈Icc (0:ℝ) 1,|t-x|<δ → |f t-x| ≤ |t-x|:=by
  obtain ⟨n,i,w⟩:=integer_row_adjacent.mp rev
  obtain ⟨lo,hi,up,down⟩:=(vertex_comparison hf n i (i+1) w.1.le w.1).mp w.2
  let a:=point n i
  let b:=point n (i+1)
  have ab:a<b:=strict_point_order (Nat.lt_succ_self _) w.1
  have au:a∈Icc (0:ℝ) 1:=(mesh_value hf w.1.le).1
  have bu:b∈Icc (0:ℝ) 1:=(mesh_value hf w.1).1
  let clip:=Set.projIcc (0:ℝ) 1 (by norm_num)
  let g:=fun t:ℝ=>f (clip t)-t
  have cont:Continuous g:=(hf.1.restrict.comp continuous_projIcc).sub continuous_id
  have G (t:ℝ) (u:t∈Icc (0:ℝ) 1):g t=f t-t:=by simp [g,clip,Set.projIcc_of_mem _ u]
  have inside (t:ℝ) (u:t∈Icc a b):t∈Ioo (5/12:ℝ) (3/7):=⟨lo.trans_le u.1,u.2.trans_lt hi⟩
  have unit_ (t:ℝ) (u:t∈Icc a b):t∈Icc (0:ℝ) 1:=⟨au.1.trans u.1,u.2.trans bu.2⟩
  have small:(Icc a b ∩ g ⁻¹' {0}).Countable:=by
    apply count.mono
    intro t h
    refine ⟨inside t h.1,?_⟩
    have z:g t=0:=h.2
    rw [G t (unit_ t h.1)] at z
    exact sub_eq_zero.mp z
  obtain ⟨x,win,fix_,l,r,lx,xr,left,right⟩:=Crossing.countable_zeros_stable cont ab
    ((G a au).symm ▸ sub_pos.mpr up) ((G b bu).symm ▸ sub_neg.mpr down) small
  have X:=inside x ⟨win.1.le,win.2.le⟩
  have U:=unit_ x ⟨win.1.le,win.2.le⟩
  rw [G x U] at fix_
  have fx:f x=x:=sub_eq_zero.mp fix_
  let δ:=min (min (x-l) (r-x)) (min x (1-x))
  have pos:0<δ:=lt_min (lt_min (sub_pos.mpr lx) (sub_pos.mpr xr))
    (lt_min (by linarith [X.1]) (by linarith [X.2]))
  have e1:δ ≤ x-l:=(min_le_left ..).trans (min_le_left ..)
  have e2:δ ≤ r-x:=(min_le_left ..).trans (min_le_right ..)
  have e3:δ ≤ x:=(min_le_right ..).trans (min_le_left ..)
  have e4:δ ≤ 1-x:=(min_le_right ..).trans (min_le_right ..)
  have off:∃u:ℕ,x∉bracket u:=by
    by_contra! all_
    obtain ⟨y,_,yl,yx,_,_,Y,_⟩:=canonical_both_signs hf fx all_ pos
    have L:=left y ⟨by linarith only [yl,e1],yx⟩
    rw [G y ⟨by linarith only [yl,e3],yx.le.trans U.2⟩] at L
    linarith only [Y,L]
  refine ⟨x,X,fx,off,δ,pos,?_⟩
  intro t ut near_
  obtain ⟨L,R⟩:=abs_lt.mp near_
  rcases lt_trichotomy t x with H|H|H
  · have P:=left t ⟨by linarith only [L,e1],H⟩
    rw [G t ut] at P
    have M:=Orbit.increasing hf ut U H.le
    rw [fx] at M
    rw [abs_of_nonpos (sub_nonpos.mpr M),abs_of_nonpos (sub_nonpos.mpr H.le)]
    linarith only [P]
  · simp [H,fx]
  · have P:=right t ⟨H,by linarith only [R,e2]⟩
    rw [G t ut] at P
    have M:=Orbit.increasing hf U ut H.le
    rw [fx] at M
    rw [abs_of_nonneg (sub_nonneg.mpr M),abs_of_nonneg (sub_nonneg.mpr H.le)]
    linarith only [P]
#print axioms reverse_countable_stable
end MinkowskiSeparation.CenterGrowth
