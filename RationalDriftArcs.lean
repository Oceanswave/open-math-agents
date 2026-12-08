import FiniteCoverReversal
import OneSidedFixedBound
import OrbitBracket
namespace MinkowskiSeparation.MixedGrowth.Chords
open MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820 Set
open scoped Topology

noncomputable def driftArc (f:ℝ→ℝ) (r:ℚ):Set ℝ:=
  if (r:ℝ)∈Icc (0:ℝ) 1 then Ioo (r:ℝ) (f r) ∪ Ioo (f r) (r:ℝ) else ∅

theorem open_drift (f:ℝ→ℝ) (r:ℚ):IsOpen (driftArc f r):=by
  unfold driftArc;split
  · exact isOpen_Ioo.union isOpen_Ioo
  · exact isOpen_empty

theorem fixed_outside_drift {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ}
    (unit:x∈Icc (0:ℝ) 1) (fx:f x=x) (r:ℚ):x∉driftArc f r:=by
  intro hit;unfold driftArc at hit
  split at hit <;> rename_i ok
  · rcases hit with ⟨a,b⟩|⟨a,b⟩
    · have h:=Orbit.increasing hf ok unit a.le;rw [fx] at h;exact (not_lt_of_ge h) b
    · have h:=Orbit.increasing hf unit ok b.le;rw [fx] at h;exact (not_lt_of_ge h) a
  · exact hit

theorem drift_covers_nonfixed {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ}
    (u:x∈Ioo (0:ℝ) 1) (ne:f x≠x):∃ r:ℚ,x∈driftArc f r:=by
  have con:ContinuousAt f x:=hf.1.continuousAt (Icc_mem_nhds u.1 u.2)
  rcases lt_or_gt_of_ne ne with down|up
  · have nh:{t:ℝ | f t<x}∈𝓝 x:=con.eventually_lt continuousAt_const down
    obtain ⟨e,ep,ball⟩:=Metric.mem_nhds_iff.mp nh
    have span:x < min (x+e) 1:=lt_min (by linarith only [ep]) u.2
    obtain ⟨r,gt,lt⟩:=exists_rat_btwn span
    have H:=lt_min_iff.mp lt
    have inside:(r:ℝ)∈Metric.ball x e:=by rw [Metric.mem_ball,Real.dist_eq,abs_of_pos (sub_pos.mpr gt)];linarith only [H.1]
    have unit:(r:ℝ)∈Icc (0:ℝ) 1:=⟨(u.1.trans gt).le,H.2.le⟩
    exact ⟨r,by rw [driftArc,if_pos unit];exact Or.inr ⟨ball inside,gt⟩⟩
  · have nh:{t:ℝ | x<f t}∈𝓝 x:=continuousAt_const.eventually_lt con up
    obtain ⟨e,ep,ball⟩:=Metric.mem_nhds_iff.mp nh
    have span:max (x-e) 0 < x:=max_lt (by linarith only [ep]) u.1
    obtain ⟨r,gt,lt⟩:=exists_rat_btwn span
    have H:=max_lt_iff.mp gt
    have inside:(r:ℝ)∈Metric.ball x e:=by rw [Metric.mem_ball,Real.dist_eq,abs_of_neg (sub_neg.mpr lt)];linarith only [H.1]
    have unit:(r:ℝ)∈Icc (0:ℝ) 1:=⟨H.2.le,(lt.trans u.2).le⟩
    exact ⟨r,by rw [driftArc,if_pos unit];exact Or.inl ⟨lt,ball inside⟩⟩

noncomputable def signedArc (f:ℝ→ℝ) (Q:ℕ) (right:Bool) (v:ℕ×ℕ):Set ℝ:=
  let r:=(v.1:ℝ)/v.2
  let w:=1/(v.2:ℝ)^2
  if Q < v.2 ∧ v.1≤v.2 then
    if right then (if r<f r then Ioo (r-w) r else ∅)
    else (if f r<r then Ioo r (r+w) else ∅)
  else ∅

noncomputable def sidedArc (f:ℝ→ℝ) (Q:ℕ) (right:Bool):ℚ⊕(ℕ×ℕ)→Set ℝ
  | .inl r=>driftArc f r
  | .inr v=>signedArc f Q right v

theorem open_sided (f:ℝ→ℝ) (Q:ℕ) (right:Bool) (v:ℚ⊕(ℕ×ℕ)):IsOpen (sidedArc f Q right v):=by
  cases v with
  | inl r=>exact open_drift f r
  | inr v=>change IsOpen (signedArc f Q right v);unfold signedArc;dsimp only;split
           · cases right <;> simp only [Bool.false_eq_true,if_false,if_true] <;> split <;> first | exact isOpen_Ioo | exact isOpen_empty
           · exact isOpen_empty

#print axioms fixed_outside_drift
#print axioms drift_covers_nonfixed
#print axioms open_sided
end MinkowskiSeparation.MixedGrowth.Chords

