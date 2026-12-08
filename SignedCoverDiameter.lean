import UniformFixedSetHoles
import NearestFixedSigns
namespace MinkowskiSeparation.MixedGrowth.Chords
open MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820 Set

theorem sided_witness_of_hit {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ}
    (unit:x∈Icc (0:ℝ) 1) (fx:f x=x) {Q:ℕ} {dir:Bool} (covered:∃ v,x∈sidedArc f Q dir v):
    ∃ r:ℝ,|x-r| < 1/((Q:ℝ)+1)^2 ∧ (if dir then x < r ∧ r < f r else r < x ∧ f r < r):=by
  obtain ⟨v,hit⟩:=covered
  cases v with
  | inl u=>exact False.elim (fixed_outside_drift hf unit fx u hit)
  | inr v=>
    obtain ⟨p,q⟩:=v
    obtain ⟨large,_,good,side⟩:=signed_conditions.mp hit
    have bound:(Q:ℝ)+1≤(q:ℝ):=by exact_mod_cast large
    have pos:0<(Q:ℝ)+1:=by positivity
    have qp:0<(q:ℝ):=pos.trans_le bound
    refine ⟨(p:ℝ)/q,lt_of_lt_of_le ?_ (one_div_le_one_div_of_le (sq_pos_of_pos pos) (pow_le_pow_left₀ pos.le bound 2)),side⟩
    apply (lt_div_iff₀ (sq_pos_of_pos qp)).mpr
    rwa [mul_comm]

theorem signed_witness_at_fixed {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ}
    (seed:x∈Icc (5/12:ℝ) (3/7)) (fx:f x=x) {Q:ℕ} {dir:Bool} (cover_:signedCover f Q dir):
    ∃ r:ℝ,|x-r| < 1/((Q:ℝ)+1)^2 ∧ (if dir then x < r ∧ r < f r else r < x ∧ f r < r):=by
  exact sided_witness_of_hit hf ⟨by linarith only [seed.1],by linarith only [seed.2]⟩ fx
    ((signed_cover_iff f Q dir).mp cover_ x seed)

theorem directed_drift_bound {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {a b r e:ℝ}
    (az:0≤a) (bo:b≤1) (ar:a≤r) (rb:r≤b) (fa:f a=a) (fb:f b=b) (ep:0<e)
    (left:r < f r → ∀ z∈Icc (f r) b,f z=z → ∃ s:ℝ,|z-s| < e ∧ s < z ∧ f s < s)
    (right:f r < r → ∀ z∈Icc a (f r),f z=z → ∃ s:ℝ,|z-s| < e ∧ z < s ∧ s < f s):
    |f r-r| < e:=by
  have ur:r∈Icc (0:ℝ) 1:=⟨az.trans ar,rb.trans bo⟩
  rcases lt_trichotomy r (f r) with up|eq|dn
  · obtain ⟨z,wz,fz,sgn⟩:=next_positive_zero hf ur.1 bo rb up fb
    have edge:=Orbit.increasing hf ur ⟨ur.1.trans wz.1,wz.2.trans bo⟩ wz.1
    rw [fz] at edge
    obtain ⟨s,close,side⟩:=left up z ⟨edge,wz.2⟩ fz
    have sr:s ≤ r :=by by_contra! gt;exact (not_lt_of_ge (sgn s ⟨gt,side.1⟩)) side.2
    rw [abs_of_pos (sub_pos.mpr up)]
    rw [abs_of_pos (sub_pos.mpr side.1)] at close
    linarith only [sr,edge,close]
  · rwa [eq.symm,sub_self,abs_zero]
  · obtain ⟨z,wz,fz,sgn⟩:=previous_negative_zero hf az ur.2 ar dn fa
    have edge:=Orbit.increasing hf ⟨az.trans wz.1,wz.2.trans ur.2⟩ ur wz.2
    rw [fz] at edge
    obtain ⟨s,close,side⟩:=right dn z ⟨wz.1,edge⟩ fz
    have rs:r ≤ s :=by by_contra! lt;exact (not_lt_of_ge (sgn s ⟨side.1,lt⟩)) side.2
    rw [abs_of_neg (sub_neg.mpr dn),neg_sub]
    rw [abs_of_neg (sub_neg.mpr side.1),neg_sub] at close
    linarith only [rs,edge,close]

theorem covered_between_fixed {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {Q:ℕ}
    (covers:∀ dir:Bool,signedCover f Q dir) {a b r:ℝ}
    (a0:5/12≤a) (b1:b≤3/7) (ar:a≤r) (rb:r≤b) (fa:f a=a) (fb:f b=b):
    |f r-r| < 1/((Q:ℝ)+1)^2:=by
  have az:0≤a:=by linarith only [a0]
  have bo:b≤1:=by linarith only [b1]
  have ur:r∈Icc (0:ℝ) 1:=⟨az.trans ar,rb.trans bo⟩
  have lo:=Orbit.increasing hf ⟨az,ar.trans ur.2⟩ ur ar
  have hi:=Orbit.increasing hf ur ⟨ur.1.trans rb,bo⟩ rb
  rw [fa] at lo
  rw [fb] at hi
  apply directed_drift_bound hf az bo ar rb fa fb (by positivity)
  · intro _ z wz fz
    exact signed_witness_at_fixed hf ⟨a0.trans (lo.trans wz.1),wz.2.trans b1⟩ fz (covers false)
  · intro _ z wz fz
    exact signed_witness_at_fixed hf ⟨a0.trans wz.1,wz.2.trans (hi.trans b1)⟩ fz (covers true)

theorem signed_cover_diameter {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {Q:ℕ}
    (covers:∀ dir:Bool,rationalSignedCover f Q dir) {a b:ℝ} (a0:5/12≤a) (b1:b≤3/7)
    (ab:a < b) (fa:f a=a) (fb:f b=b): (b-a)/64 < 1/((Q:ℝ)+1)^2:=by
  have ua:a∈Icc (0:ℝ) 1:=⟨by linarith only [a0],by linarith only [ab,b1]⟩
  have ub:b∈Icc (0:ℝ) 1:=⟨by linarith only [a0,ab],by linarith only [b1]⟩
  obtain ⟨r,w,_,drift⟩:=fixed_interval_drift hf ua ub ab fa fb
  exact drift.trans_lt (covered_between_fixed hf (fun dir=>(rational_signed_iff hf Q dir).mp (covers dir)) a0 b1 w.1.le w.2.le fa fb)

#print axioms signed_witness_at_fixed
#print axioms covered_between_fixed
#print axioms signed_cover_diameter
end MinkowskiSeparation.MixedGrowth.Chords

