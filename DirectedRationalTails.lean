import SignedCoverDiameter
namespace MinkowskiSeparation.MixedGrowth.Chords
open MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820 Set

def rationalTail (f:ℝ→ℝ) (Q:ℕ) (dir:Bool) (l h:ℚ):Prop:=
  ∃ S:Finset (ℚ⊕(ℕ×ℕ)),∀ x∈Icc l h,∃ v∈S,(x:ℝ)∈sidedArc f Q dir v

def effectiveTail (f:ℝ→ℝ) (r y:ℚ):Prop:=
  ∃ Q:ℕ,1/((Q:ℝ)+1)^2≤|(y:ℝ)-r| ∧
    if r < y then rationalTail f Q false y (3/7) else rationalTail f Q true (5/12) y

theorem tail_at_fixed {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {l h:ℚ} {Q:ℕ} {dir:Bool}
    (cover_:rationalTail f Q dir l h) {z:ℝ} (w:z∈Icc (l:ℝ) (h:ℝ)) (unit:z∈Icc (0:ℝ) 1) (fz:f z=z):
    ∃ s:ℝ,|z-s| < 1/((Q:ℝ)+1)^2 ∧ (if dir then z < s ∧ s < f s else s < z ∧ f s < s):=by
  obtain ⟨S,test⟩:=cover_
  have covered:=rational_lifts_finite _ S (fun v _=>sided_rational_boundary hf Q dir v) test w
  obtain ⟨v,hit⟩:=mem_iUnion.mp covered
  obtain ⟨_,in_⟩:=mem_iUnion.mp hit
  exact sided_witness_of_hit hf unit fz ⟨v,in_⟩

theorem fixed_pair_rejects_tail {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {a b:ℝ}
    (a0:5/12≤a) (b1:b≤3/7) (fa:f a=a) (fb:f b=b) {r y:ℚ}
    (w:(r:ℝ)∈Ioo a b) (eq:(y:ℝ)=f (r:ℝ)):¬effectiveTail f r y:=by
  rintro ⟨Q,scale,test⟩
  have az:0≤a:=by linarith only [a0]
  have bo:b≤1:=by linarith only [b1]
  apply (not_lt_of_ge scale)
  rw [eq]
  apply directed_drift_bound hf az bo w.1.le w.2.le fa fb (by positivity)
  · intro up z wz fz
    have sg:r < y:=Rat.cast_lt.mp (eq ▸ up)
    rw [if_pos sg] at test
    apply tail_at_fixed hf test _ _ fz
    · exact ⟨eq ▸ wz.1,by push_cast;exact wz.2.trans b1⟩
    · exact ⟨by linarith only [az,w.1,up,wz.1],wz.2.trans bo⟩
  · intro down z wz fz
    have sg:y < r:=Rat.cast_lt.mp (eq ▸ down)
    rw [if_neg (not_lt_of_gt sg)] at test
    apply tail_at_fixed hf test _ _ fz
    · exact ⟨by push_cast;exact a0.trans wz.1,eq ▸ wz.2⟩
    · exact ⟨az.trans wz.1,by linarith only [wz.2,down,w.2,bo]⟩

theorem pair_has_rational_drift {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {a b:ℝ}
    (ua:a∈Icc (0:ℝ) 1) (ub:b∈Icc (0:ℝ) 1) (ab:a < b) (fa:f a=a) (fb:f b=b):
    ∃ r y:ℚ,(r:ℝ)∈Ioo a b ∧ (y:ℝ)∈Ioo a b ∧ (y:ℝ)=f (r:ℝ) ∧ (b-a)/64≤|(y:ℝ)-r|:=by
  obtain ⟨r,w,h,drift⟩:=fixed_interval_drift hf ua ub ab fa fb
  obtain ⟨y,eq⟩:=rational_value hf ⟨ua.1.trans w.1.le,w.2.le.trans ub.2⟩
  exact ⟨r,y,w,eq ▸ h,eq,eq ▸ drift⟩

theorem tail_from_full_at {f:ℝ→ℝ} {r y:ℚ} {Q:ℕ} (seed:y∈Icc (5/12:ℚ) (3/7))
    (scale:1/((Q:ℝ)+1)^2≤|(y:ℝ)-r|) (full:∀ dir:Bool,rationalSignedCover f Q dir):effectiveTail f r y:=by
  refine ⟨Q,scale,?_⟩
  split
  · obtain ⟨S,test⟩:=full false
    exact ⟨S,fun x w=>test x ⟨seed.1.trans w.1,w.2⟩⟩
  · obtain ⟨S,test⟩:=full true
    exact ⟨S,fun x w=>test x ⟨w.1,w.2.trans seed.2⟩⟩

theorem unique_iff_all_tails {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f):
    ¬twoLower f ↔ ∀ r y:ℚ,r∈Icc 0 1 → y∈Icc (5/12:ℚ) (3/7) → (y:ℝ)=f (r:ℝ) → r≠y → effectiveTail f r y:=by
  constructor
  · intro unique r y _ seed _ ne
    have pos:0 < |(y:ℝ)-r|:=abs_pos.mpr (sub_ne_zero.mpr (fun e=>ne (Rat.cast_inj.mp e.symm)))
    obtain ⟨Q,bound⟩:=exists_nat_one_div_lt pos
    have sqle:(Q:ℝ)+1≤((Q:ℝ)+1)^2:=by nlinarith [Nat.cast_nonneg (α:=ℝ) Q,sq_nonneg (Q:ℝ)]
    exact tail_from_full_at seed ((one_div_le_one_div_of_le (by positivity) sqle).trans bound.le)
      (fun dir=>(rational_signed_iff hf Q dir).mpr ((unique_iff_signed_covers hf).mp unique Q dir))
  · rintro tails ⟨a,wa,b,wb,ab,fa,fb⟩
    have unit {x:ℝ} (w:x∈Ioo (5/12:ℝ) (3/7)):x∈Icc (0:ℝ) 1:=⟨by linarith only [w.1],by linarith only [w.2]⟩
    obtain ⟨r,y,w,h,eq,gap⟩:=pair_has_rational_drift hf (unit wa) (unit wb) ab fa fb
    have r0:r∈Icc (0:ℚ) 1:=⟨by exact_mod_cast (unit wa).1.trans w.1.le,by exact_mod_cast w.2.le.trans (unit wb).2⟩
    have y0:y∈Icc (5/12:ℚ) (3/7):=⟨Rat.cast_le.mp (by push_cast;exact wa.1.le.trans h.1.le : ((5/12:ℚ):ℝ)≤(y:ℝ)),Rat.cast_le.mp (by push_cast;exact h.2.le.trans wb.2.le : (y:ℝ)≤((3/7:ℚ):ℝ))⟩
    have ne:r≠y:=by rintro rfl;rw [sub_self,abs_zero] at gap;linarith only [ab,gap]
    exact fixed_pair_rejects_tail hf wa.1.le wb.2.le fa fb w eq (tails r y r0 y0 eq ne)

#print axioms fixed_pair_rejects_tail
#print axioms pair_has_rational_drift
#print axioms tail_from_full_at
#print axioms unique_iff_all_tails
end MinkowskiSeparation.MixedGrowth.Chords

