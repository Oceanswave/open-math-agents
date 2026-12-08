import TwoSidedFiniteCriterion
open private TwoLowerContacts.middle from NativeTwoContacts
namespace MinkowskiSeparation.MixedGrowth.Chords
open OMA.S_oeis_a048820 Set

theorem compact_zeros {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {a b:ℝ}
    (az:0≤a) (bo:b≤1):IsCompact (Icc a b ∩ {x:ℝ | f x=x}):=by
  have dom:Icc a b⊆Icc (0:ℝ) 1:=fun _ m=>⟨az.trans m.1,m.2.trans bo⟩
  have cont:ContinuousOn (fun x=>f x-x) (Icc a b):=(hf.1.mono dom).sub continuousOn_id
  have eq:Icc a b ∩ {x:ℝ | f x=x}=Icc a b ∩ (fun x=>f x-x) ⁻¹' ({0}:Set ℝ):=by ext; simp [sub_eq_zero]
  rw [eq]
  exact isCompact_Icc.of_isClosed_subset (cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left

theorem next_positive_zero {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {r b:ℝ}
    (rz:0≤r) (bo:b≤1) (rb:r≤b) (pos:r < f r) (fb:f b=b):
    ∃ z∈Icc r b,f z=z ∧ ∀ t∈Ioo r z,t≤f t:=by
  obtain ⟨z,hz,least⟩:=(compact_zeros hf rz bo).exists_isLeast
    (show (Icc r b ∩ {x:ℝ|f x=x}).Nonempty from ⟨b,⟨rb,le_rfl⟩,fb⟩)
  refine ⟨z,hz.1,hz.2,?_⟩
  intro t wt;by_contra! neg
  obtain ⟨v,w,fv⟩:=TwoLowerContacts.middle hf rz (wt.2.le.trans (hz.1.2.trans bo)) wt.1 (Or.inr ⟨pos,neg⟩)
  have h:=least (show v∈Icc r b ∩ {x:ℝ | f x=x} from ⟨⟨w.1.le,w.2.le.trans (wt.2.le.trans hz.1.2)⟩,fv⟩)
  exact (not_le_of_gt (w.2.trans wt.2)) h

theorem previous_negative_zero {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {a r:ℝ}
    (az:0≤a) (ro:r≤1) (ar:a≤r) (neg:f r < r) (fa:f a=a):
    ∃ z∈Icc a r,f z=z ∧ ∀ t∈Ioo z r,f t≤t:=by
  obtain ⟨z,hz,greatest⟩:=(compact_zeros hf az ro).exists_isGreatest
    (show (Icc a r ∩ {x:ℝ|f x=x}).Nonempty from ⟨a,⟨le_rfl,ar⟩,fa⟩)
  refine ⟨z,hz.1,hz.2,?_⟩
  intro t wt;by_contra! pos
  obtain ⟨v,w,fv⟩:=TwoLowerContacts.middle hf (az.trans (hz.1.1.trans wt.1.le)) ro wt.2 (Or.inr ⟨pos,neg⟩)
  have h:=greatest (show v∈Icc a r ∩ {x:ℝ | f x=x} from ⟨⟨hz.1.1.trans (wt.1.le.trans w.1.le),w.2.le⟩,fv⟩)
  exact (not_le_of_gt (wt.1.trans w.1)) h

#print axioms compact_zeros
#print axioms next_positive_zero
#print axioms previous_negative_zero
end MinkowskiSeparation.MixedGrowth.Chords

