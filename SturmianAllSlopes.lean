import SturmianFiniteRepetition
namespace MinkowskiSeparation.MixedGrowth.Chords.Rotation
namespace Pair
noncomputable def startSmall {α : ℝ} (irr : Irrational α) (pos : 0 < α) (half : α < 1/2) : Pair α := by
  let a:=⌊1/α⌋₊
  have lower:(a:ℝ)*α ≤ 1:=(le_div_iff₀ pos).mp (Nat.floor_le (by positivity))
  have upper:1 < ((a:ℝ)+1)*α:=(div_lt_iff₀ pos).mp (Nat.lt_floor_add_one _)
  have big:2 ≤ a:=Nat.le_floor ((le_div_iff₀ pos).mpr (by norm_num;linarith only [half]))
  have strict:(a:ℝ)*α < 1:=lower.lt_of_ne (fun eq=>
    nonzero_error irr (by omega : 0 < a) 1 (by unfold err;push_cast;linarith only [eq]))
  refine ⟨1,a,0,1,by decide,by omega,?_,?_,?_,?_⟩
  · left;simp
  all_goals simp only [err,Nat.cast_one,Int.cast_zero,Int.cast_one,one_mul,sub_zero]
  · exact mul_neg_of_pos_of_neg pos (by linarith only [strict])
  · rw [abs_of_pos pos,abs_of_neg (by linarith only [strict])]
    linarith only [upper]
  · rw [abs_of_pos pos];linarith only [half]

noncomputable def reflect {α : ℝ} (v : Pair α) : Pair (1-α) := by
  have mirror (q : ℕ) (p : ℤ) : err (1-α) q ((q:ℤ)-p)= -err α q p:=by
    unfold err;push_cast;ring
  refine ⟨v.q,v.r,(v.q:ℤ)-v.p,(v.r:ℤ)-v.b,v.positive,v.ascending,?_,?_,?_,?_⟩
  · rcases v.unit with h|h
    · right;linear_combination -h
    · left;linear_combination -h
  · simpa only [mirror,neg_mul_neg] using v.opposite
  · simpa only [mirror,abs_neg] using v.shrinking
  · simpa only [mirror,abs_neg] using v.small

theorem initial_pair {α : ℝ} (irr : Irrational α) (pos : 0 < α) (one : α < 1) :
    ∃ v : Pair α, v.q=1 := by
  rcases lt_trichotomy α (1/2) with small|equal|large
  · exact ⟨startSmall irr pos small,rfl⟩
  · exact False.elim (irr.ne_rational 1 2 (by norm_num;exact equal))
  · have other : Irrational (1-α):=by
      intro h
      obtain ⟨r,eq⟩:=h
      exact irr ⟨1-r,by push_cast;linarith only [eq]⟩
    let v:=startSmall other (sub_pos.mpr one) (by linarith only [large])
    have h:∃ w : Pair (1-(1-α)),w.q=1:=⟨reflect v,rfl⟩
    rwa [show 1-(1-α)=α by ring] at h

noncomputable def iterate {α : ℝ} (irr : Irrational α) (w : Pair α) : ℕ → Pair α
  | 0=>w
  | n+1=>(iterate irr w n).next irr
end Pair

/-- Every intercept and every irrational slope has a long repeated factor within the same finite horizon. -/
theorem all_slopes_repeat {α : ℝ} (irr : Irrational α) (lo : 0 < α) (hi : α < 1)
    (β : ℝ) (C : ℕ) : repeatWithin (digit α β) C (400*(C+3)) := by
  obtain ⟨base,unit⟩:=Pair.initial_pair irr lo hi
  let v:=Pair.iterate irr base
  refine schedule_repeat _ (fun k=>(v k).q) (fun k=>hit α β (v k).q (v k).p) C unit
    (fun k=>(v k).ascending) ?_ (fun k=>copy_block α β (v k).q (v k).p)
    (fun k=>same_times (v k)) (fun k=>neighboring_times irr (v k))
  intro k
  let w:=v k
  change w.q+w.coefficient*w.r=w.r+w.q ∨ 2*w.r+w.q ≤ w.q+w.coefficient*w.r
  rcases (w.coeff_pos).eq_or_lt with eq|lt
  · left;rw [←eq,one_mul,Nat.add_comm]
  · right
    have h:=Nat.mul_le_mul_right w.r (show 2 ≤ w.coefficient by omega)
    omega

#print axioms all_slopes_repeat
end MinkowskiSeparation.MixedGrowth.Chords.Rotation

