import RationalOnlySignedCovers
namespace MinkowskiSeparation.MixedGrowth.Chords
open Set

def driftOutside (f:ℝ→ℝ) (S:Finset ℚ) (a b:ℝ):Prop:=
  ∀ x∈Icc (5/12:ℝ) (3/7),(∃ z∈S,x∈driftArc f z) ∨ x∈Icc a b

theorem drift_jump {f:ℝ→ℝ} {S:Finset ℚ} {a b:ℝ} {c d:ℚ}
    (prior:driftOutside f S a b) (uc:(c:ℝ)∈Icc (0:ℝ) 1) (ud:(d:ℝ)∈Icc (0:ℝ) 1)
    (left:f (c:ℝ)<a) (right:b<f (d:ℝ)):
    driftOutside f (insert c (insert d S)) c d:=by
  intro x seed
  rcases prior x seed with ⟨z,w,hit⟩|in_
  · exact Or.inl ⟨z,by simp [w],hit⟩
  by_cases l:x < (c:ℝ)
  · refine Or.inl ⟨c,by simp,?_⟩
    rw [driftArc,if_pos uc];exact Or.inr ⟨left.trans_le in_.1,l⟩
  by_cases r:(d:ℝ) < x
  · refine Or.inl ⟨d,by simp,?_⟩
    rw [driftArc,if_pos ud];exact Or.inl ⟨r,in_.2.trans_lt right⟩
  exact Or.inr ⟨le_of_not_gt l,le_of_not_gt r⟩

theorem close_drift_chain {f:ℝ→ℝ} {Q:ℕ} {dir:Bool} {u:ℕ×ℕ} {S:Finset ℚ} {a b:ℝ}
    (outside:driftOutside f S a b) (core:Icc a b⊆signedArc f Q dir u):
    ∃ T:Finset (ℚ⊕(ℕ×ℕ)),T.card≤S.card+1 ∧ Icc (5/12:ℝ) (3/7) ⊆ ⋃ v∈T,sidedArc f Q dir v:=by
  classical
  let T:Finset (ℚ⊕(ℕ×ℕ)):=insert (.inr u) (S.image Sum.inl)
  refine ⟨T,?_,?_⟩
  · exact (Finset.card_insert_le ..).trans (Nat.add_le_add_right Finset.card_image_le 1)
  · intro x seed
    rcases outside x seed with ⟨z,w,hit⟩|gap
    · have mem:(Sum.inl z:ℚ⊕(ℕ×ℕ))∈T:=by simp [T,w]
      exact mem_iUnion.mpr ⟨_,mem_iUnion.mpr ⟨mem,hit⟩⟩
    · have mem:(Sum.inr u:ℚ⊕(ℕ×ℕ))∈T:=by simp [T]
      exact mem_iUnion.mpr ⟨_,mem_iUnion.mpr ⟨mem,core gap⟩⟩

#print axioms drift_jump
#print axioms close_drift_chain
end MinkowskiSeparation.MixedGrowth.Chords

