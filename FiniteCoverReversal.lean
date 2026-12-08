import RationalForbiddenIntervals
namespace MinkowskiSeparation.MixedGrowth.Chords
open MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820 Set

def rationalCoverAt (f:ℝ→ℝ) (Q:ℕ):Prop:=
  ∀ x∈Icc (5/12:ℝ) (3/7),∃ p q:ℕ,Q < q ∧ p≤q ∧ x∈forbiddenInterval f p q

theorem reverse_of_uncovered {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {Q:ℕ} {x:ℝ}
    (seed:x∈Icc (5/12:ℝ) (3/7)) (avoid:∀ p q:ℕ,Q < q → p≤q → x∉forbiddenInterval f p q):
    reversedRow := by
  have unit:x∈Icc (0:ℝ) 1:=⟨by linarith only [seed.1],by linarith only [seed.2]⟩
  have irr:Irrational x:=by
    by_contra rat
    obtain ⟨p,q,large,fit,hit⟩:=rational_center_large (f:=f) unit rat Q
    exact avoid p q large fit hit
  have noL:x≠5/12:=by intro eq;apply irr;exact ⟨(5/12:ℚ),by push_cast;exact eq.symm⟩
  have noR:x≠3/7:=by intro eq;apply irr;exact ⟨(3/7:ℚ),by push_cast;exact eq.symm⟩
  have in_:x∈Ioo (5/12:ℝ) (3/7):=⟨seed.1.lt_of_ne noL.symm,seed.2.lt_of_ne noR⟩
  obtain ⟨p,q,qbig,_,rseed,small,left⟩:=neighbors_near hf unit irr in_ Q false
  obtain ⟨a,b,bbig,_,sseed,tiny,right⟩:=neighbors_near hf unit irr in_ Q true
  have pq (p q:ℕ) (big:Q < q) (r:(p:ℝ)/q∈Ioo (5/12:ℝ) (3/7)):p≤q:=by
    have qp:0<(q:ℝ):=by exact_mod_cast (show 0<q by omega)
    exact_mod_cast (div_le_one qp).mp (r.2.le.trans (by norm_num))
  change (p:ℝ)/q < x at left
  change x < (a:ℝ)/b at right
  have pos:(p:ℝ)/q < f ((p:ℝ)/q):=by
    by_contra! le
    apply avoid p q qbig (pq p q qbig rseed)
    apply forbidden_of_bad_side (by omega) small
    rcases le.lt_or_eq with h|h
    · exact Or.inr (Or.inl ⟨left.le,h⟩)
    · exact Or.inr (Or.inr h)
  have neg:f ((a:ℝ)/b) < (a:ℝ)/b:=by
    by_contra! le
    apply avoid a b bbig (pq a b bbig sseed)
    apply forbidden_of_bad_side (by omega) tiny
    rcases le.lt_or_eq with h|h
    · exact Or.inl ⟨right.le,h⟩
    · exact Or.inr (Or.inr h.symm)
  exact (row_iff_graph hf).mpr ⟨_,_,rseed.1,left.trans right,sseed.2,pos,neg⟩

theorem no_reverse_iff_covers {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f):
    ¬reversedRow ↔ ∀ Q:ℕ,rationalCoverAt f Q := by
  constructor
  · intro no Q x seed
    by_contra! avoid
    exact no (reverse_of_uncovered hf seed avoid)
  · rintro covers rev
    obtain ⟨n,i,w⟩:=integer_row_adjacent.mp rev
    obtain ⟨x,seed,_,_,Q,law⟩:=descending_approximation_law hf w
    obtain ⟨p,q,large,_,hit⟩:=covers Q x ⟨seed.1.le,seed.2.le⟩
    have small:=forbidden_close (by omega : 0<q) hit
    exact outside_of_inward (law p q large small.le) hit

noncomputable def effectiveInterval (f:ℝ→ℝ) (Q:ℕ) (v:ℕ×ℕ):Set ℝ:=
  if Q < v.2 ∧ v.1≤v.2 then forbiddenInterval f v.1 v.2 else ∅

theorem finite_cover_iff (f:ℝ→ℝ) (Q:ℕ):
    rationalCoverAt f Q ↔ ∃ S:Finset (ℕ×ℕ),Icc (5/12:ℝ) (3/7)⊆⋃ v∈S,effectiveInterval f Q v := by
  constructor
  · intro cover_
    apply isCompact_Icc.elim_finite_subcover
    · intro v;unfold effectiveInterval;split
      · exact open_forbidden f _ _
      · exact isOpen_empty
    · intro x seed
      obtain ⟨p,q,big,fit,near⟩:=cover_ x seed
      apply mem_iUnion.mpr
      exact ⟨(p,q),by simpa only [effectiveInterval,if_pos (And.intro big fit)] using near⟩
  · rintro ⟨S,all_⟩ x seed
    obtain ⟨v,h⟩:=mem_iUnion.mp (all_ seed)
    obtain ⟨_,hit⟩:=mem_iUnion.mp h
    unfold effectiveInterval at hit
    split at hit <;> rename_i g
    · exact ⟨v.1,v.2,g.1,g.2,hit⟩
    · exact False.elim hit

theorem no_reverse_iff_finite_covers {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f):
    ¬reversedRow ↔ ∀ Q:ℕ,∃ S:Finset (ℕ×ℕ),Icc (5/12:ℝ) (3/7)⊆⋃ v∈S,effectiveInterval f Q v := by
  rw [no_reverse_iff_covers hf]
  exact forall_congr' (finite_cover_iff f)

#print axioms reverse_of_uncovered
#print axioms no_reverse_iff_covers
#print axioms finite_cover_iff
#print axioms no_reverse_iff_finite_covers
end MinkowskiSeparation.MixedGrowth.Chords

