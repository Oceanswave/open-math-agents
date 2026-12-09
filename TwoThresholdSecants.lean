import SecantBandOscillation
namespace MinkowskiSeparation.ChordOscillation
open MinkowskiLocalSlopes.Mesh MinkowskiLocalSlopes.Mesh.Blocks MixedGrowth MixedGrowth.Chords CenterGrowth Bisection OMA.S_oeis_a048820 Set

theorem rational_steep_of_unique {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) (no:∀n i,¬reversedEdge n i)
    {x:ℝ} (win:x∈Ioo (5/12:ℝ) (3/7)) (fx:f x=x) {δ:ℝ} (dp:0<δ):
    ∃t∈Icc (0:ℝ) 1,(∃q:ℚ,(q:ℝ)=t) ∧ |t-x|<δ ∧ (37/10)*|t-x| < |f t-x|:=by
  obtain ⟨a,fa,br⟩:=canonical_exists hf
  have aw:=mem_cell.mp (seed 0 (br 0))
  norm_num [Located] at aw
  have wa:a∈Ioo (5/12:ℝ) (3/7):=⟨by linarith [aw.1],by linarith [aw.2]⟩
  have eq:x=a:=by
    by_contra neq
    have both:twoLower f:=(lt_or_gt_of_ne neq).elim (fun h=>⟨x,win,a,wa,h,fx,fa⟩) (fun h=>⟨a,wa,x,win,h,fa,fx⟩)
    obtain ⟨n,i,rev⟩:=(two_iff_reversed_edge hf).mp both
    exact no n i rev
  subst a
  obtain ⟨n,i,fit,d,g⟩:=canonical_rational_steep hf fx br dp
  exact ⟨point n i,(mesh_value hf fit).1,⟨((vertex n i).1:ℚ)/(vertex n i).2,by simp [point]⟩,d,g⟩

theorem five_iff_two_thresholds:(type_of% @OMA.S_oeis_a048820.main) ↔ ∃f:ℝ→ℝ,IsMinkowskiQuestionMark f ∧
    ∀x∈Ioo (5/12:ℝ) (3/7),f x=x →
      (∀δ:ℝ,0<δ → ∃t∈Icc (0:ℝ) 1,(∃q:ℚ,(q:ℝ)=t) ∧ |t-x|<δ ∧ (37/10)*|t-x| < |f t-x|) ∨
      (∃δ:ℝ,0<δ ∧ ∀t∈Icc (0:ℝ) 1,t≠x → |t-x|<δ → 27*|t-x| < 100*|f t-x|):=by
  constructor
  · intro five
    let hf:=MinkowskiConstruction.exists_question
    exact ⟨_,hf,fun _ win fx=>Or.inl (fun _ dp=>rational_steep_of_unique hf (five_iff_no_reversed_edge.mp five) win fx dp)⟩
  · rintro ⟨f,hf,rule⟩
    apply five_iff_no_reversed_edge.mpr
    intro n i rev
    obtain ⟨x,win,fx,flat,cap⟩:=reversing_flat_and_bounded hf (integer_row_adjacent.mpr ⟨n,i,rev⟩)
    rcases rule x win fx with steep|floor_
    · obtain ⟨δ,dp,B⟩:=cap (1/100) (by norm_num)
      obtain ⟨t,U,_,d,g⟩:=steep δ dp
      linarith only [g,B t U d,abs_nonneg (t-x)]
    · obtain ⟨δ,dp,B⟩:=floor_
      obtain ⟨t,U,ne,d,g⟩:=flat δ dp
      exact (not_lt_of_ge g) (B t U ne d)
#print axioms rational_steep_of_unique
#print axioms five_iff_two_thresholds
end MinkowskiSeparation.ChordOscillation
