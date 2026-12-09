import ThreeSlopeCover
namespace MinkowskiSeparation.CenterGrowth
open MinkowskiLocalSlopes.Mesh MinkowskiLocalSlopes.Mesh.Blocks MixedGrowth.Chords Bisection OMA.S_oeis_a048820 Set

theorem cofinal_area_of_five {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) (five:type_of% @OMA.S_oeis_a048820.main)
    {x:ℝ} (win:x∈Ioo (5/12:ℝ) (3/7)) (fx:f x=x) (N:ℕ):
    ∃m≥N,2^m≤areaPair m (indexAt x m):=by
  obtain ⟨a,fa,branch⟩:=canonical_exists hf
  have aw:=mem_cell.mp (seed 0 (branch 0))
  norm_num [Located] at aw
  have aseed:a∈Ioo (5/12:ℝ) (3/7):=⟨by linarith [aw.1],by linarith [aw.2]⟩
  have eq:x=a:=by
    by_contra neq
    have both:twoLower f:=(lt_or_gt_of_ne neq).elim (fun h=>⟨x,win,a,aseed,h,fx,fa⟩) (fun h=>⟨a,aseed,x,win,h,fa,fx⟩)
    obtain ⟨n,i,rev⟩:=(two_iff_reversed_edge hf).mp both
    exact five_iff_no_reversed_edge.mp five n i rev
  subst a
  have half:x∈Ioo (0:ℝ) (1/2):=⟨by linarith [win.1],by linarith [win.2]⟩
  refine ⟨16+N,by omega,?_⟩
  rw [located_index hf half fx (mem_cell.mp (branch N))]
  have B:=product_large N
  rw [(shape N).1] at B
  exact B

theorem five_iff_growth_or_four_slope:(type_of% @OMA.S_oeis_a048820.main) ↔
    ∃f:ℝ→ℝ,IsMinkowskiQuestionMark f ∧ ∀x∈Ioo (5/12:ℝ) (3/7),f x=x →
      (∀N:ℕ,∃m≥N,2^m≤areaPair m (indexAt x m)) ∨
      (∀δ:ℝ,0<δ → ∃t∈Icc (0:ℝ) 1,|t-x|<δ ∧ 4*|t-x| < |f t-x|):=by
  constructor
  · intro five
    let hf:=MinkowskiConstruction.exists_question
    exact ⟨_,hf,fun _ win fx=>Or.inl (cofinal_area_of_five hf five win fx)⟩
  · rintro ⟨f,hf,rule⟩
    apply five_iff_no_reversed_edge.mpr
    intro n i rev
    obtain ⟨x,win,fx,⟨N,A⟩,cap⟩:=reverse_three_with_area hf (integer_row_adjacent.mpr ⟨n,i,rev⟩)
    rcases rule x win fx with H|H
    · obtain ⟨m,late,B⟩:=H N
      exact (not_lt_of_ge B) (A m late)
    · obtain ⟨δ,dp,C⟩:=cap 1 (by norm_num)
      obtain ⟨t,u,d,X⟩:=H δ dp
      exact (not_lt_of_ge (by simpa only [show (3:ℝ)+1=4 by norm_num] using C t u d)) X
#print axioms cofinal_area_of_five
#print axioms five_iff_growth_or_four_slope
end MinkowskiSeparation.CenterGrowth
