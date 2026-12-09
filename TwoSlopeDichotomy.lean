import SlopeTwoCriterion
import FourSlopeDichotomy
namespace MinkowskiSeparation.CenterGrowth
open MinkowskiLocalSlopes.Mesh MinkowskiLocalSlopes.Mesh.Blocks MixedGrowth.Chords Bisection OMA.S_oeis_a048820 Set

theorem five_iff_growth_or_two_slope:(type_of% @OMA.S_oeis_a048820.main) ↔
    ∃f:ℝ→ℝ,IsMinkowskiQuestionMark f ∧ ∀x∈Ioo (5/12:ℝ) (3/7),f x=x →
      (∀N:ℕ,∃m≥N,2^m≤areaPair m (indexAt x m)) ∨
      (∀δ:ℝ,0<δ → ∃t∈Icc (0:ℝ) 1,|t-x|<δ ∧ 2*|t-x| < |f t-x|):=by
  constructor
  · intro five
    let hf:=MinkowskiConstruction.exists_question
    exact ⟨_,hf,fun _ win fx=>Or.inl (cofinal_area_of_five hf five win fx)⟩
  · rintro ⟨f,hf,rule⟩
    apply five_iff_no_reversed_edge.mpr
    intro n i rev
    obtain ⟨x,win,fx,⟨N,A⟩,cap⟩:=reverse_calibrated_with_area hf (integer_row_adjacent.mpr ⟨n,i,rev⟩)
    rcases rule x win fx with H|H
    · obtain ⟨m,late,B⟩:=H N
      exact (not_lt_of_ge B) (A m late)
    · obtain ⟨δ,dp,C⟩:=cap (1/100) (by norm_num)
      obtain ⟨t,u,d,X⟩:=H δ dp
      exact (not_lt_of_ge (by simpa only [show (199/100:ℝ)+1/100=2 by norm_num] using C t u d)) X
#print axioms five_iff_growth_or_two_slope
end MinkowskiSeparation.CenterGrowth
