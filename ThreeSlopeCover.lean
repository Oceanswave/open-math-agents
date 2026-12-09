import DescendingThreeSlope
import RationalSecantCover
namespace MinkowskiSeparation.CenterGrowth
open MinkowskiLocalSlopes.Mesh MixedGrowth.Chords Bisection OMA.S_oeis_a048820 Set Filter
open scoped Topology
theorem five_iff_three_secant_covers {C:ℝ} (big:3<C):(type_of% @OMA.S_oeis_a048820.main) ↔
    ∀n m:ℕ,∃S:Finset (ℕ×ℕ),outerBand n⊆⋃v∈S,slopeProbe C m v:=by
  constructor
  · intro five
    exact secant_cover_of_unique (fun rev=>by obtain ⟨n,i,h⟩:=integer_row_adjacent.mp rev;exact (five_iff_no_reversed_edge.mp five n i) h) C
  · intro covers
    apply five_iff_no_reversed_edge.mpr
    intro n i rev
    let hf:=MinkowskiConstruction.exists_question
    obtain ⟨x,seed,fx,⟨u,off⟩,all_⟩:=reverse_three_slope hf (integer_row_adjacent.mpr ⟨n,i,rev⟩)
    obtain ⟨δ,dp,cap⟩:=all_ (C-3) (sub_pos.mpr big)
    obtain ⟨m,small⟩:=exists_nat_one_div_lt dp
    obtain ⟨S,cover_⟩:=covers u m
    have B:x∈outerBand u:=⟨⟨seed.1.le,seed.2.le⟩,fun h=>off (by rw [bracket_endpoints];exact ⟨h.1.le,h.2.le⟩)⟩
    obtain ⟨v,h⟩:=mem_iUnion.mp (cover_ B)
    obtain ⟨_,H⟩:=mem_iUnion.mp h
    unfold slopeProbe at H
    split at H
    next fit=>
      obtain ⟨A,F⟩:=mesh_value hf fit.le
      have P:=cap _ A (H.1.trans small)
      rw [F,show 3+(C-3)=C by ring] at P
      exact (not_lt_of_ge P) H.2
    next=>exact H
#print axioms five_iff_three_secant_covers
end MinkowskiSeparation.CenterGrowth
