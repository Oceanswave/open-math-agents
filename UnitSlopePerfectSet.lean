import CountableFixedSecants
import Mathlib.Topology.MetricSpace.Perfect
namespace MinkowskiSeparation.CenterGrowth
open MinkowskiLocalSlopes.Mesh MixedGrowth.Chords Bisection OMA.S_oeis_a048820 Set Filter
open scoped Topology

theorem unit_cover_excludes_stable
    (covers:∀n m:ℕ,∃S:Finset (ℕ×ℕ),outerBand n⊆⋃v∈S,slopeProbe 1 m v)
    {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ} (seed:x∈Ioo (5/12:ℝ) (3/7))
    (off:∃u:ℕ,x∉bracket u) {δ:ℝ} (dp:0<δ)
    (cap:∀t∈Icc (0:ℝ) 1,|t-x|<δ → |f t-x|≤|t-x|):False:=by
  obtain ⟨u,off⟩:=off
  obtain ⟨m,small⟩:=exists_nat_one_div_lt dp
  obtain ⟨S,sub⟩:=covers u m
  have B:x∈outerBand u:=⟨⟨seed.1.le,seed.2.le⟩,fun h=>off (by rw [bracket_endpoints];exact ⟨h.1.le,h.2.le⟩)⟩
  obtain ⟨v,h⟩:=mem_iUnion.mp (sub B)
  obtain ⟨_,H⟩:=mem_iUnion.mp h
  unfold slopeProbe at H
  split at H
  next fit=>
    obtain ⟨A,F⟩:=mesh_value hf fit.le
    have P:=cap _ A (H.1.trans small)
    rw [F] at P
    change |levelValue v.1 v.2-x|≤|point v.1 v.2-x| at P
    exact (not_lt_of_ge P) (by simpa only [one_mul] using H.2)
  next=>exact H

theorem lowerFixedSet_closed {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f):IsClosed (lowerFixedSet f):=by
  let clip:=Set.projIcc (0:ℝ) 1 (by norm_num)
  let g:=fun t:ℝ=>f (clip t)-t
  have cont:Continuous g:=(hf.1.restrict.comp continuous_projIcc).sub continuous_id
  have G (t:ℝ) (u:t∈Icc (0:ℝ) 1):g t=f t-t:=by simp [g,clip,Set.projIcc_of_mem _ u]
  have E:lowerFixedSet f=Icc (5/12:ℝ) (3/7) ∩ g ⁻¹' {0}:=by
    ext x
    constructor
    · rintro ⟨⟨l,r⟩,H⟩
      refine ⟨⟨l.le,r.le⟩,?_⟩
      change g x=0
      rw [G _ ⟨by linarith only [l],by linarith only [r]⟩,H,sub_self]
    · rintro ⟨⟨l,r⟩,z⟩
      change g x=0 at z
      rw [G _ ⟨by linarith only [l],by linarith only [r]⟩] at z
      have fx:=sub_eq_zero.mp z
      have W:=mem_cell.mp (Bisection.lower_seed hf
        (show x∈Ioo (0:ℝ) (1/2) from ⟨by linarith only [l],by linarith only [r]⟩) fx)
      norm_num [Located] at W
      exact ⟨⟨by linarith [W.1],by linarith [W.2]⟩,fx⟩
  rw [E]
  exact isClosed_Icc.inter (isClosed_singleton.preimage cont)

theorem five_iff_countable_and_unit_covers {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f):
    (type_of% @OMA.S_oeis_a048820.main) ↔ (lowerFixedSet f).Countable ∧
      ∀n m:ℕ,∃S:Finset (ℕ×ℕ),outerBand n⊆⋃v∈S,slopeProbe 1 m v:=by
  constructor
  · intro five
    have none:¬reversedRow:=fun rev=>by obtain ⟨n,i,h⟩:=integer_row_adjacent.mp rev;exact (five_iff_no_reversed_edge.mp five n i) h
    refine ⟨Set.Subsingleton.countable ?_,secant_cover_of_unique none 1⟩
    intro x X y Y
    by_contra ne
    have two:twoLower f:=(lt_or_gt_of_ne ne).elim (fun h=>⟨x,X.1,y,Y.1,h,X.2,Y.2⟩) (fun h=>⟨y,Y.1,x,X.1,h,Y.2,X.2⟩)
    exact none (integer_row_adjacent.mpr ((two_iff_reversed_edge hf).mp two))
  · rintro ⟨count,covers⟩
    apply five_iff_no_reversed_edge.mpr
    intro n i w
    obtain ⟨x,win,_,off,δ,pos,cap⟩:=reverse_countable_stable hf count (integer_row_adjacent.mpr ⟨n,i,w⟩)
    exact unit_cover_excludes_stable covers hf win off pos cap

theorem perfect_fixed_of_unit_covers {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f)
    (extra:¬(type_of% @OMA.S_oeis_a048820.main))
    (covers:∀n m:ℕ,∃S:Finset (ℕ×ℕ),outerBand n⊆⋃v∈S,slopeProbe 1 m v):
    ∃D:Set ℝ,Perfect D ∧ D.Nonempty ∧ D⊆lowerFixedSet f:=
  exists_perfect_nonempty_of_isClosed_of_not_countable (lowerFixedSet_closed hf)
    (fun count=>extra ((five_iff_countable_and_unit_covers hf).mpr ⟨count,covers⟩))
#print axioms lowerFixedSet_closed
#print axioms five_iff_countable_and_unit_covers
#print axioms perfect_fixed_of_unit_covers
end MinkowskiSeparation.CenterGrowth
