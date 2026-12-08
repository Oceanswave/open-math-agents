import RationalAncestorFloor
import NearSharpFirstFan
namespace MinkowskiSeparation.MixedGrowth.Chords.BirthFan
open OMA.S_oeis_a048820 Set

theorem relax_fan {a b θ z M:ℝ} {t:ℕ} (le:a ≤ b) (h:FirstFanData b θ z M t):
    FirstFanData a θ z M t:=
  ⟨h.theta_pos,h.theta_lt,h.mass_pos,le.trans h.center,h.new_.trans (neg_le_neg le),
    fun k hk=>le.trans (h.old k hk),fun k=>le.trans (h.same k),fun k=>le.trans (h.opposite k)⟩

theorem comparison_fails_ancestors:¬ancestorTrace ancestorFloor trialCenter trialMass 16
    ⟨1-(trialAngle:ℝ),-1,-1⟩ ⟨trialAngle,1,1⟩:=
  impossible_ordered_model (by decide : 0<4)
    (relax_fan (by norm_num [ancestorFloor,comparisonFloor] : (ancestorFloor:ℝ) ≤ comparisonFloor) comparison_model)

theorem counterexample_requires_ancestor_witness {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f)
    (extra:¬(type_of% @OMA.S_oeis_a048820.main)):∃p q:ℕ,2^5716233 < q ∧ p.Coprime q ∧
      (p:ℝ)/q∈Ioo (5/12:ℝ) (3/7) ∧ 170*(q:ℝ)^2*|f ((p:ℝ)/q)-(p:ℝ)/q|<21:=by
  apply below_ordered_ancestor_floor hf
  by_contra h
  apply extra
  exact five_iff_no_reversed_edge.mpr (fun n i edge=>h (integer_row_adjacent.mpr ⟨n,i,edge⟩))

#print axioms comparison_fails_ancestors
#print axioms counterexample_requires_ancestor_witness
#print axioms five_of_ordered_ancestor_floor
end MinkowskiSeparation.MixedGrowth.Chords.BirthFan

