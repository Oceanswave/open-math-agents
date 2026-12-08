import FixedContactExcluded
import RegisterOccupancyDecision
import ComputableFixedSet
namespace MinkowskiSeparation.Bisection.Occupancy
open Set OMA.S_oeis_a048820 MixedGrowth.Chords MinkowskiLocalSlopes.Mesh

theorem has_search_result {k j:ℕ} (sub:cell k j⊆cell 16 27549) (fit:j<2^k):
    ∃ t:ℕ,(findBracket t (encode (mesh k j)) || extinct t (encode (mesh k j)))=true:=by
  let hf:=MinkowskiConstruction.exists_question
  by_cases h:∃x∈cell k j,MinkowskiConstruction.minkowski x=x
  · obtain ⟨x,hx,fx⟩:=h
    obtain ⟨t,d⟩:=find_at_crossing hf sub fit hx fx (no_fixed_contact hf (unit (sub hx)) fx)
    exact ⟨t,by simp [d]⟩
  · obtain ⟨t,d⟩:=(no_sound_iff hf sub fit).mpr (fun x hx fx=>h ⟨x,hx,fx⟩)
    exact ⟨t,by simp [d]⟩

namespace SeedNode
theorem index_lt (v:SeedNode):v.index<2^v.level:=by
  have p:0<(2:ℝ)^v.level:=by positivity
  have loc:(v.index:ℝ)/2^v.level∈cell v.level v.index:=
    ⟨le_rfl,div_le_div_of_nonneg_right (by linarith) p.le⟩
  have half:=unit (v.insideSeed loc)
  have lim:(v.index:ℝ)/2^v.level<1:=by linarith only [half.2]
  have i: (v.index:ℝ)<2^v.level:=by simpa using (div_lt_iff₀ p).mp lim
  exact_mod_cast i

def containsFixed (v:SeedNode):Bool:=
  findBracket (Nat.find (has_search_result v.insideSeed v.index_lt)) (encode (mesh v.level v.index))

theorem containsFixed_iff {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) (v:SeedNode):
    v.containsFixed=true ↔ ∃x∈cell v.level v.index,f x=x:=by
  let t:=Nat.find (has_search_result v.insideSeed v.index_lt)
  have stop:=Nat.find_spec (has_search_result v.insideSeed v.index_lt)
  change (findBracket t _ || extinct t _)=true at stop
  rw [Bool.or_eq_true] at stop
  constructor
  · exact find_sound hf t _ _ v.index_lt
  · rintro ⟨x,hx,fx⟩
    exact stop.resolve_right (fun dead=>(no_sound_iff hf v.insideSeed v.index_lt).mp ⟨t,dead⟩ x hx fx)

#print axioms containsFixed_iff
end SeedNode
end MinkowskiSeparation.Bisection.Occupancy

