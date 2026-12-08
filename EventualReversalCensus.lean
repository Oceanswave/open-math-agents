import RecurrentRationalWitness
namespace MinkowskiSeparation.MixedGrowth.Chords
open Set OMA.S_oeis_a048820

theorem five_of_eventual_floor {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) (noc:¬lowerContact f)
    (sep:∃ Q:ℕ,∀ p q:ℕ,Q < q → p.Coprime q → (p:ℝ)/q∈Ioo (5/12:ℝ) (3/7) →
      1/Real.sqrt 29 ≤ (q:ℝ)^2*|f ((p:ℝ)/q)-(p:ℝ)/q|) :
    (unitFixed f).Finite ∧ (unitFixed f).ncard=5 := by
  have no:=no_reversal_of_eventual_floor hf sep
  have all_ (k:ℕ):(reversedEdges (5+k)).card≤0:=by
    have eq:reversedEdges (5+k)=∅:=Finset.eq_empty_iff_forall_notMem.mpr fun j hit=>
      no (integer_row_adjacent.mpr ⟨5+k,j,mem_reversedEdges.mp hit⟩)
    simp [eq]
  obtain ⟨fin,bound⟩:=(census_cap hf noc 0).mpr all_
  have lower:=reversal_lower_card hf fin 0
  exact ⟨fin,by omega⟩

#print axioms five_of_eventual_floor
end MinkowskiSeparation.MixedGrowth.Chords

