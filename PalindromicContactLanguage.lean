import PeriodicForbiddenFactors
namespace MinkowskiSeparation.Swaps.Distortion
open MinkowskiSeparation.Jump MinkowskiSeparation.MixedGrowth MinkowskiSeparation.MixedGrowth.Chords
open MinkowskiSeparation.MixedGrowth.Chords.Rotation.Christoffel
open OMA.S_oeis_a048820 Set

def forbiddenBit (v:List Bool):Bool:=decide (2^(2+v.length)+4 ≤ (trN ((matrixWord v).merge A))^2)
def forbiddenWord (v:List Bool):List Bool:=surrounded v (forbiddenBit v) true

theorem forbidden_size (v:List Bool):(forbiddenWord v).length=5*v.length+12:=by
  simp [forbiddenWord,surrounded,exteriorWord,periodWord];omega

theorem all_palindromic_exclusions {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ}
    (un:x∈Ico (0:ℝ) 1) (fx:f x=x) (nd:Nondyadic x) (peak:IsLocalMax (fun y=>f y-y) x):
    ∃ N:ℕ,∀ j≥N,∀ v:List Bool,v.reverse=v → ¬reads (bit x) j (forbiddenWord v):=by
  obtain ⟨N,good⟩:=forbidden_factors hf un fx nd peak
  refine ⟨N,?_⟩
  intro j late v pal
  let b:=forbiddenBit v
  have same:trN (matrixWord (periodWord v b))=trN ((matrixWord v).merge A):=by
    rw [period_matrix];exact trace_independent v pal _
  apply good j late v b true pal
  rw [same]
  dsimp [b,forbiddenBit]
  by_cases h:2^(2+v.length)+4≤(trN ((matrixWord v).merge A))^2
  · simp [h]
  · simp only [decide_eq_false h, Bool.false_eq_true, ↓reduceIte]
    rcases integer_trace_gap (trN ((matrixWord v).merge A)) (2+v.length) (by omega) with low|high
    · exact low
    · exact False.elim (h high)

#print axioms forbidden_size
#print axioms all_palindromic_exclusions
end MinkowskiSeparation.Swaps.Distortion

