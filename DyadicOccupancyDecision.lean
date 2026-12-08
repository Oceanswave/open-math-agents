import DyadicOccupancy
import FullFiveEquivalence
namespace MinkowskiSeparation.Bisection.Occupancy
open OMA.S_oeis_a048820 Set MixedGrowth.Chords

theorem halts (test : finiteRepeatTest) {k j : ℕ} (sub : cell k j⊆cell 16 27549) :
    ∃ n : ℕ,(hitAt k j n || emptyAt k j n)=true := by
  let hf:=MinkowskiConstruction.exists_question
  by_cases found:∃ x∈cell k j,MinkowskiConstruction.minkowski x=x
  · obtain ⟨x,h,eq⟩:=found
    obtain ⟨n,good⟩:=(hit_complete hf test sub h eq).exists
    exact ⟨n,by simp [good]⟩
  · obtain ⟨n,good⟩:=(empty_iff hf sub).mpr (fun x h eq=>found ⟨x,h,eq⟩)
    exact ⟨n,by simp [good]⟩

def occupied (test : finiteRepeatTest) (k j : ℕ) (sub : cell k j⊆cell 16 27549) : Bool :=
  hitAt k j (Nat.find (halts test sub))

theorem occupied_iff {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f) (test : finiteRepeatTest)
    (k j : ℕ) (sub : cell k j⊆cell 16 27549) :
    occupied test k j sub=true ↔ ∃ x∈cell k j,f x=x := by
  let n:=Nat.find (halts test sub)
  have yes : (hitAt k j n || emptyAt k j n)=true:=Nat.find_spec (halts test sub)
  constructor
  · intro h;exact hit_sound hf sub h
  · rintro ⟨x,w,fx⟩
    change hitAt k j n=true
    simp only [Bool.or_eq_true] at yes
    rcases yes with h|e
    · exact h
    · exact False.elim ((empty_iff hf sub).mp ⟨n,e⟩ x w fx)

#print axioms halts
#print axioms occupied_iff
end MinkowskiSeparation.Bisection.Occupancy

