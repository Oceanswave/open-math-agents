import OrbitReduction

/-! Separate the dyadic seeds through mesh exponent 1,000,005 from the remaining orbit problem. Credit: @Oceanswave. -/
namespace OMA.R_oeis_a048820_R1_H3_R8_H1_R1
open Set OMA.S_oeis_a048820
def H1 : Prop := ∀ f : ℝ→ℝ, IsMinkowskiQuestionMark f → ∀ m k : ℕ, 1000005 < m → k%2=1 →
    (k:ℝ)/2^m∈Ioo (5/12:ℝ) (3/7) → ∃ i : ℕ, 1/2^m < |(f^[i]) ((k:ℝ)/2^m)-(k:ℝ)/2^m|

def H2 : Prop := ∀ f : ℝ→ℝ, IsMinkowskiQuestionMark f → ∀ m k : ℕ, m ≤ 1000005 → k%2=1 →
    (k:ℝ)/2^m∈Ioo (5/12:ℝ) (3/7) → ∃ i : ℕ, 1/2^m < |(f^[i]) ((k:ℝ)/2^m)-(k:ℝ)/2^m|

theorem main : H1 → H2 → OMA.R_oeis_a048820_R1_H3_R8.H1 := by
  intro deep finite f hf m k odd mem
  rcases le_or_gt m 1000005 with lo|hi
  · exact finite f hf m k lo odd mem
  · exact deep f hf m k hi odd mem
end OMA.R_oeis_a048820_R1_H3_R8_H1_R1
