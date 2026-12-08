import OMAReductions.R_oeis_a048820_R1_H3_R8_H1_R1
/-! Dyadic iterates through exponent 11,432,464 escape once all lower fixed points have this common prefix. A trapped seed would lie strictly between two lower fixed points. The remaining orbit calculation starts above this exponent. Credit: @Oceanswave. -/
namespace OMA.R_oeis_a048820_R1_H3_R8_H1_R1_H1_R2
open Set OMA.S_oeis_a048820
def H1 : Prop := ∀ f:ℝ→ℝ,IsMinkowskiQuestionMark f → ∀ m k:ℕ,11432464 < m → k%2=1 → (k:ℝ)/2^m∈Ioo (5/12:ℝ) (3/7) → ∃ i:ℕ,1/2^m < |(f^[i]) ((k:ℝ)/2^m)-(k:ℝ)/2^m|
def H2 : Prop := ∀ f:ℝ→ℝ,IsMinkowskiQuestionMark f → ∃ j:ℕ,∀ x∈Ioo (0:ℝ) (1/2),f x=x → (j:ℝ)≤(2:ℝ)^11432464*x ∧ (2:ℝ)^11432464*x≤j+1
def H3 : Prop := ∀ f:ℝ→ℝ,IsMinkowskiQuestionMark f → ∀ H:ℕ,(∃ j:ℕ,∀ x∈Ioo (0:ℝ) (1/2),f x=x → (j:ℝ)≤(2:ℝ)^H*x ∧ (2:ℝ)^H*x≤j+1) → ∀ m k:ℕ,m≤H → k%2=1 → (k:ℝ)/2^m∈Ioo (5/12:ℝ) (3/7) → ∃ i:ℕ,1/2^m < |(f^[i]) ((k:ℝ)/2^m)-(k:ℝ)/2^m|
theorem main : H1 → H2 → H3 → OMA.R_oeis_a048820_R1_H3_R8_H1_R1.H1:=by
  intro late common escape f hf m k _ odd mem
  rcases le_or_gt m 11432464 with early|high
  · exact escape f hf 11432464 (common f hf) m k early odd mem
  · exact late f hf m k high odd mem
end OMA.R_oeis_a048820_R1_H3_R8_H1_R1_H1_R2
