import OMAReductions.R_oeis_a048820_R1_H3_R17_H2_R1
/-! Upper projective support excludes rational ordinates. Rational approximation of the remaining ordinates then excludes fixed contacts. Credit: @Oceanswave. -/
namespace OMA.R_oeis_a048820_R1_H3_R17_H2_R1_H1_R1
def H1 : Prop := ∀ f:ℝ→ℝ,OMA.S_oeis_a048820.IsMinkowskiQuestionMark f → ∀ z L:ℝ,0<z → 0<L → (∀ r:ℝ,0≤r → f (r/(1+r))-f (z/(1+z))≤L*(r-z)) →  Irrational (f (z/(1+z))) → ∀ B:ℕ,∃ (p:ℤ) (q:ℕ),B<q ∧ (q:ℝ)*((q:ℝ)^2*|(f (z/(1+z)))-p/q|)^200<1
def H2 : Prop := ∀ f:ℝ→ℝ,OMA.S_oeis_a048820.IsMinkowskiQuestionMark f → ∀ z L:ℝ,0<z → 0<L → (∀ r:ℝ,0≤r → f (r/(1+r))-f (z/(1+z))≤L*(r-z)) →  Irrational (f (z/(1+z)))
def H3 : Prop := ∀ x:ℝ,(∃ c:ℝ,0<c ∧ ∀ p:ℤ,∀ q:ℕ,0<q → c≤(q:ℝ)^2*|x-p/q|) → ¬(∀ B:ℕ,∃ (p:ℤ) (q:ℕ),B<q ∧ (q:ℝ)*((q:ℝ)^2*|x-p/q|)^200<1)
theorem main : H1 → H2 → H3 → OMA.R_oeis_a048820_R1_H3_R17_H2_R1.H1 := by
  intro approx irr exclude f hf z L zp lp line bad
  exact False.elim (exclude _ bad (approx f hf z L zp lp line (irr f hf z L zp lp line)))
end OMA.R_oeis_a048820_R1_H3_R17_H2_R1_H1_R1
