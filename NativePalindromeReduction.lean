import NativeSturmianReduction
/-! Test mechanical factors at possible fixed contacts using only palindromes of record lengths. Credit: @Oceanswave. -/
namespace OMA.R_oeis_a048820_R1_H3_R17_H1_R1_H2_R2_H1_R1
open Set OMA.S_oeis_a048820
def H1 : Prop := ∀ f:ℝ→ℝ,IsMinkowskiQuestionMark f → ∀ x∈Ioo (5/12:ℝ) (3/7), f x=x → (IsLocalMax (fun t=>f t-t) x ∨ IsLocalMin (fun t=>f t-t) x) → let bit:ℕ→Bool:=fun n=>decide (⌊(2:ℝ)^(n+1)*x⌋₊≠2*⌊(2:ℝ)^n*x⌋₊)
  ∀ C:ℕ,∃ T:ℕ,∃ α:ℝ,∃ flip:Bool,∃ P:ℕ→ℤ,Irrational α ∧ 0<α ∧ α<1 ∧ P 0=0 ∧
    (∀ t h:ℕ,t+h≤400*(T+C+3) →
    (∀ i<h,P (t+(i+1))-P (t+i)=P (t+(h-i))-P (t+(h-i-1))) →
    ((∀ r:ℕ,0<r → r<h → (⌈h*α⌉:ℤ)-(h:ℝ)*α < (⌈r*α⌉:ℤ)-(r:ℝ)*α) ∨
      (∀ r:ℕ,0<r → r<h → (h:ℝ)*α-(⌊h*α⌋:ℤ) < (r:ℝ)*α-(⌊r*α⌋:ℤ))) →
    |((P (t+h)-P t:ℤ):ℝ)-(h:ℝ)*α|<1) ∧ ∀ i<400*(T+C+3),P (i+1)-P i=
      if (if flip then !(bit (T+i)) else bit (T+i)) then 0 else 1
def H2 : Prop := ∀ (α:ℝ) (P:ℕ→ℤ) (L:ℕ),P 0=0 →
  ((∃ β∈Ico (0:ℝ) 1,∀ h≤L,⌊β+(h:ℝ)*α⌋=P h) ↔ (∀ t h:ℕ,t+h≤L →
    (∀ i<h,P (t+(i+1))-P (t+i)=P (t+(h-i))-P (t+(h-i-1))) →
    ((∀ r:ℕ,0<r → r<h → (⌈h*α⌉:ℤ)-(h:ℝ)*α < (⌈r*α⌉:ℤ)-(r:ℝ)*α) ∨
      (∀ r:ℕ,0<r → r<h → (h:ℝ)*α-(⌊h*α⌋:ℤ) < (r:ℝ)*α-(⌊r*α⌋:ℤ))) →
    |((P (t+h)-P t:ℤ):ℝ)-(h:ℝ)*α|<1))
lemma bitLaw (d g:Bool) (a b:ℤ) (v:b-a=if (if g then !d else d) then 0 else 1) :
      d=(if g then !(decide (b=a)) else decide (b=a)):=by
    cases d <;> cases g <;> by_cases eq:b=a <;> simp_all <;> omega
theorem main : H1 → H2 → OMA.R_oeis_a048820_R1_H3_R17_H1_R1_H2_R2.H1 := by
  intro geo words f hf x fit fixed contact
  dsimp only
  intro C
  obtain ⟨T,α,flip,P,irr,lo,hi,z,test,inc⟩:=geo f hf x fit fixed contact C
  obtain ⟨β,_,counts⟩:=(words α P _ z).mpr test
  refine ⟨T,α,β,flip,irr,lo,hi,?_⟩
  intro i bound
  rw [counts (i+1) bound,counts i bound.le]
  have h:=inc i bound
  dsimp only at h
  exact bitLaw _ _ _ _ h
end OMA.R_oeis_a048820_R1_H3_R17_H1_R1_H2_R2_H1_R1
#print axioms OMA.R_oeis_a048820_R1_H3_R17_H1_R1_H2_R2_H1_R1.main
