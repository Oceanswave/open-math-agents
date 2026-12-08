import OMAReductions.R_oeis_a048820_R1_H3_R17
/-! A fixed contact supplies a badly approximable ordinate on the upper concave envelope in projective coordinates. Long repetitions there obstruct bad approximation. Credit: @Oceanswave. -/
namespace OMA.R_oeis_a048820_R1_H3_R17_H2_R1
open Set OMA.S_oeis_a048820
def H1 : Prop := ∀ f:ℝ→ℝ,IsMinkowskiQuestionMark f → ∀ z L:ℝ,0<z → 0<L → (∀ r:ℝ,0≤r → f (r/(1+r))-f (z/(1+z))≤L*(r-z)) → (∃ c:ℝ,0<c ∧ ∀ p:ℤ,∀ q:ℕ,0<q → c≤(q:ℝ)^2*|(f (z/(1+z)))-p/q|) → let bit:ℕ→Bool:=fun n=>decide (⌊(2:ℝ)^(n+1)*(f (z/(1+z)))⌋₊≠2*⌊(2:ℝ)^n*(f (z/(1+z)))⌋₊)
  let B:ℕ→ℕ→ℕ:=fun m=>Nat.rec 0 (fun j v=>2*v+if bit (m+j) then 1 else 0)
  ∀ C:ℕ,∃ a b t:ℕ,a < b ∧ b+C≤t ∧ B a t=B b t
def H2 : Prop := ∀ x:ℝ,0≤x → (∃ c:ℝ,0<c ∧ ∀ p:ℤ,∀ q:ℕ,0<q → c≤(q:ℝ)^2*|x-p/q|) → ¬(let bit:ℕ→Bool:=fun n=>decide (⌊(2:ℝ)^(n+1)*x⌋₊≠2*⌊(2:ℝ)^n*x⌋₊)
  let B:ℕ→ℕ→ℕ:=fun m=>Nat.rec 0 (fun j v=>2*v+if bit (m+j) then 1 else 0)
  ∀ C:ℕ,∃ a b t:ℕ,a < b ∧ b+C≤t ∧ B a t=B b t)
def H3 : Prop := ∀ f:ℝ→ℝ,IsMinkowskiQuestionMark f → ∀ x∈Ioo (5/12:ℝ) (3/7),f x=x → (IsLocalMax (fun t=>f t-t) x ∨ IsLocalMin (fun t=>f t-t) x) →
  ∃ z L:ℝ,0<z ∧ 0<L ∧ 0≤(f (z/(1+z))) ∧ (∀ r:ℝ,0≤r → f (r/(1+r))-f (z/(1+z))≤L*(r-z)) ∧ (∃ c:ℝ,0<c ∧ ∀ p:ℤ,∀ q:ℕ,0<q → c≤(q:ℝ)^2*|(f (z/(1+z)))-p/q|)
theorem main : H1 → H2 → H3 → OMA.R_oeis_a048820_R1_H3_R17.H2 := by
  intro repeat_ obstruct contact f hf
  rintro ⟨x,win,fx,extreme⟩
  obtain ⟨z,L,zp,lp,y0,line,bad⟩:=contact f hf x win fx (extreme.imp And.left And.left)
  exact obstruct _ y0 bad (repeat_ f hf z L zp lp line bad)
end OMA.R_oeis_a048820_R1_H3_R17_H2_R1
