import NativeContactCensus
/-! Subword complexity separates badly approximable numbers from the late Farey languages forced by a fixed contact. Credit: @Oceanswave. -/
namespace OMA.R_oeis_a048820_R1_H3_R17_H1_R1_H2_R1
open Set OMA.S_oeis_a048820
def H1 : Prop := ∀ f:ℝ→ℝ,IsMinkowskiQuestionMark f → ∀ x∈Ioo (5/12:ℝ) (3/7), f x=x → (IsLocalMax (fun t=>f t-t) x ∨ IsLocalMin (fun t=>f t-t) x) → let bit:ℕ→Bool:=fun n=>decide (⌊(2:ℝ)^(n+1)*x⌋₊≠2*⌊(2:ℝ)^n*x⌋₊)
  let block:ℕ→ℕ→ℕ:=fun i=>Nat.rec 0 (fun n v=>2*v+if bit (i+n) then 1 else 0)
  ∀ N:ℕ,∃ n≥N,0<n ∧ ∃ A:Finset ℕ, (∀ i:ℕ,block i n∈A) ∧ 8*A.card≤9*n
def H2 : Prop := ∀ x:ℝ, 0≤x → (∃ c:ℝ,0<c ∧ ∀ p:ℤ,∀ q:ℕ,0<q → c≤(q:ℝ)^2*|x-p/q|) → ¬(let bit:ℕ→Bool:=fun n=>decide (⌊(2:ℝ)^(n+1)*x⌋₊≠2*⌊(2:ℝ)^n*x⌋₊)
  let block:ℕ→ℕ→ℕ:=fun i=>Nat.rec 0 (fun n v=>2*v+if bit (i+n) then 1 else 0)
  ∀ N:ℕ,∃ n≥N,0<n ∧ ∃ A:Finset ℕ, (∀ i:ℕ,block i n∈A) ∧ 8*A.card≤9*n)
def H3 : Prop := ∀ f:ℝ→ℝ,IsMinkowskiQuestionMark f → ∀ x∈Ioo (5/12:ℝ) (3/7), f x=x → (IsLocalMax (fun t=>f t-t) x ∨ IsLocalMin (fun t=>f t-t) x) → ∃ c:ℝ,0<c ∧ ∀ p:ℤ,∀ q:ℕ,0<q → c≤(q:ℝ)^2*|x-p/q|
theorem main : H1 → H2 → H3 → OMA.R_oeis_a048820_R1_H3_R17_H1_R1.H2 := by
  intro low high bad f hf
  dsimp only
  intro a wa b wb fa fb ca cb
  exact False.elim (high a (by linarith [wa.1]) (bad f hf a wa fa ca) (low f hf a wa fa ca))
end OMA.R_oeis_a048820_R1_H3_R17_H1_R1_H2_R1
#print axioms OMA.R_oeis_a048820_R1_H3_R17_H1_R1_H2_R1.main
