import NativeContactCensus
/-! A finite Sturmian factor of length 400(T+C+3) at offset T forces repetition incompatible with bad approximation. Credit: @Oceanswave. -/
namespace OMA.R_oeis_a048820_R1_H3_R17_H1_R1_H2_R2
open Set OMA.S_oeis_a048820
def H1 : Prop := ∀ f:ℝ→ℝ,IsMinkowskiQuestionMark f → ∀ x∈Ioo (5/12:ℝ) (3/7), f x=x → (IsLocalMax (fun t=>f t-t) x ∨ IsLocalMin (fun t=>f t-t) x) → let bit:ℕ→Bool:=fun n=>decide (⌊(2:ℝ)^(n+1)*x⌋₊≠2*⌊(2:ℝ)^n*x⌋₊)
  ∀ C:ℕ,∃ T:ℕ,∃ α β:ℝ,∃ flip:Bool,Irrational α ∧ 0<α ∧ α<1 ∧ let w:ℕ→Bool:=fun i=>decide (⌊β+((i+1:ℕ):ℝ)*α⌋=⌊β+(i:ℝ)*α⌋)
    ∀ i:ℕ,i < 400*(T+C+3) → bit (T+i)=(if flip then !(w i) else w i)
def H2 : Prop := ∀ α:ℝ,Irrational α → 0<α → α<1 → ∀ (β:ℝ) (C:ℕ),let w:ℕ→Bool:=fun i=>decide (⌊β+((i+1:ℕ):ℝ)*α⌋=⌊β+(i:ℝ)*α⌋)
  let B:ℕ→ℕ→ℕ:=fun a=>Nat.rec 0 (fun j v=>2*v+if w (a+j) then 1 else 0)
  ∃ a b t:ℕ,a < b ∧ b+t≤400*(C+3) ∧ b+C≤t ∧ B a t=B b t
def H3 : Prop := (∀ α:ℝ,Irrational α → 0<α → α<1 → ∀ (β:ℝ) (C:ℕ),let w:ℕ→Bool:=fun i=>decide (⌊β+((i+1:ℕ):ℝ)*α⌋=⌊β+(i:ℝ)*α⌋)
  let B:ℕ→ℕ→ℕ:=fun a=>Nat.rec 0 (fun j v=>2*v+if w (a+j) then 1 else 0)
  ∃ a b t:ℕ,a < b ∧ b+t≤400*(C+3) ∧ b+C≤t ∧ B a t=B b t) → ∀ x:ℝ,0≤x → (∃ c:ℝ,0<c ∧ ∀ p:ℤ,∀ q:ℕ,0<q → c≤(q:ℝ)^2*|x-p/q|) → ¬(let bit:ℕ→Bool:=fun n=>decide (⌊(2:ℝ)^(n+1)*x⌋₊≠2*⌊(2:ℝ)^n*x⌋₊)
  ∀ C:ℕ,∃ T:ℕ,∃ α β:ℝ,∃ flip:Bool,Irrational α ∧ 0<α ∧ α<1 ∧ let w:ℕ→Bool:=fun i=>decide (⌊β+((i+1:ℕ):ℝ)*α⌋=⌊β+(i:ℝ)*α⌋)
    ∀ i:ℕ,i < 400*(T+C+3) → bit (T+i)=(if flip then !(w i) else w i))
def H4 : Prop := ∀ f:ℝ→ℝ,IsMinkowskiQuestionMark f → ∀ x∈Ioo (5/12:ℝ) (3/7), f x=x → (IsLocalMax (fun t=>f t-t) x ∨ IsLocalMin (fun t=>f t-t) x) → ∃ c:ℝ,0<c ∧ ∀ p:ℤ,∀ q:ℕ,0<q → c≤(q:ℝ)^2*|x-p/q|
theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a048820_R1_H3_R17_H1_R1.H2 := by
  intro geometry repeat_ bounds bad f hf
  dsimp only
  intro a wa b wb fa fb ca cb
  exact False.elim (bounds repeat_ a (by linarith [wa.1]) (bad f hf a wa fa ca) (geometry f hf a wa fa ca))
end OMA.R_oeis_a048820_R1_H3_R17_H1_R1_H2_R2
#print axioms OMA.R_oeis_a048820_R1_H3_R17_H1_R1_H2_R2.main
