import OMAReductions.R_oeis_a048820_R1_H3_R17_H1_R1_H1_R1_H1_R1_H2_R5
import Mathlib
/-! Separate a finite-slope fixed point from cofinal Farey denominator growth. Credit: @Oceanswave. -/
namespace OMA.R_oeis_a048820_R1_H3_R17_H1_R1_H1_R1_H1_R1_H2_R5_H1_R1
def H1 : Prop := let V:ℕ→ℕ→ℕ×ℕ:=Nat.rec (motive:=fun _=>ℕ→ℕ×ℕ) (fun i=>if i=0 then (0,1) else (1,1)) (fun _ prev i=>if i%2=0 then prev (i/2) else ((prev (i/2)).1+(prev (i/2+1)).1,(prev (i/2)).2+(prev (i/2+1)).2))
  let A:=fun (x:ℝ) (m:ℕ)=>let j:=⌊(2:ℝ)^m*x⌋₊;(V m j).2*(V m (j+1)).2
  ∃f:ℝ→ℝ,OMA.S_oeis_a048820.IsMinkowskiQuestionMark f ∧ ∀x∈Set.Ioo (5/12:ℝ) (3/7),f x=x → (∀N:ℕ,∃m≥N,2^m≤A x m) ∨ (∀δ:ℝ,0<δ → ∃t∈Set.Icc (0:ℝ) 1,|t-x|<δ ∧ 2*|t-x| < |f t-x|)
def H2 : Prop := let V:ℕ→ℕ→ℕ×ℕ:=Nat.rec (motive:=fun _=>ℕ→ℕ×ℕ) (fun i=>if i=0 then (0,1) else (1,1)) (fun _ prev i=>if i%2=0 then prev (i/2) else ((prev (i/2)).1+(prev (i/2+1)).1,(prev (i/2)).2+(prev (i/2+1)).2))
  let E:=fun (n i:ℕ)=>i < 2^n ∧ 5*(V n i).2 < 12*(V n i).1 ∧ 7*(V n (i+1)).1 < 3*(V n (i+1)).2 ∧ 2^n*(V n i).1 < i*(V n i).2 ∧ (i+1)*(V n (i+1)).2 < 2^n*(V n (i+1)).1
  let A:=fun (x:ℝ) (m:ℕ)=>let j:=⌊(2:ℝ)^m*x⌋₊;(V m j).2*(V m (j+1)).2
  ∀f:ℝ→ℝ,OMA.S_oeis_a048820.IsMinkowskiQuestionMark f → (∃n i:ℕ,E n i) → ∃x∈Set.Ioo (5/12:ℝ) (3/7),f x=x ∧ (∃N:ℕ,∀m≥N,A x m<2^m) ∧ (∃δ:ℝ,0<δ ∧ ∀t∈Set.Icc (0:ℝ) 1,|t-x|<δ → |f t-x|≤2*|t-x|)
def H3 : Prop := let V:ℕ→ℕ→ℕ×ℕ:=Nat.rec (motive:=fun _=>ℕ→ℕ×ℕ) (fun i=>if i=0 then (0,1) else (1,1)) (fun _ prev i=>if i%2=0 then prev (i/2) else ((prev (i/2)).1+(prev (i/2+1)).1,(prev (i/2)).2+(prev (i/2+1)).2))
  let E:=fun (n i:ℕ)=>i < 2^n ∧ 5*(V n i).2 < 12*(V n i).1 ∧ 7*(V n (i+1)).1 < 3*(V n (i+1)).2 ∧ 2^n*(V n i).1 < i*(V n i).2 ∧ (i+1)*(V n (i+1)).2 < 2^n*(V n (i+1)).1
  let A:=fun (x:ℝ) (m:ℕ)=>let j:=⌊(2:ℝ)^m*x⌋₊;(V m j).2*(V m (j+1)).2
  ∀f:ℝ→ℝ,OMA.S_oeis_a048820.IsMinkowskiQuestionMark f → (∀n i:ℕ,¬E n i) → ∀x∈Set.Ioo (5/12:ℝ) (3/7),f x=x → ∀N:ℕ,∃m≥N,2^m≤A x m
theorem main:H1 → H2 → H3 → OMA.R_oeis_a048820_R1_H3_R17_H1_R1_H1_R1_H1_R1_H2_R5.H1:=by
  rintro ⟨f,hf,rule⟩ witness growth
  refine ⟨f,hf,fun x s fx=>Or.inl (growth f hf ?_ x s fx)⟩
  intro n i rev
  obtain ⟨x,s,fx,⟨N,A⟩,δ,dp,cap⟩:=witness f hf ⟨n,i,rev⟩
  rcases rule x s fx with h|h
  · obtain ⟨m,late,large⟩:=h N
    exact (not_lt_of_ge large) (A m late)
  · obtain ⟨t,u,v,H⟩:=h δ dp
    exact (not_lt_of_ge (cap t u v)) H
end OMA.R_oeis_a048820_R1_H3_R17_H1_R1_H1_R1_H1_R1_H2_R5_H1_R1
