import OMAReductions.R_oeis_a048820_R1_H3_R17_H1_R1_H1_R1_H1_R1
/-! Finite rational open interval certificates for absence of a reversed Farey edge. Credit: @Oceanswave. -/
namespace OMA.R_oeis_a048820_R1_H3_R17_H1_R1_H1_R1_H1_R1_H2_R4
def H1 : Prop := let I:=fun (f:ℝ→ℝ) (p q:ℕ)=>let r:=(p:ℝ)/q; Set.Ioo (r-1/(q:ℝ)^2) (r+1/(q:ℝ)^2) ∩ (if r<f r then Set.Iio (f r) else if f r<r then Set.Ioi (f r) else Set.univ)
  let K:=fun (f:ℝ→ℝ) (Q:ℕ)=>∃ S:Finset (ℕ×ℕ),Set.Icc (5/12:ℝ) (3/7)⊆⋃ v∈S,(if Q < v.2 ∧ v.1≤v.2 then I f v.1 v.2 else ∅)
  ∃ f:ℝ→ℝ,OMA.S_oeis_a048820.IsMinkowskiQuestionMark f ∧ ∀ Q:ℕ,K f Q
def H2 : Prop := let I:=fun (f:ℝ→ℝ) (p q:ℕ)=>let r:=(p:ℝ)/q; Set.Ioo (r-1/(q:ℝ)^2) (r+1/(q:ℝ)^2) ∩ (if r<f r then Set.Iio (f r) else if f r<r then Set.Ioi (f r) else Set.univ)
  let K:=fun (f:ℝ→ℝ) (Q:ℕ)=>∃ S:Finset (ℕ×ℕ),Set.Icc (5/12:ℝ) (3/7)⊆⋃ v∈S,(if Q < v.2 ∧ v.1≤v.2 then I f v.1 v.2 else ∅)
  let A:=fun (f:ℝ→ℝ) (Q:ℕ)=>∀ x∈Set.Icc (5/12:ℝ) (3/7),∃ p q:ℕ,Q < q ∧ p≤q ∧ x∈I f p q
  ∀ (f:ℝ→ℝ) (Q:ℕ),A f Q ↔ K f Q
def H3 : Prop := let V:ℕ→ℕ→ℕ×ℕ:=Nat.rec (motive:=fun _=>ℕ→ℕ×ℕ) (fun i=>if i=0 then (0,1) else (1,1)) (fun _ prev i=>if i%2=0 then prev (i/2) else ((prev (i/2)).1+(prev (i/2+1)).1,(prev (i/2)).2+(prev (i/2+1)).2))
  let E:=fun (n i:ℕ)=>i < 2^n ∧ 5*(V n i).2 < 12*(V n i).1 ∧ 7*(V n (i+1)).1 < 3*(V n (i+1)).2 ∧ 2^n*(V n i).1 < i*(V n i).2 ∧ (i+1)*(V n (i+1)).2 < 2^n*(V n (i+1)).1
  let I:=fun (f:ℝ→ℝ) (p q:ℕ)=>let r:=(p:ℝ)/q; Set.Ioo (r-1/(q:ℝ)^2) (r+1/(q:ℝ)^2) ∩ (if r<f r then Set.Iio (f r) else if f r<r then Set.Ioi (f r) else Set.univ)
  let A:=fun (f:ℝ→ℝ) (Q:ℕ)=>∀ x∈Set.Icc (5/12:ℝ) (3/7),∃ p q:ℕ,Q < q ∧ p≤q ∧ x∈I f p q
  ∀ (f:ℝ→ℝ),OMA.S_oeis_a048820.IsMinkowskiQuestionMark f → ((∀ Q:ℕ,A f Q) ↔ ∀ n i:ℕ,¬E n i)
theorem main : H1 → H2 → H3 → OMA.R_oeis_a048820_R1_H3_R17_H1_R1_H1_R1_H1_R1.H2 := by
  rintro ⟨f,hf,finite⟩ compact crossing n i _ rev
  exact (crossing f hf).mp (fun Q=>(compact f Q).mpr (finite Q)) n i rev
end OMA.R_oeis_a048820_R1_H3_R17_H1_R1_H1_R1_H1_R1_H2_R4
