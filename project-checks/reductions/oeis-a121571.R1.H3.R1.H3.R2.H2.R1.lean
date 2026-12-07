import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R2

/-! Count each residue together with its translate by 145 modulo 240. Credit: @Oceanswave. -/
namespace OMA.R_oeis_a121571_R1_H3_R1_H3_R2_H2_R1
open scoped Classical
def H1 : Prop :=
  let f := fun r : ℕ => ((Finset.range (340250525752/240+1)).filter (fun q => 240*q+(r)≤340250525752 ∧ 0<240*q+(r) ∧ ¬ OMA.S_oeis_a121571.Rep (240*q+(r)))).card
  f 84=1045638562 ∧ f 229=f 84+2
def H2 : Prop :=
  let f := fun r : ℕ => ((Finset.range (340250525752/240+1)).filter (fun q => 240*q+(r)≤340250525752 ∧ 0<240*q+(r) ∧ ¬ OMA.S_oeis_a121571.Rep (240*q+(r)))).card
  f 85=1123960583 ∧ f 230=f 85+2
theorem main : H1 → H2 → OMA.R_oeis_a121571_R1_H3_R1_H3_R2.H2 := by
  intro p84 p85
  let f := fun r : ℕ => ((Finset.range (340250525752/240+1)).filter (fun q => 240*q+(r)≤340250525752 ∧ 0<240*q+(r) ∧ ¬ OMA.S_oeis_a121571.Rep (240*q+(r)))).card
  obtain ⟨a84,b84⟩:=p84
  change f 84=1045638562 at a84
  change f 229=f 84+2 at b84
  obtain ⟨a85,b85⟩:=p85
  change f 85=1123960583 at a85
  change f 230=f 85+2 at b85
  change (([84, 85, 229, 230]:List ℕ).map f).sum=4339198294
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,b84,b85,a84,a85,Nat.reduceAdd]
end OMA.R_oeis_a121571_R1_H3_R1_H3_R2_H2_R1
