import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R2

/-! Count each residue together with its translate by 145 modulo 240. Credit: @Oceanswave. -/
namespace OMA.R_oeis_a121571_R1_H3_R1_H3_R2_H1_R1
open scoped Classical
def H1 : Prop :=
  let f := fun r : ℕ => ((Finset.range (340250525752/240+1)).filter (fun q => 240*q+(r)≤340250525752 ∧ 0<240*q+(r) ∧ ¬ OMA.S_oeis_a121571.Rep (240*q+(r)))).card
  f 81=820736525 ∧ f 226=f 81+2
def H2 : Prop :=
  let f := fun r : ℕ => ((Finset.range (340250525752/240+1)).filter (fun q => 240*q+(r)≤340250525752 ∧ 0<240*q+(r) ∧ ¬ OMA.S_oeis_a121571.Rep (240*q+(r)))).card
  f 82=890916797 ∧ f 227=f 82+2
def H3 : Prop :=
  let f := fun r : ℕ => ((Finset.range (340250525752/240+1)).filter (fun q => 240*q+(r)≤340250525752 ∧ 0<240*q+(r) ∧ ¬ OMA.S_oeis_a121571.Rep (240*q+(r)))).card
  f 83=965891219 ∧ f 228=f 83+2
theorem main : H1 → H2 → H3 → OMA.R_oeis_a121571_R1_H3_R1_H3_R2.H1 := by
  intro p81 p82 p83
  let f := fun r : ℕ => ((Finset.range (340250525752/240+1)).filter (fun q => 240*q+(r)≤340250525752 ∧ 0<240*q+(r) ∧ ¬ OMA.S_oeis_a121571.Rep (240*q+(r)))).card
  obtain ⟨a81,b81⟩:=p81
  change f 81=820736525 at a81
  change f 226=f 81+2 at b81
  obtain ⟨a82,b82⟩:=p82
  change f 82=890916797 at a82
  change f 227=f 82+2 at b82
  obtain ⟨a83,b83⟩:=p83
  change f 83=965891219 at a83
  change f 228=f 83+2 at b83
  change (([81, 82, 83, 226, 227, 228]:List ℕ).map f).sum=5355089088
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,b81,b82,b83,a81,a82,a83,Nat.reduceAdd]
end OMA.R_oeis_a121571_R1_H3_R1_H3_R2_H1_R1
