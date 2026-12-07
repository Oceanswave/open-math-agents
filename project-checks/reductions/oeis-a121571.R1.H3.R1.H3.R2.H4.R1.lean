import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R2

/-! Separate the finite initial count for residue 88 from three disjoint intervals on which every number in that residue has a representation. The other four residue totals and their translation are included in the finite step. Credit: @Oceanswave. -/
namespace OMA.R_oeis_a121571_R1_H3_R1_H3_R2_H4_R1
open Finset OMA.S_oeis_a121571
open scoped Classical
def H1 : Prop :=
  let f := fun r : ℕ => ((Finset.range (340250525752/240+1)).filter (fun q => 240*q+(r)≤340250525752 ∧ 0<240*q+(r) ∧ ¬ OMA.S_oeis_a121571.Rep (240*q+(r)))).card
  ((range 716306294).filter (fun q => ¬Rep (240*q+88))).card=3034186 ∧
    f 89=749106 ∧ f 153=749108 ∧ f 233=f 88+2 ∧ f 234=749108

def H2 : Prop := ∀ q : ℕ,716306294≤q → q≤956306293 → Rep (240*q+88)

def H3 : Prop := ∀ q : ℕ,956306294≤q → q≤1196306293 → Rep (240*q+88)

def H4 : Prop := ∀ q : ℕ,1196306294≤q → q≤1417710523 → Rep (240*q+88)

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a121571_R1_H3_R1_H3_R2.H4 := by
  intro finite a b c
  let f := fun r : ℕ => ((Finset.range (340250525752/240+1)).filter (fun q => 240*q+(r)≤340250525752 ∧ 0<240*q+(r) ∧ ¬ OMA.S_oeis_a121571.Rep (240*q+(r)))).card
  obtain ⟨initialTotal,m89,m153,translate,m234⟩:=finite
  change f 89=749106 at m89
  change f 153=749108 at m153
  change f 233=f 88+2 at translate
  change f 234=749108 at m234
  have eq : ((range (340250525752/240+1)).filter (fun q => 240*q+88≤340250525752 ∧ 0<240*q+88 ∧ ¬Rep (240*q+88)))=
      ((range 716306294).filter (fun q=>¬Rep (240*q+88))) := by
    ext q
    simp only [mem_filter,mem_range]
    constructor
    · rintro ⟨lim,_,_,no⟩
      refine ⟨?_,no⟩
      by_contra! big
      by_cases first : q≤956306293
      · exact no (a q big first)
      by_cases second : q≤1196306293
      · exact no (b q (by omega) second)
      exact no (c q (by omega) (by omega))
    · rintro ⟨lim,no⟩
      exact ⟨by omega,by omega,by omega,no⟩
  have m88 : f 88=3034186 := by unfold f;rw [eq];exact initialTotal
  change (([88,89,153,233,234] : List ℕ).map f).sum=8315696
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,translate,m88,m89,m153,m234,Nat.reduceAdd]
end OMA.R_oeis_a121571_R1_H3_R1_H3_R2_H4_R1
