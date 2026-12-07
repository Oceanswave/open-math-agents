import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R2

/-! Separate residue 86 and its translations from the prefix and the terminal interval of residue 87. Credit: @Oceanswave. -/
namespace OMA.R_oeis_a121571_R1_H3_R1_H3_R2_H3_R1
open Finset OMA.S_oeis_a121571
open scoped Classical
private theorem split (P : ℕ→Prop) (a b : ℕ) :
    ((range (a+b)).filter P).card=((range a).filter P).card+((range b).filter (fun i=>P (a+i))).card := by
  have count (Q : ℕ→Prop) (s : Finset ℕ) : (s.filter Q).card=∑ x∈s,(if Q x then 1 else 0 : ℕ) := by
    rw [←sum_filter];simp
  rw [count,count,count,Finset.sum_range_add]


def H1 : Prop :=
  let f := fun r : ℕ => ((Finset.range (340250525752/240+1)).filter (fun q => 240*q+(r)≤340250525752 ∧ 0<240*q+(r) ∧ ¬ OMA.S_oeis_a121571.Rep (240*q+(r)))).card
  f 86=1076230561 ∧ f 231=1076230563 ∧ f 232=f 87+2

def H2 : Prop := ((range 1330644130).filter (fun q=>¬Rep (240*q+87))).card=225796618

def H3 : Prop := ((range 87066394).filter (fun i=>Rep (240*(1330644130+i)+87))).card=86399712

private theorem same_card (S : Finset ℕ) (P : ℕ→Prop) (a b : DecidablePred P) :
    (@Finset.filter ℕ P a S).card=(@Finset.filter ℕ P b S).card := by
  have h : a=b := Subsingleton.elim _ _
  rw [h]

private theorem combine (P : ℕ→Prop) (A B x y : ℕ)
    (early : ((range A).filter (fun i=>¬P i)).card=x)
    (ending : ((range B).filter (fun i=>P (A+i))).card=y) :
    ((range (A+B)).filter (fun i=>¬P i)).card=x+(B-y) := by
  have comp:=card_filter_add_card_filter_not (s:=range B) (fun j=>P (A+j))
  rw [ending,card_range] at comp
  have per:=split (fun i=>¬P i) A B
  have hl : (@Finset.filter ℕ (fun i=>¬P i) _ (range A)).card=x := early
  have hr : ((range B).filter (fun i=>¬P (A+i))).card=B-y := by omega
  calc
    _ = _ := (same_card _ _ _ _).trans per
    _ = _ := congrArg₂ Nat.add ((same_card _ _ _ _).trans hl) ((same_card _ _ _ _).trans hr)

private theorem group (f : ℕ→ℕ) (a : f 86=1076230561) (b : f 231=1076230563)
    (d : f 232=f 87+2) (e : f 87=226463300) :
    (([86,87,231,232] : List ℕ).map f).sum=2605387726 := by
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,a,b,d,e,Nat.reduceAdd]

theorem main : H1 → H2 → H3 → OMA.R_oeis_a121571_R1_H3_R1_H3_R2.H3 := by
  intro other early ending
  let f := fun r : ℕ => ((Finset.range (340250525752/240+1)).filter (fun q => 240*q+(r)≤340250525752 ∧ 0<240*q+(r) ∧ ¬ OMA.S_oeis_a121571.Rep (240*q+(r)))).card
  obtain ⟨a,b,d⟩:=other
  change f 86=1076230561 at a
  change f 231=1076230563 at b
  change f 232=f 87+2 at d
  have simple : (range (340250525752/240+1)).filter (fun q=>240*q+87≤340250525752 ∧ 0<240*q+87 ∧ ¬Rep (240*q+87))=
      (range (1330644130+87066394)).filter (fun q=>¬Rep (240*q+87)) := by
    ext q
    simp only [mem_filter,mem_range]
    constructor
    · rintro ⟨h,_,_,h2⟩
      exact ⟨by omega,h2⟩
    · rintro ⟨h,h2⟩
      exact ⟨by omega,by omega,by omega,h2⟩
  have join:=combine (fun i=>Rep (240*i+87)) 1330644130 87066394 225796618 86399712 early ending
  have h87 : f 87=226463300 := (congrArg Finset.card simple).trans join
  exact group f a b d h87
end OMA.R_oeis_a121571_R1_H3_R1_H3_R2_H3_R1
