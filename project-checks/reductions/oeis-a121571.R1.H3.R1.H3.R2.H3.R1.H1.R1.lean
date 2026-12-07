import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R2_H3_R1

/-! Three disjoint intervals count representations in residue 86. Translation by the available small primes then handles residues 231 and 232. Credit: @Oceanswave. -/
namespace OMA.R_oeis_a121571_R1_H3_R1_H3_R2_H3_R1_H1_R1
open Finset OMA.S_oeis_a121571
open scoped Classical
private theorem split (P : ℕ→Prop) (a b : ℕ) :
    ((range (a+b)).filter P).card=((range a).filter P).card+((range b).filter (fun i=>P (a+i))).card := by
  have count (Q : ℕ→Prop) (s : Finset ℕ) : (s.filter Q).card=∑ x∈s,(if Q x then 1 else 0 : ℕ) := by
    rw [←sum_filter];simp
  rw [count,count,count,Finset.sum_range_add]

private noncomputable def count (l n : ℕ) := ((range n).filter (fun i=>Rep (240*(l+i)+86))).card
private theorem join {l a b u v : ℕ} (h : count l a=u) (k : count (l+a) b=v) : count l (a+b)=u+v := by
  have e : count l (a+b)=count l a+count (l+a) b := by
    unfold count
    simpa only [Nat.add_assoc] using split (fun i=>Rep (240*(l+i)+86)) a b
  exact e.trans (congrArg₂ Nat.add h k)
def H1 : Prop := ((range 470269173).filter (fun i=>Rep (240*(0+i)+86))).card=50696478

def H2 : Prop := ((range 470269173).filter (fun i=>Rep (240*(470269173+i)+86))).card=59032467

def H3 : Prop := ((range 477172178).filter (fun i=>Rep (240*(940538346+i)+86))).card=231751018

def H4 : Prop :=
  let f := fun r : ℕ => ((Finset.range (340250525752/240+1)).filter (fun q => 240*q+(r)≤340250525752 ∧ 0<240*q+(r) ∧ ¬ OMA.S_oeis_a121571.Rep (240*q+(r)))).card
  f 231=f 86+2 ∧ f 232=f 87+2

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a121571_R1_H3_R1_H3_R2_H3_R1.H1 := by
  intro h1 h2 h3 trans
  let f := fun r : ℕ => ((Finset.range (340250525752/240+1)).filter (fun q => 240*q+(r)≤340250525752 ∧ 0<240*q+(r) ∧ ¬ OMA.S_oeis_a121571.Rep (240*q+(r)))).card
  change f 231=f 86+2 ∧ f 232=f 87+2 at trans
  change f 86=1076230561 ∧ f 231=1076230563 ∧ f 232=f 87+2
  have hits := join (l:=0) (a:=940538346) (b:=477172178) (u:=109728945) (v:=231751018)
    (join (l:=0) (a:=470269173) (b:=470269173) (u:=50696478) (v:=59032467) h1 h2) h3
  have e : (range (340250525752/240+1)).filter (fun i=>240*i+86≤340250525752 ∧ 0<240*i+86 ∧ ¬Rep (240*i+86))=
      (range 1417710524).filter (fun i=>¬Rep (240*i+86)) := by
    ext i
    simp only [mem_filter,mem_range]
    constructor
    · rintro ⟨h,_,_,no⟩
      exact ⟨by omega,no⟩
    · rintro ⟨h,no⟩
      exact ⟨by omega,by omega,by omega,no⟩
  have finish {N v : ℕ} (total : count 0 N=v) : ((range N).filter (fun i=>¬Rep (240*i+86))).card=N-v := by
    have tally:=card_filter_add_card_filter_not (s:=range N) (fun i=>Rep (240*i+86))
    simp only [count,Nat.zero_add] at total
    rw [total,card_range] at tally
    omega
  have answer : f 86=1076230561 := (congrArg Finset.card e).trans (finish hits)
  exact ⟨answer,trans.1.trans (congrArg (·+2) answer),trans.2⟩
end OMA.R_oeis_a121571_R1_H3_R1_H3_R2_H3_R1_H1_R1
