import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R2_H3_R1_H2_R1

/-! Count represented ordinals on disjoint consecutive intervals of residue 87. Credit: @Oceanswave. -/
namespace OMA.R_oeis_a121571_R1_H3_R1_H3_R2_H3_R1_H2_R1_H1_R1
open Finset OMA.S_oeis_a121571
open scoped Classical
private theorem split (P : ℕ→Prop) (a b : ℕ) :
    ((range (a+b)).filter P).card=((range a).filter P).card+((range b).filter (fun i=>P (a+i))).card := by
  have count (Q : ℕ→Prop) (s : Finset ℕ) : (s.filter Q).card=∑ x∈s,(if Q x then 1 else 0 : ℕ) := by
    rw [←sum_filter];simp
  rw [count,count,count,Finset.sum_range_add]

private noncomputable def count (l n : ℕ) := ((range n).filter (fun i=>Rep (240*(l+i)+87))).card
private theorem join {l a b u v : ℕ} (h : count l a=u) (k : count (l+a) b=v) : count l (a+b)=u+v := by
  have e : count l (a+b)=count l a+count (l+a) b := by
    unfold count
    simpa only [Nat.add_assoc] using split (fun i=>Rep (240*(l+i)+87)) a b
  exact e.trans (congrArg₂ Nat.add h k)
def H1 : Prop := ((range 510596004).filter (fun i=>Rep (240*(0+i)+87))).card=378045966

def H2 : Prop := ((range 510596003).filter (fun i=>Rep (240*(510596004+i)+87))).card=446245153

theorem main : H1 → H2 → OMA.R_oeis_a121571_R1_H3_R1_H3_R2_H3_R1_H2_R1.H1 := by
  intro h k
  exact join (l:=0) (a:=510596004) (b:=510596003) (u:=378045966) (v:=446245153) h k
end OMA.R_oeis_a121571_R1_H3_R1_H3_R2_H3_R1_H2_R1_H1_R1
