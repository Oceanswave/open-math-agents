import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R2_H3_R1

/-! Count represented ordinals on disjoint consecutive intervals of residue 87. Credit: @Oceanswave. -/
namespace OMA.R_oeis_a121571_R1_H3_R1_H3_R2_H3_R1_H2_R1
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
def H1 : Prop := ((range 1021192007).filter (fun i=>Rep (240*(0+i)+87))).card=824291119

def H2 : Prop := ((range 185671274).filter (fun i=>Rep (240*(1021192007+i)+87))).card=166619297

def H3 : Prop := ((range 61890424).filter (fun i=>Rep (240*(1206863281+i)+87))).card=55997863

def H4 : Prop := ((range 61890425).filter (fun i=>Rep (240*(1268753705+i)+87))).card=57939233

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a121571_R1_H3_R1_H3_R2_H3_R1.H2 := by
  intro h1 h2 h3 h4
  have finish {N v : ℕ} (total : count 0 N=v) : ((range N).filter (fun i=>¬Rep (240*i+87))).card=N-v := by
    have c:=card_filter_add_card_filter_not (s:=range N) (fun i=>Rep (240*i+87))
    simp only [count,Nat.zero_add] at total
    rw [total,card_range] at c
    omega
  exact finish (join (l:=0) (a:=1206863281) (b:=123780849) (u:=990910416) (v:=113937096) (join (l:=0) (a:=1021192007) (b:=185671274) (u:=824291119) (v:=166619297) h1 h2) (join (l:=1206863281) (a:=61890424) (b:=61890425) (u:=55997863) (v:=57939233) h3 h4))
end OMA.R_oeis_a121571_R1_H3_R1_H3_R2_H3_R1_H2_R1
