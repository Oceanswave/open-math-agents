import OMAReductions.R_oeis_a048820_R1_H3_R11_H1_R1

/-! In the even-depth Farey denominator test, only binary words with over one percent of their digits in runs of length at least five can violate the bound for e ≥ 3150. Credit: @Oceanswave. -/
namespace OMA.R_oeis_a048820_R1_H3_R11_H1_R1_H1_R1
def H1 : Prop := ∀ V:ℕ→ℕ→ℕ×ℕ,((∀ i,V 0 i=if i=0 then (0,1) else (1,1)) ∧ (∀ n i,V (n+1) (2*i)=V n i) ∧
    (∀ n i,V (n+1) (2*i+1)=((V n i).1+(V n (i+1)).1,(V n i).2+(V n (i+1)).2))) → ∃ E:ℕ,∀ e:ℕ,E≤e →
  let n:=2*e
  ∀ i:ℕ,i<2^n → (27549*2^n≤65536*(i+2) ∧ 65536*i≤27550*2^n+65536 ∧
    (V n i).1*2^n≤(i+2)*(V n i).2 ∧ i*(V n (i+1)).2≤2^n*(V n (i+1)).1+(V n (i+1)).2) → (∃ bit:Bool,∃ rs:List ℕ,(∀ r∈rs,0<r) ∧ rs.sum=n ∧
    (let v:=rs.foldr (fun r (p:ℕ×ℕ)=>(p.2*2^r,p.1*2^r+(2^r-1))) (0,0); (if bit then v.2 else v.1)=i) ∧
    n<100*(rs.filter (fun r=>4<r)).sum) → 2^(e+1)≤ min (V n i).2 (V n (i+1)).2

def H2 : Prop := ∀ V:ℕ→ℕ→ℕ×ℕ,((∀ i,V 0 i=if i=0 then (0,1) else (1,1)) ∧ (∀ n i,V (n+1) (2*i)=V n i) ∧
    (∀ n i,V (n+1) (2*i+1)=((V n i).1+(V n (i+1)).1,(V n i).2+(V n (i+1)).2))) → ∀ e:ℕ,3150≤e →
  let n:=2*e
  ∀ i:ℕ,i<2^n → min (V n i).2 (V n (i+1)).2 < 2^(e+1) → (∃ bit:Bool,∃ rs:List ℕ,(∀ r∈rs,0<r) ∧ rs.sum=n ∧
    (let v:=rs.foldr (fun r (p:ℕ×ℕ)=>(p.2*2^r,p.1*2^r+(2^r-1))) (0,0); (if bit then v.2 else v.1)=i) ∧
    n<100*(rs.filter (fun r=>4<r)).sum)

theorem main : H1 → H2 → OMA.R_oeis_a048820_R1_H3_R11_H1_R1.H1:=by
  intro large frequency V laws
  obtain ⟨E,h⟩:=large V laws
  refine ⟨max E 3150,?_⟩
  intro e big
  dsimp only
  intro i hi live
  by_contra! small
  exact (not_lt_of_ge (h e ((le_max_left _ _).trans big) i hi live
    (frequency V laws e ((le_max_right _ _).trans big) i hi small))) small
end OMA.R_oeis_a048820_R1_H3_R11_H1_R1_H1_R1
