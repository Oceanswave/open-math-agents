import OMAReductions.R_oeis_a048820_R1_H3_R11

/-! An inverse-square exception of height 2ᵉ ≤ q < 2ᵉ⁺¹ meets a Farey cell at
depth 2e inside an explicitly enlarged diagonal strip. The smaller endpoint
denominator is at most q. Thus it suffices to prove eventual denominator growth
on a tree defined by four integer inequalities. Credit: @Oceanswave. -/
namespace OMA.R_oeis_a048820_R1_H3_R11_H1_R1
def H1 : Prop := ∀ V:ℕ→ℕ→ℕ×ℕ,((∀ i,V 0 i=if i=0 then (0,1) else (1,1)) ∧ (∀ n i,V (n+1) (2*i)=V n i) ∧
    (∀ n i,V (n+1) (2*i+1)=((V n i).1+(V n (i+1)).1,(V n i).2+(V n (i+1)).2))) → ∃ E:ℕ,∀ e:ℕ,E≤e →
  let n:=2*e
  ∀ i:ℕ,i<2^n → (27549*2^n≤65536*(i+2) ∧ 65536*i≤27550*2^n+65536 ∧
    (V n i).1*2^n≤(i+2)*(V n i).2 ∧ i*(V n (i+1)).2≤2^n*(V n (i+1)).1+(V n (i+1)).2) → 2^(e+1)≤ min (V n i).2 (V n (i+1)).2

def H2 : Prop := ∃ V:ℕ→ℕ→ℕ×ℕ,((∀ i,V 0 i=if i=0 then (0,1) else (1,1)) ∧ (∀ n i,V (n+1) (2*i)=V n i) ∧
    (∀ n i,V (n+1) (2*i+1)=((V n i).1+(V n (i+1)).1,(V n i).2+(V n (i+1)).2))) ∧ ∀ Q:ℕ→ℕ→ℕ×ℕ,((∀ q,Q 0 q=(0,0)) ∧ (∀ p q,0<p → q≤p → Q p q=(1,0)) ∧
    (∀ p q,0<p → p<q → 2*p≤q → let v:=Q p (q-p); Q p q=(v.1,v.2+1)) ∧
    (∀ p q,0<p → p<q → q<2*p → let v:=Q (2*p-q) p; Q p q=(2^v.2+v.1,v.2+1))) →
  ∀ p q e:ℕ,27549*q<65536*p → 65536*p<27550*q → 2^e≤q →
  (let z:=Q p q; q*(z.1*q)<2^z.2+q*(p*2^z.2) ∧ q*(p*2^z.2)<2^z.2+q*(z.1*q)) →
  let n:=2*e
  ∃ i<2^n,(27549*2^n≤65536*(i+2) ∧ 65536*i≤27550*2^n+65536 ∧
    (V n i).1*2^n≤(i+2)*(V n i).2 ∧ i*(V n (i+1)).2≤2^n*(V n (i+1)).1+(V n (i+1)).2) ∧ min (V n i).2 (V n (i+1)).2≤q

theorem main : H1 → H2 → OMA.R_oeis_a048820_R1_H3_R11.H1:=by
  intro grow witness Q laws
  obtain ⟨V,vl,hit⟩:=witness
  obtain ⟨E,large⟩:=grow V vl
  refine ⟨2^E,?_⟩
  intro p q high left right
  let e:=Nat.log 2 q
  have pos:0<q:=by omega
  have low:2^e≤q:=Nat.pow_log_le_self 2 pos.ne'
  have up:q<2^(e+1):=Nat.lt_pow_succ_log_self (by decide) q
  have ge:E≤e:=by
    by_contra! smaller
    have z:=Nat.pow_le_pow_right (by decide : 0<2) (show e+1≤E by omega)
    omega
  by_contra outside
  let z:=Q p q
  have bad:q*(z.1*q)<2^z.2+q*(p*2^z.2) ∧ q*(p*2^z.2)<2^z.2+q*(z.1*q):=
    ⟨lt_of_not_ge (fun h=>outside (Or.inl h)),lt_of_not_ge (fun h=>outside (Or.inr h))⟩
  obtain ⟨i,hi,live,cap⟩:=hit Q laws p q e left right low bad
  exact (not_lt_of_ge ((large e ge i hi live).trans cap)) up
end OMA.R_oeis_a048820_R1_H3_R11_H1_R1
