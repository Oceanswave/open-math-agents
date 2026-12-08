import FinitePrimePairsReduction
/-! Separate the lower cofactor census from the conic and prime-factor restrictions. The three size caps follow from the fourth-power target by integer arithmetic. Credit: @Oceanswave, @masmt555 and @wtho704. -/
namespace OMA.R_mo_191889_R1_H3_R1_H2_R2_H1_R1_H3_R1
def H1 : Prop := ∀ b k x y:ℕ,337≤k → k<28673 → (∀ p∈k.primeFactors,p%8=1) →
  x.Coprime y → x^4+y^4=b^3*k^2 → b^3*k^2<3088257489493360278725196965477359217 → False
def H2 : Prop := ∀ b k x y:ℕ,10000<b → b≤30071232849 → b.primeFactors.card≤2 → Squarefree b →
  (∀ p∈b.primeFactors,p%8=1) → b%16=1 → 337≤k → (∀ p∈k.primeFactors,p%8=1) →
  0<x → x<y → y≤1325648472 → x.Coprime y → x^4+y^4=b^3*k^2 →
  b^3*k^2<3088257489493360278725196965477359217 →
  28673≤k → 1520417≤b ∧ ((b.Prime ∧ 353601281≤b) ∨ (∃ a d:ℕ,a.Prime ∧ a%8=1 ∧ d.Prime ∧ d%8=1 ∧ a<d ∧ b=a*d ∧ 20480≤d ∧ d≤175000))
def H3 : Prop := ∀ b k:ℕ,28673≤k → b^3*k^2<3088257489493360278725196965477359217 →
  b≤1554494099 ∧ (353601281≤b → k≤264293) ∧ ∀ a d:ℕ,a<d → b=a*d → a≤39427
theorem main : H1 → H2 → H3 → OMA.R_mo_191889_R1_H3_R1_H2_R2_H1_R1.H3 := by
  intro early shape caps b k x y lo hi size sq pr md first kp xp xy yp co eq lim
  have hk:28673≤k:=le_of_not_gt (fun small=>early b k x y first small kp co eq lim)
  obtain ⟨floor,test⟩:=shape b k x y lo hi size sq pr md first kp xp xy yp co eq lim hk
  obtain ⟨ceil,pk,ak⟩:=caps b k hk lim
  refine ⟨floor,ceil,hk,?_⟩
  rcases test with ⟨prime,large⟩|⟨a,d,ap,am,dp,dm,lt,prod,dl,du⟩
  · exact Or.inl ⟨prime,large,pk large⟩
  · exact Or.inr ⟨a,d,ap,am,dp,dm,lt,prod,ak a d lt prod,dl,du⟩
end OMA.R_mo_191889_R1_H3_R1_H2_R2_H1_R1_H3_R1
#print axioms OMA.R_mo_191889_R1_H3_R1_H2_R2_H1_R1_H3_R1.main
