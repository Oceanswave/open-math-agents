import OMAReductions.R_mo_191889_R1_H3_R1_H2_R2

/-! The small squarefree parameters are excluded by rational conic charts, the cofactor by Gaussian descent, and the intervening prime ranges by short lattice directions. This leaves two explicit bounded searches. The conic and height argument builds on @masmt555; Gaussian descent builds on @wtho704. Credit: @Oceanswave. -/
namespace OMA.R_mo_191889_R1_H3_R1_H2_R2_H1_R1
def H1 : Prop := ∀ b k x y:ℕ,b.Prime → b%16=1 → 353601281≤b → b≤1554494099 →
  28673≤k → k≤264293 → (∀ p∈k.primeFactors,p%8=1) → 0<x → x<y → y≤1325648472 →
  x.Coprime y → x^4+y^4=b^3*k^2 → x^4+y^4<3088257489493360278725196965477359217 → False

def H2 : Prop := ∀ a d k x y:ℕ,a.Prime → a%8=1 → d.Prime → d%8=1 → a<d →
  a≤39427 → 20480≤d → d≤175000 → (a*d)%16=1 → 1520417≤a*d → a*d≤1554494099 →
  28673≤k → (∀ p∈k.primeFactors,p%8=1) → 0<x → x<y → y≤1325648472 → x.Coprime y →
  x^4+y^4=(a*d)^3*k^2 → x^4+y^4<3088257489493360278725196965477359217 → False

def H3 : Prop := ∀ b k x y:ℕ,10000<b → b≤30071232849 → b.primeFactors.card≤2 → Squarefree b →
  (∀ p∈b.primeFactors,p%8=1) → b%16=1 → 337≤k → (∀ p∈k.primeFactors,p%8=1) →
  0<x → x<y → y≤1325648472 → x.Coprime y → x^4+y^4=b^3*k^2 →
  b^3*k^2<3088257489493360278725196965477359217 →
  1520417≤b ∧ b≤1554494099 ∧ 28673≤k ∧
  ((b.Prime ∧ 353601281≤b ∧ k≤264293) ∨
   (∃ a d:ℕ,a.Prime ∧ a%8=1 ∧ d.Prime ∧ d%8=1 ∧ a<d ∧ b=a*d ∧ a≤39427 ∧ 20480≤d ∧ d≤175000))

theorem main : H1 → H2 → H3 → OMA.R_mo_191889_R1_H3_R1_H2_R2.H1 := by
  intro prime semi classify b k x y lo hi size sf allowed kl kp _ filt _ xp xy yh co eq limit
  obtain ⟨lb,ub,kb,pr|sm⟩:=classify b k x y lo hi size sf allowed filt.1 kl kp xp xy yh co eq limit
  · exact prime b k x y pr.1 filt.1 pr.2.1 ub kb pr.2.2 kp xp xy yh co eq (eq ▸ limit)
  · obtain ⟨a,d,ap,am,dp,dm,lt,rfl,aa,dl,du⟩:=sm
    exact semi a d k x y ap am dp dm lt aa dl du filt.1 lb ub kb kp xp xy yh co eq (eq ▸ limit)
end OMA.R_mo_191889_R1_H3_R1_H2_R2_H1_R1
