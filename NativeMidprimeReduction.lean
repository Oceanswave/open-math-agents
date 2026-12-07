import LargeReduction

/-! A three-prime squarefree parameter has a middle prime c in an explicit short interval, and its two larger primes give four quartic lattice directions up to sign and interchange of coordinates. The three interval certificates use short integer vectors, the Chinese remainder theorem, and exact square tests. Credit: @Oceanswave. -/
namespace OMA.R_mo_191889_R1_H3_R1_H2_R2_H2_R1_H1_R1
def H1 : Prop := ∀ b k x y:ℕ,10000<b → b≤30071232849 → b.primeFactors.card=3 → Squarefree b →
    (∀ p∈b.primeFactors,p%8=1) → b%16=1 → 337≤k → (∀ p∈k.primeFactors,p%8=1) →
    0<x → x<y → y≤1325648472 → x.Coprime y → x^4+y^4=b^3*k^2 →
    b^3*k^2<3088257489493360278725196965477359217 → b≤1554494099 ∧
    ∃ c d:ℕ,c.Prime ∧ c%8=1 ∧ d.Prime ∧ d%8=1 ∧ c<d ∧ 2048≤c ∧ c<4096 ∧
      1520417≤c*d ∧ 17*(c*d)≤1554494099 ∧ c*d∣b

def H2 : Prop := ∀ c d:ℕ,c.Prime → c%8=1 → d.Prime → d%8=1 → c<d → 2048≤c → c<2816 →
    1520417≤c*d → 17*(c*d)≤1554494099 → ∀ b k x y:ℕ,b≤1554494099 → c*d∣b →
    0<x → x<y → y≤1325648472 → x.Coprime y → x^4+y^4=b^3*k^2 →
    x^4+y^4<3088257489493360278725196965477359217 → False

def H3 : Prop := ∀ c d:ℕ,c.Prime → c%8=1 → d.Prime → d%8=1 → c<d → 2816≤c → c<3584 →
    1520417≤c*d → 17*(c*d)≤1554494099 → ∀ b k x y:ℕ,b≤1554494099 → c*d∣b →
    0<x → x<y → y≤1325648472 → x.Coprime y → x^4+y^4=b^3*k^2 →
    x^4+y^4<3088257489493360278725196965477359217 → False

def H4 : Prop := ∀ c d:ℕ,c.Prime → c%8=1 → d.Prime → d%8=1 → c<d → 3584≤c → c<4096 →
    1520417≤c*d → 17*(c*d)≤1554494099 → ∀ b k x y:ℕ,b≤1554494099 → c*d∣b →
    0<x → x<y → y≤1325648472 → x.Coprime y → x^4+y^4=b^3*k^2 →
    x^4+y^4<3088257489493360278725196965477359217 → False

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_191889_R1_H3_R1_H2_R2_H2_R1.H1 := by
  intro locate low middle high b k x y lo hi card sq pm start km _ filt _ xp xy yh co eq limit
  obtain ⟨cap,c,d,cp,cm,dp,dm,lt,cl,cr,big,fit,dv⟩:=locate b k x y lo hi card sq pm filt.1 start km xp xy yh co eq limit
  by_cases first:c<2816
  · exact low c d cp cm dp dm lt cl first big fit b k x y cap dv xp xy yh co eq (eq ▸ limit)
  by_cases second:c<3584
  · exact middle c d cp cm dp dm lt (by omega) second big fit b k x y cap dv xp xy yh co eq (eq ▸ limit)
  exact high c d cp cm dp dm lt (by omega) cr big fit b k x y cap dv xp xy yh co eq (eq ▸ limit)
end OMA.R_mo_191889_R1_H3_R1_H2_R2_H2_R1_H1_R1
