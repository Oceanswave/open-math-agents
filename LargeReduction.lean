import OMAReductions.R_mo_191889_R1_H3_R1_H2_R2

/-! A primitive pair for a squarefree part with four prime factors and no small three-prime divisor would give a short vector modulo a cube. The large three-prime divisors have finitely many reduced vectors. Credit: @Oceanswave. -/
namespace OMA.R_mo_191889_R1_H3_R1_H2_R2_H2_R1


def H1 : Prop :=
  ∀ b k x y : ℕ, 10000 < b → b ≤ 30071232849 → b.primeFactors.card=3 → Squarefree b →
    (∀ p ∈ b.primeFactors, p % 8 = 1) → 337 ≤ k →
    (∀ p ∈ k.primeFactors, p % 8 = 1) → (29155558369 < b → k=337) →
    (b%16=1 ∧ (b^3*k^2)%5 ∈ [1,2] ∧ (b^3*k^2)%13 ∈ [1,2,3,4,5,6,9,10,12] ∧
      (b^3*k^2)%29 ∈ [1,2,3,7,8,10,11,12,14,15,16,17,18,19,20,21,23,24,25,26,27]) →
    (∃ a d c : ℚ, 0 < a ∧ 0 < d ∧ 0 < c ∧ a^2+d^2=c^2 ∧ a*d=4*(b:ℚ)) →
    0 < x → x < y → y ≤ 1325648472 → x.Coprime y →
    x^4+y^4=b^3*k^2 → b^3*k^2 < 3088257489493360278725196965477359217 → False

def H2 : Prop :=
  ∀ b k x y : ℕ, 10000 < b → b ≤ 30071232849 → b.primeFactors.card=4 → (∃ a c d : ℕ, a.Prime ∧ a%8=1 ∧ c.Prime ∧ c%8=1 ∧ d.Prime ∧ d%8=1 ∧
    a<c ∧ c<d ∧ d≤6569 ∧ a*c*d*d≤30071232849 ∧ a*c*d∣b ∧ (a*c*d)^3≤2*1325648472^2) → Squarefree b →
    (∀ p ∈ b.primeFactors, p % 8 = 1) → 337 ≤ k →
    (∀ p ∈ k.primeFactors, p % 8 = 1) → (29155558369 < b → k=337) →
    (b%16=1 ∧ (b^3*k^2)%5 ∈ [1,2] ∧ (b^3*k^2)%13 ∈ [1,2,3,4,5,6,9,10,12] ∧
      (b^3*k^2)%29 ∈ [1,2,3,7,8,10,11,12,14,15,16,17,18,19,20,21,23,24,25,26,27]) →
    (∃ a d c : ℚ, 0 < a ∧ 0 < d ∧ 0 < c ∧ a^2+d^2=c^2 ∧ a*d=4*(b:ℚ)) →
    0 < x → x < y → y ≤ 1325648472 → x.Coprime y →
    x^4+y^4=b^3*k^2 → b^3*k^2 < 3088257489493360278725196965477359217 → False
  
def H3 : Prop := ∀ b k x y : ℕ, 0<b → b≤30071232849 → 4≤b.primeFactors.card →
  (∀ p∈b.primeFactors,p%8=1) → ¬ (∃ a c d : ℕ, a.Prime ∧ a%8=1 ∧ c.Prime ∧ c%8=1 ∧ d.Prime ∧ d%8=1 ∧
    a<c ∧ c<d ∧ d≤6569 ∧ a*c*d*d≤30071232849 ∧ a*c*d∣b ∧ (a*c*d)^3≤2*1325648472^2) → 0<x → x<y → y≤1325648472 → x.Coprime y →
  x^4+y^4=b^3*k^2 → x^4+y^4<3088257489493360278725196965477359217 → False

theorem main : H1 → H2 → H3 → OMA.R_mo_191889_R1_H3_R1_H2_R2.H2 := by
  intro three four large b k x y lo hi card sq bp hk kp tail filt triangle xp xy yp cop eq cap
  by_cases size : b.primeFactors.card=3
  · exact three b k x y lo hi size sq bp hk kp tail filt triangle xp xy yp cop eq cap
  by_cases small : (∃ a c d : ℕ, a.Prime ∧ a%8=1 ∧ c.Prime ∧ c%8=1 ∧ d.Prime ∧ d%8=1 ∧
    a<c ∧ c<d ∧ d≤6569 ∧ a*c*d*d≤30071232849 ∧ a*c*d∣b ∧ (a*c*d)^3≤2*1325648472^2)
  · exact four b k x y lo hi (by omega) small sq bp hk kp tail filt triangle xp xy yp cop eq cap
  · exact large b k x y (by omega) hi (by omega) bp small xp xy yp cop eq (eq ▸ cap)
end OMA.R_mo_191889_R1_H3_R1_H2_R2_H2_R1
