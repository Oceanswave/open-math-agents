import CofactorSecondR

/-! Exclude Gaussian cofactors 4097 through 8192 by primitive Gaussian factorization and modular square obstructions. Gaussian descent by @wtho704, fixed-cofactor method by @Kay0k1. Credit: @Oceanswave. -/
namespace OMA.R_mo_191889_R1_H3_R1_H2_R3_H2_R1_H4_R1_H4_R1
def H1 : Prop := ∀ b k x y : ℕ,4097≤k → k<5393 → (∀ p∈k.primeFactors,p%8=1) → x.Coprime y → x^4+y^4=b^3*k^2 → b^3*k^2<3088257489493360278725196965477359217 → False
def H2 : Prop := ∀ b k x y : ℕ,5393≤k → k<6833 → (∀ p∈k.primeFactors,p%8=1) → x.Coprime y → x^4+y^4=b^3*k^2 → b^3*k^2<3088257489493360278725196965477359217 → False
def H3 : Prop := ∀ b k x y : ℕ,6833≤k → k<8193 → (∀ p∈k.primeFactors,p%8=1) → x.Coprime y → x^4+y^4=b^3*k^2 → b^3*k^2<3088257489493360278725196965477359217 → False
def H4 : Prop :=
  ∀ b k x y : ℕ, 10000 < b → b ≤ 3583239727 → Squarefree b →
    (∀ p ∈ b.primeFactors, p % 8 = 1) → 8193 ≤ k →
    (∀ p ∈ k.primeFactors, p % 8 = 1) → 
    (b%16=1 ∧ (b^3*k^2)%5 ∈ [1,2] ∧ (b^3*k^2)%13 ∈ [1,2,3,4,5,6,9,10,12] ∧
      (b^3*k^2)%29 ∈ [1,2,3,7,8,10,11,12,14,15,16,17,18,19,20,21,23,24,25,26,27]) →
    (∃ a d c : ℚ, 0 < a ∧ 0 < d ∧ 0 < c ∧ a^2+d^2=c^2 ∧ a*d=4*(b:ℚ)) →
    0 < x → x < y → y ≤ 1325648472 → x.Coprime y →
    x^4+y^4=b^3*k^2 → b^3*k^2 < 3088257489493360278725196965477359217 → False
theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_191889_R1_H3_R1_H2_R3_H2_R1_H4_R1.H4 := by
  intro band1 band2 band3 remaining b k x y lo hi square bp kl kp filter three xp xy yp cop eq size
  by_cases a : k<5393
  · exact band1 b k x y kl a kp cop eq size
  by_cases c : k<6833
  · exact band2 b k x y (by omega) c kp cop eq size
  by_cases d : k<8193
  · exact band3 b k x y (by omega) d kp cop eq size
  have kd : 8193≤k := by omega
  have bound : b≤3583239727 := by
    by_contra! out
    have large:=Nat.mul_le_mul (Nat.pow_le_pow_left (show 3583239728≤b by omega) 3) (Nat.pow_le_pow_left kd 2)
    exact (not_lt_of_ge (le_trans (by decide : 3088257489493360278725196965477359217≤3583239728^3*8193^2) large)) size
  exact remaining b k x y lo bound square bp kd kp filter three xp xy yp cop eq size
end OMA.R_mo_191889_R1_H3_R1_H2_R3_H2_R1_H4_R1_H4_R1
