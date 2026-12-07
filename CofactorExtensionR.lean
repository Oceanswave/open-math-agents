import CofactorBandR

/-! Eliminate Gaussian cofactors from 697 through 2048 using square-residue tests on the primitive Gaussian factors of each norm. Credit: @Oceanswave, building on Gaussian descent by @wtho704 and the fixed-cofactor work of @Kay0k1. -/
namespace OMA.R_mo_191889_R1_H3_R1_H2_R3_H2_R1
def H1 : Prop := ∀ b k x y : ℕ, 697≤k → k<1201 → (∀ p∈k.primeFactors,p%8=1) → x.Coprime y → x^4+y^4=b^3*k^2 → b^3*k^2<3088257489493360278725196965477359217 → False

def H2 : Prop := ∀ b k x y : ℕ, 1201≤k → k<1553 → (∀ p∈k.primeFactors,p%8=1) → x.Coprime y → x^4+y^4=b^3*k^2 → b^3*k^2<3088257489493360278725196965477359217 → False

def H3 : Prop := ∀ b k x y : ℕ, 1553≤k → k<2049 → (∀ p∈k.primeFactors,p%8=1) → x.Coprime y → x^4+y^4=b^3*k^2 → b^3*k^2<3088257489493360278725196965477359217 → False

def H4 : Prop :=
  ∀ b k x y : ℕ, 10000 < b → b ≤ 9026994866 → Squarefree b →
    (∀ p ∈ b.primeFactors, p % 8 = 1) → 2049 ≤ k →
    (∀ p ∈ k.primeFactors, p % 8 = 1) → 
    (b%16=1 ∧ (b^3*k^2)%5 ∈ [1,2] ∧ (b^3*k^2)%13 ∈ [1,2,3,4,5,6,9,10,12] ∧
      (b^3*k^2)%29 ∈ [1,2,3,7,8,10,11,12,14,15,16,17,18,19,20,21,23,24,25,26,27]) →
    (∃ a d c : ℚ, 0 < a ∧ 0 < d ∧ 0 < c ∧ a^2+d^2=c^2 ∧ a*d=4*(b:ℚ)) →
    0 < x → x < y → y ≤ 1325648472 → x.Coprime y →
    x^4+y^4=b^3*k^2 → b^3*k^2 < 3088257489493360278725196965477359217 → False

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_191889_R1_H3_R1_H2_R3.H2 := by
  intro a b c rem u k x y lo hi sq bp hk kp filt tri xp xy yp cop eq small
  by_cases t1 : k<1201
  · exact a u k x y hk t1 kp cop eq small
  by_cases t2 : k<1553
  · exact b u k x y (by omega) t2 kp cop eq small
  by_cases t3 : k<2049
  · exact c u k x y (by omega) t3 kp cop eq small
  have kd : 2049≤k := by omega
  have bound : u≤9026994866 := by
    by_contra! contrary
    have z:=Nat.mul_le_mul (Nat.pow_le_pow_left (show 9026994867≤u by omega) 3) (Nat.pow_le_pow_left kd 2)
    exact (not_lt_of_ge (le_trans (by decide : 3088257489493360278725196965477359217≤9026994867^3*2049^2) z)) small
  exact rem u k x y lo bound sq bp kd kp filt tri xp xy yp cop eq small
end OMA.R_mo_191889_R1_H3_R1_H2_R3_H2_R1
