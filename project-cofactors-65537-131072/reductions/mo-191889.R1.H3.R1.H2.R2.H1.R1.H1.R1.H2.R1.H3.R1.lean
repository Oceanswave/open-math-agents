import OMAReductions.R_mo_191889_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1

/-! A bounded Gaussian cofactor chart excludes the possible representations for each k. The descent and periodic sieve build on @wtho704. Credit: @Oceanswave. -/
namespace OMA.R_mo_191889_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1_H3_R1

def H1 : Prop := ∀ b k x y:ℕ,97281≤k → k<101377 → (∀ p∈k.primeFactors,p%8=1) →
    x.Coprime y → x^4+y^4=b^3*k^2 → b^3*k^2<3088257489493360278725196965477359217 → False

def H2 : Prop := ∀ b k x y:ℕ,101377≤k → k<105473 → (∀ p∈k.primeFactors,p%8=1) →
    x.Coprime y → x^4+y^4=b^3*k^2 → b^3*k^2<3088257489493360278725196965477359217 → False

def H3 : Prop := ∀ b k x y:ℕ,105473≤k → k<109313 → (∀ p∈k.primeFactors,p%8=1) →
    x.Coprime y → x^4+y^4=b^3*k^2 → b^3*k^2<3088257489493360278725196965477359217 → False

def H4 : Prop := ∀ b k x y:ℕ,109313≤k → k<113409 → (∀ p∈k.primeFactors,p%8=1) →
    x.Coprime y → x^4+y^4=b^3*k^2 → b^3*k^2<3088257489493360278725196965477359217 → False

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_191889_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.H3 := by
  intro run0 run1 run2 run3 b k x y lo high primes cop eq under
  by_cases lt101377:k<101377
  · exact run0 b k x y (by omega) (by omega) primes cop eq under
  by_cases lt105473:k<105473
  · exact run1 b k x y (by omega) (by omega) primes cop eq under
  by_cases lt109313:k<109313
  · exact run2 b k x y (by omega) (by omega) primes cop eq under
  exact run3 b k x y (by omega) (by omega) primes cop eq under
end OMA.R_mo_191889_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1_H3_R1
