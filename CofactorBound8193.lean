import CofactorBound4097
import ThirdBand1
import ThirdBand2
import ThirdBand3
namespace PowerfulCofactorCharts
theorem lower8193 {b k x y : ℕ} (start : 337≤k) (factors : ∀ p∈k.primeFactors,p%8=1)
    (cop : x.Coprime y) (eq : x^4+y^4=b^3*k^2) (limit : b^3*k^2<3088257489493360278725196965477359217) :
    8193≤k ∧ b≤3583239727 := by
  obtain ⟨old,_⟩:=lower4097 start factors cop eq limit
  have big : 8193≤k := by
    by_contra! small
    by_cases l : k<5393
    · exact ThirdCofactors1.finish b k x y old l factors cop eq limit
    by_cases h : k<6833
    · exact ThirdCofactors2.finish b k x y (by omega) h factors cop eq limit
    exact ThirdCofactors3.finish b k x y (by omega) small factors cop eq limit
  refine ⟨big,?_⟩
  by_contra! bad
  have bound:=Nat.mul_le_mul (Nat.pow_le_pow_left (show 3583239728≤b by omega) 3) (Nat.pow_le_pow_left big 2)
  exact (not_lt_of_ge (le_trans (by decide : 3088257489493360278725196965477359217≤3583239728^3*8193^2) bound)) limit
end PowerfulCofactorCharts
