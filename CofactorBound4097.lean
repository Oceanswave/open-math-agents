import CofactorBand
import ExtendedBand1
import ExtendedBand2
import ExtendedBand3
import SecondBand1
import SecondBand2
import SecondBand3

namespace PowerfulCofactorCharts
theorem lower4097 {b k x y : ℕ} (start : 337≤k) (factors : ∀ p∈k.primeFactors,p%8=1)
    (cop : x.Coprime y) (eq : x^4+y^4=b^3*k^2) (limit : b^3*k^2<3088257489493360278725196965477359217) :
    4097≤k ∧ b≤5687575723 := by
  have big : 4097≤k := by
    by_contra! small
    by_cases a : k<697
    · exact SmallCofactorBand.finish b k x y start a factors cop eq limit
    by_cases c : k<1201
    · exact ExtendedCofactors1.finish b k x y (by omega) c factors cop eq limit
    by_cases d : k<1553
    · exact ExtendedCofactors2.finish b k x y (by omega) d factors cop eq limit
    by_cases e : k<2049
    · exact ExtendedCofactors3.finish b k x y (by omega) e factors cop eq limit
    by_cases f : k<2705
    · exact SecondCofactors1.finish b k x y (by omega) f factors cop eq limit
    by_cases g : k<3377
    · exact SecondCofactors2.finish b k x y (by omega) g factors cop eq limit
    exact SecondCofactors3.finish b k x y (by omega) small factors cop eq limit
  refine ⟨big,?_⟩
  by_contra! bad
  have bound:=Nat.mul_le_mul (Nat.pow_le_pow_left (show 5687575724≤b by omega) 3) (Nat.pow_le_pow_left big 2)
  exact (not_lt_of_ge (le_trans (by decide : 3088257489493360278725196965477359217≤5687575724^3*4097^2) bound)) limit
end PowerfulCofactorCharts

