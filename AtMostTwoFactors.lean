import MiddleExclusions256to512At28673
import MidSheetBlock2048
import MidSheetBlock2304
import MidSheetBlock2560
import MidSheetBlock2816
import MidSheetBlock3072
import MidSheetBlock3328
import MidSheetBlock3584
import MidSheetBlock3840
namespace PowerfulEuclid
theorem at_most_two_factors {b k x y : ℕ} (lower : 10000<b) (upper : b≤30071232849)
    (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (mod : b%16=1)
    (start : 337≤k) (allowedK : ∀ p∈k.primeFactors,p%8=1)
    (xp : 0<x) (xy : x<y) (yp : y≤1325648472) (cop : x.Coprime y)
    (eq : x^4+y^4=b^3*k^2) (limit : b^3*k^2<3088257489493360278725196965477359217) : b.primeFactors.card≤2 := by
  have under : x^4+y^4<3088257489493360278725196965477359217:=eq ▸ limit
  have bound:=at_most_three (by omega : 0<b) upper sq allowed xp xy yp cop eq under
  by_contra! large
  obtain ⟨a,c,d,ap,cp,dp,ac,cd,prod,_,pair,cl,cu,_,_⟩:=
    PrimeFactorBound.SmallComplement.middle_window_256_512 lower upper sq allowed mod start allowedK xp xy yp cop eq limit (by omega)
  have amin : 17≤a:=by
    by_contra! no
    exact (by decide +kernel : ∀ i:Fin 17,i.val.Prime → i.val%8≠1) ⟨a,no⟩ ap.1 ap.2
  have cap:=(PowerfulCofactorCharts.lower28673 start allowedK cop eq limit).2
  have mult : b=a*(c*d):=by rw [prod,Nat.mul_assoc]
  have cut : 17*(c*d)≤1554494099:=by
    have m:=Nat.mul_le_mul_right (c*d) amin
    rw [←mult] at m;exact m.trans cap
  have divides : c*d∣b:=mult ▸ dvd_mul_left (c*d) a
  have elim (h:PrimeFactorBound.Excludes 1554494099 (c*d)) : False:=
    h b k x y cap divides xp xy yp cop eq under
  by_cases h2048 : c<2304
  · exact elim (PrimeFactorBound.GeneralSheets.midBlock2048 cp.1 cp.2 dp.1 dp.2 cd pair cut (by omega) h2048)
  by_cases h2304 : c<2560
  · exact elim (PrimeFactorBound.GeneralSheets.midBlock2304 cp.1 cp.2 dp.1 dp.2 cd pair cut (by omega) h2304)
  by_cases h2560 : c<2816
  · exact elim (PrimeFactorBound.GeneralSheets.midBlock2560 cp.1 cp.2 dp.1 dp.2 cd pair cut (by omega) h2560)
  by_cases h2816 : c<3072
  · exact elim (PrimeFactorBound.GeneralSheets.midBlock2816 cp.1 cp.2 dp.1 dp.2 cd pair cut (by omega) h2816)
  by_cases h3072 : c<3328
  · exact elim (PrimeFactorBound.GeneralSheets.midBlock3072 cp.1 cp.2 dp.1 dp.2 cd pair cut (by omega) h3072)
  by_cases h3328 : c<3584
  · exact elim (PrimeFactorBound.GeneralSheets.midBlock3328 cp.1 cp.2 dp.1 dp.2 cd pair cut (by omega) h3328)
  by_cases h3584 : c<3840
  · exact elim (PrimeFactorBound.GeneralSheets.midBlock3584 cp.1 cp.2 dp.1 dp.2 cd pair cut (by omega) h3584)
  exact elim (PrimeFactorBound.GeneralSheets.midBlock3840 cp.1 cp.2 dp.1 dp.2 cd pair cut (by omega) cu)
#print axioms at_most_two_factors
end PowerfulEuclid
