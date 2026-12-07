import FinitePrimePairsEvidence
import ThreeFactorProjectEvidence
import WeightedPrimeGap395544321
import CofactorBound28673
import SmallSemiHigh20480
import SmallSemiHigh20992
import SmallSemiHigh21504
import SmallSemiHigh22016
import FourSheetRow22528
import BoundSemiRow46080
import BoundSemiRow47104
import BoundSemiRow48128
import BoundSemiRow49152
import FourSheetRow50176
import FourSheetRow51200
import FourSheetRow52224
import FourSheetRow53248
import FourSheetRow54272
import FourSheetRow55296
import FourSheetRow56320
import FourSheetRow57344
import FourSheetRow58368
import FourSheetRow59392
import FourSheetRow60416
import FourSheetRow61440
import FourSheetRow62464
import FourSheetRow63488
import FourSheetRow64512
import FourSheetRow65536
import FourSheetRow66560
import FourSheetRow67584
import FourSheetRow68608
import FourSheetRow69632
import FourSheetRow70656
import FourSheetRow71680
import FourSheetRow72704
import FourSheetRow73728
import FourSheetRow74752
import FourSheetRow75776
import FourSheetRow76800
import FourSheetRow77824
import FourSheetRow78848
import FourSheetRow79872
namespace PowerfulEuclid
private theorem lowerScreen {a d:ℕ} (ap:Five.Good a) (dp:Five.Good d) (lt:a<d) (big:1520417≤a*d) (shape:(a*d)%16=1) (cap:a*d≤1554494099) (dl:20480≤d) (du:d<23552) : PrimeFactorBound.Excludes (a*d) (a*d):=by
  by_cases h20992:d<20992
  · exact PrimeFactorBound.SmallSemiprime.high20480 ap.1 ap.2 dp.1 dp.2 lt big shape (by omega) (by omega)
  by_cases h21504:d<21504
  · exact PrimeFactorBound.SmallSemiprime.high20992 ap.1 ap.2 dp.1 dp.2 lt big shape (by omega) (by omega)
  by_cases h22016:d<22016
  · exact PrimeFactorBound.SmallSemiprime.high21504 ap.1 ap.2 dp.1 dp.2 lt big shape (by omega) (by omega)
  by_cases h22528:d<22528
  · exact PrimeFactorBound.SmallSemiprime.high22016 ap.1 ap.2 dp.1 dp.2 lt big shape (by omega) (by omega)
  exact PrimeFactorBound.ShortPairs.fourSheetRow22528 ap.1 ap.2 dp.1 dp.2 lt big shape (by omega) (by omega) (by omega)
private theorem upperScreen {a d:ℕ} (ap:Five.Good a) (dp:Five.Good d) (lt:a<d) (big:1520417≤a*d) (shape:(a*d)%16=1) (cap:a*d≤1554494099) (dl:46080≤d) (du:d<80896) : PrimeFactorBound.Excludes (a*d) (a*d):=by
  by_cases h47104:d<47104
  · exact PrimeFactorBound.SmallSemiprime.row46080 ap.1 ap.2 dp.1 dp.2 lt big shape (by omega) (by omega) (by omega)
  by_cases h48128:d<48128
  · exact PrimeFactorBound.SmallSemiprime.row47104 ap.1 ap.2 dp.1 dp.2 lt big shape (by omega) (by omega) (by omega)
  by_cases h49152:d<49152
  · exact PrimeFactorBound.SmallSemiprime.row48128 ap.1 ap.2 dp.1 dp.2 lt big shape (by omega) (by omega) (by omega)
  by_cases h50176:d<50176
  · exact PrimeFactorBound.SmallSemiprime.row49152 ap.1 ap.2 dp.1 dp.2 lt big shape (by omega) (by omega) (by omega)
  by_cases h51200:d<51200
  · exact PrimeFactorBound.ShortPairs.fourSheetRow50176 ap.1 ap.2 dp.1 dp.2 lt big shape (by omega) (by omega) (by omega)
  by_cases h52224:d<52224
  · exact PrimeFactorBound.ShortPairs.fourSheetRow51200 ap.1 ap.2 dp.1 dp.2 lt big shape (by omega) (by omega) (by omega)
  by_cases h53248:d<53248
  · exact PrimeFactorBound.ShortPairs.fourSheetRow52224 ap.1 ap.2 dp.1 dp.2 lt big shape (by omega) (by omega) (by omega)
  by_cases h54272:d<54272
  · exact PrimeFactorBound.ShortPairs.fourSheetRow53248 ap.1 ap.2 dp.1 dp.2 lt big shape (by omega) (by omega) (by omega)
  by_cases h55296:d<55296
  · exact PrimeFactorBound.ShortPairs.fourSheetRow54272 ap.1 ap.2 dp.1 dp.2 lt big shape (by omega) (by omega) (by omega)
  by_cases h56320:d<56320
  · exact PrimeFactorBound.ShortPairs.fourSheetRow55296 ap.1 ap.2 dp.1 dp.2 lt big shape (by omega) (by omega) (by omega)
  by_cases h57344:d<57344
  · exact PrimeFactorBound.ShortPairs.fourSheetRow56320 ap.1 ap.2 dp.1 dp.2 lt big shape (by omega) (by omega) (by omega)
  by_cases h58368:d<58368
  · exact PrimeFactorBound.ShortPairs.fourSheetRow57344 ap.1 ap.2 dp.1 dp.2 lt big shape (by omega) (by omega) (by omega)
  by_cases h59392:d<59392
  · exact PrimeFactorBound.ShortPairs.fourSheetRow58368 ap.1 ap.2 dp.1 dp.2 lt big shape (by omega) (by omega) (by omega)
  by_cases h60416:d<60416
  · exact PrimeFactorBound.ShortPairs.fourSheetRow59392 ap.1 ap.2 dp.1 dp.2 lt big shape (by omega) (by omega) (by omega)
  by_cases h61440:d<61440
  · exact PrimeFactorBound.ShortPairs.fourSheetRow60416 ap.1 ap.2 dp.1 dp.2 lt big shape (by omega) (by omega) (by omega)
  by_cases h62464:d<62464
  · exact PrimeFactorBound.ShortPairs.fourSheetRow61440 ap.1 ap.2 dp.1 dp.2 lt big shape (by omega) (by omega) (by omega)
  by_cases h63488:d<63488
  · exact PrimeFactorBound.ShortPairs.fourSheetRow62464 ap.1 ap.2 dp.1 dp.2 lt big shape (by omega) (by omega) (by omega)
  by_cases h64512:d<64512
  · exact PrimeFactorBound.ShortPairs.fourSheetRow63488 ap.1 ap.2 dp.1 dp.2 lt big shape (by omega) (by omega) (by omega)
  by_cases h65536:d<65536
  · exact PrimeFactorBound.ShortPairs.fourSheetRow64512 ap.1 ap.2 dp.1 dp.2 lt big shape (by omega) (by omega) (by omega)
  by_cases h66560:d<66560
  · exact PrimeFactorBound.ShortPairs.fourSheetRow65536 ap.1 ap.2 dp.1 dp.2 lt big shape (by omega) (by omega) (by omega)
  by_cases h67584:d<67584
  · exact PrimeFactorBound.ShortPairs.fourSheetRow66560 ap.1 ap.2 dp.1 dp.2 lt big shape (by omega) (by omega) (by omega)
  by_cases h68608:d<68608
  · exact PrimeFactorBound.ShortPairs.fourSheetRow67584 ap.1 ap.2 dp.1 dp.2 lt big shape (by omega) (by omega) (by omega)
  by_cases h69632:d<69632
  · exact PrimeFactorBound.ShortPairs.fourSheetRow68608 ap.1 ap.2 dp.1 dp.2 lt big shape (by omega) (by omega) (by omega)
  by_cases h70656:d<70656
  · exact PrimeFactorBound.ShortPairs.fourSheetRow69632 ap.1 ap.2 dp.1 dp.2 lt big shape (by omega) (by omega) (by omega)
  by_cases h71680:d<71680
  · exact PrimeFactorBound.ShortPairs.fourSheetRow70656 ap.1 ap.2 dp.1 dp.2 lt big shape (by omega) (by omega) (by omega)
  by_cases h72704:d<72704
  · exact PrimeFactorBound.ShortPairs.fourSheetRow71680 ap.1 ap.2 dp.1 dp.2 lt big shape (by omega) (by omega) (by omega)
  by_cases h73728:d<73728
  · exact PrimeFactorBound.ShortPairs.fourSheetRow72704 ap.1 ap.2 dp.1 dp.2 lt big shape (by omega) (by omega) (by omega)
  by_cases h74752:d<74752
  · exact PrimeFactorBound.ShortPairs.fourSheetRow73728 ap.1 ap.2 dp.1 dp.2 lt big shape (by omega) (by omega) (by omega)
  by_cases h75776:d<75776
  · exact PrimeFactorBound.ShortPairs.fourSheetRow74752 ap.1 ap.2 dp.1 dp.2 lt big shape (by omega) (by omega) (by omega)
  by_cases h76800:d<76800
  · exact PrimeFactorBound.ShortPairs.fourSheetRow75776 ap.1 ap.2 dp.1 dp.2 lt big shape (by omega) (by omega) (by omega)
  by_cases h77824:d<77824
  · exact PrimeFactorBound.ShortPairs.fourSheetRow76800 ap.1 ap.2 dp.1 dp.2 lt big shape (by omega) (by omega) (by omega)
  by_cases h78848:d<78848
  · exact PrimeFactorBound.ShortPairs.fourSheetRow77824 ap.1 ap.2 dp.1 dp.2 lt big shape (by omega) (by omega) (by omega)
  by_cases h79872:d<79872
  · exact PrimeFactorBound.ShortPairs.fourSheetRow78848 ap.1 ap.2 dp.1 dp.2 lt big shape (by omega) (by omega) (by omega)
  exact PrimeFactorBound.ShortPairs.fourSheetRow79872 ap.1 ap.2 dp.1 dp.2 lt big shape (by omega) (by omega) (by omega)
theorem remaining_prime_pairs {b k x y : ℕ} (lower : 10000<b) (upper : b≤30071232849)
    (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (mod : b%16=1)
    (start : 337≤k) (allowedK : ∀ p∈k.primeFactors,p%8=1)
    (xp : 0<x) (xy : x<y) (yp : y≤1325648472) (cop : x.Coprime y)
    (eq : x^4+y^4=b^3*k^2) (limit : b^3*k^2<3088257489493360278725196965477359217) :
    b.primeFactors.card≤2 ∧ 1520417≤b ∧ b≤1554494099 ∧ 28673≤k ∧
    ((b.Prime ∧ 395544321≤b ∧ k≤223390) ∨
     (∃ a d:ℕ,Five.Good a ∧ Five.Good d ∧ a<d ∧ b=a*d ∧ a≤39427 ∧ 23552≤d ∧ d≤175000 ∧ (d<46080 ∨ 80896≤d))) := by
  have two:=at_most_two_factors lower upper sq allowed mod start allowedK xp xy yp cop eq limit
  obtain ⟨lb,_,_,prime|semi⟩:=native_two_factor_classification b k x y lower upper two sq allowed mod start allowedK xp xy yp cop eq limit
  · obtain ⟨km,cap⟩:=PowerfulCofactorCharts.lower28673 start allowedK cop eq limit
    obtain ⟨_,_,_,_,gap,_⟩:=gap_to_395544321 lower upper sq allowed mod start allowedK xp xy yp cop eq limit
    have mem:=Nat.mem_primeFactors.mpr ⟨prime.1,dvd_refl b,by omega⟩
    have high : 395544321≤b:=by rcases gap b mem with z|z <;> omega
    have ku : k≤223390:=by
      by_contra! bad
      have bnd:=Nat.mul_le_mul (Nat.pow_le_pow_left high 3) (Nat.pow_le_pow_left bad 2)
      exact (not_lt_of_ge ((by decide +kernel : 3088257489493360278725196965477359217≤395544321^3*223391^2).trans bnd)) limit
    exact ⟨two,lb,cap,km,Or.inl ⟨prime.1,high,ku⟩⟩
  · obtain ⟨km,cap⟩:=PowerfulCofactorCharts.lower28673 start allowedK cop eq limit
    obtain ⟨a,d,ap,am,dp,dm,lt,prod,_,dmin,dmax⟩:=semi
    have aa : a≤39427:=by
      by_contra! high
      have bad:=Nat.mul_le_mul high (show 39428≤d by omega)
      rw [←prod] at bad;omega
    have no (h:PrimeFactorBound.Excludes (a*d) (a*d)):False:=
      h b k x y prod.le (prod ▸ dvd_refl _) xp xy yp cop eq (eq ▸ limit)
    have lo : 23552≤d:=by
      by_contra! small
      exact no (lowerScreen ⟨ap,am⟩ ⟨dp,dm⟩ lt (prod ▸ lb) (prod ▸ mod) (prod ▸ cap) (by omega) small)
    have mid : d<46080 ∨ 80896≤d:=by
      by_contra! bad
      exact no (upperScreen ⟨ap,am⟩ ⟨dp,dm⟩ lt (prod ▸ lb) (prod ▸ mod) (prod ▸ cap) bad.1 bad.2)
    exact ⟨two,lb,cap,km,Or.inr ⟨a,d,⟨ap,am⟩,⟨dp,dm⟩,lt,prod,aa,lo,dmax,mid⟩⟩
#print axioms remaining_prime_pairs
#print axioms project_three_or_four_closed
#print axioms native_two_factor_classification
end PowerfulEuclid
