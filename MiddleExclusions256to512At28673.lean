import NarrowFactorShapes
import CofactorBound28673
import PossibleBlock0
import PossibleBlock64
import MiddleScreen128to144
import MiddleScreen144to160
import MiddleScreen160to176
import MiddleScreen176to192
import MiddleScreen192to208
import MiddleScreen208to224
import MiddleScreen224to240
import MiddleScreen240to256
import MiddleScreen512to528
import MiddleScreen528to544
import MiddleScreen544to560
import MiddleScreen560to576
import MiddleScreen576to592
import MiddleScreen592to608
import MiddleScreen608to624
import MiddleScreen624to640
import MiddleScreen640to656
import MiddleScreen656to672
import MiddleScreen672to688
import MiddleScreen688to704
import MiddleScreen704to720
import MiddleScreen720to736
import MiddleScreen736to752
import MiddleScreen752to768
import MiddleScreen768to784
import MiddleScreen784to800
import MiddleScreen800to816
import MiddleScreen816to832
import MiddleScreen832to848
import MiddleScreen848to864
import MiddleScreen864to880
import MiddleScreen880to896
import MiddleScreen896to912
import MiddleScreen912to928
import MiddleScreen928to944
import MiddleScreen944to960
import MiddleScreen960to976
import MiddleScreen976to992
import MiddleScreen992to1008
import MiddleScreen1008to1024
import MiddleScreen1024to1040
import MiddleScreen1040to1056
import MiddleScreen1056to1072
import MiddleScreen1072to1088
import MiddleScreen1088to1104
import MiddleScreen1104to1120
import MiddleScreen1120to1136
import MiddleScreen1136to1152
import MiddleScreen1152to1168
import MiddleScreen1168to1184
import MiddleScreen1184to1196
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
private theorem screened {p d : ℕ} (prime:p.Prime) (md:p%8=1) (sel:Possible p d) (dp:d.Prime) (dm:d%8=1) (bound:p/8<1196) (early:p/8<256 ∨ 512≤p/8) : ExcludesPrime (p*d) := by
  by_cases h0 : p/8<64
  · exact possibleBlock0 prime md sel dp dm (by omega) h0
  by_cases h64 : p/8<128
  · exact possibleBlock64 prime md sel dp dm (by omega) h64
  by_cases h128 : p/8<144
  · exact middle128to144 prime md sel dp dm (by omega) h128
  by_cases h144 : p/8<160
  · exact middle144to160 prime md sel dp dm (by omega) h144
  by_cases h160 : p/8<176
  · exact middle160to176 prime md sel dp dm (by omega) h160
  by_cases h176 : p/8<192
  · exact middle176to192 prime md sel dp dm (by omega) h176
  by_cases h192 : p/8<208
  · exact middle192to208 prime md sel dp dm (by omega) h192
  by_cases h208 : p/8<224
  · exact middle208to224 prime md sel dp dm (by omega) h208
  by_cases h224 : p/8<240
  · exact middle224to240 prime md sel dp dm (by omega) h224
  by_cases h240 : p/8<256
  · exact middle240to256 prime md sel dp dm (by omega) h240
  by_cases h512 : p/8<528
  · exact middle512to528 prime md sel dp dm (by omega) h512
  by_cases h528 : p/8<544
  · exact middle528to544 prime md sel dp dm (by omega) h528
  by_cases h544 : p/8<560
  · exact middle544to560 prime md sel dp dm (by omega) h544
  by_cases h560 : p/8<576
  · exact middle560to576 prime md sel dp dm (by omega) h560
  by_cases h576 : p/8<592
  · exact middle576to592 prime md sel dp dm (by omega) h576
  by_cases h592 : p/8<608
  · exact middle592to608 prime md sel dp dm (by omega) h592
  by_cases h608 : p/8<624
  · exact middle608to624 prime md sel dp dm (by omega) h608
  by_cases h624 : p/8<640
  · exact middle624to640 prime md sel dp dm (by omega) h624
  by_cases h640 : p/8<656
  · exact middle640to656 prime md sel dp dm (by omega) h640
  by_cases h656 : p/8<672
  · exact middle656to672 prime md sel dp dm (by omega) h656
  by_cases h672 : p/8<688
  · exact middle672to688 prime md sel dp dm (by omega) h672
  by_cases h688 : p/8<704
  · exact middle688to704 prime md sel dp dm (by omega) h688
  by_cases h704 : p/8<720
  · exact middle704to720 prime md sel dp dm (by omega) h704
  by_cases h720 : p/8<736
  · exact middle720to736 prime md sel dp dm (by omega) h720
  by_cases h736 : p/8<752
  · exact middle736to752 prime md sel dp dm (by omega) h736
  by_cases h752 : p/8<768
  · exact middle752to768 prime md sel dp dm (by omega) h752
  by_cases h768 : p/8<784
  · exact middle768to784 prime md sel dp dm (by omega) h768
  by_cases h784 : p/8<800
  · exact middle784to800 prime md sel dp dm (by omega) h784
  by_cases h800 : p/8<816
  · exact middle800to816 prime md sel dp dm (by omega) h800
  by_cases h816 : p/8<832
  · exact middle816to832 prime md sel dp dm (by omega) h816
  by_cases h832 : p/8<848
  · exact middle832to848 prime md sel dp dm (by omega) h832
  by_cases h848 : p/8<864
  · exact middle848to864 prime md sel dp dm (by omega) h848
  by_cases h864 : p/8<880
  · exact middle864to880 prime md sel dp dm (by omega) h864
  by_cases h880 : p/8<896
  · exact middle880to896 prime md sel dp dm (by omega) h880
  by_cases h896 : p/8<912
  · exact middle896to912 prime md sel dp dm (by omega) h896
  by_cases h912 : p/8<928
  · exact middle912to928 prime md sel dp dm (by omega) h912
  by_cases h928 : p/8<944
  · exact middle928to944 prime md sel dp dm (by omega) h928
  by_cases h944 : p/8<960
  · exact middle944to960 prime md sel dp dm (by omega) h944
  by_cases h960 : p/8<976
  · exact middle960to976 prime md sel dp dm (by omega) h960
  by_cases h976 : p/8<992
  · exact middle976to992 prime md sel dp dm (by omega) h976
  by_cases h992 : p/8<1008
  · exact middle992to1008 prime md sel dp dm (by omega) h992
  by_cases h1008 : p/8<1024
  · exact middle1008to1024 prime md sel dp dm (by omega) h1008
  by_cases h1024 : p/8<1040
  · exact middle1024to1040 prime md sel dp dm (by omega) h1024
  by_cases h1040 : p/8<1056
  · exact middle1040to1056 prime md sel dp dm (by omega) h1040
  by_cases h1056 : p/8<1072
  · exact middle1056to1072 prime md sel dp dm (by omega) h1056
  by_cases h1072 : p/8<1088
  · exact middle1072to1088 prime md sel dp dm (by omega) h1072
  by_cases h1088 : p/8<1104
  · exact middle1088to1104 prime md sel dp dm (by omega) h1088
  by_cases h1104 : p/8<1120
  · exact middle1104to1120 prime md sel dp dm (by omega) h1104
  by_cases h1120 : p/8<1136
  · exact middle1120to1136 prime md sel dp dm (by omega) h1120
  by_cases h1136 : p/8<1152
  · exact middle1136to1152 prime md sel dp dm (by omega) h1136
  by_cases h1152 : p/8<1168
  · exact middle1152to1168 prime md sel dp dm (by omega) h1152
  by_cases h1168 : p/8<1184
  · exact middle1168to1184 prime md sel dp dm (by omega) h1168
  exact middle1184to1196 prime md sel dp dm (by omega) (by omega)
open PowerfulEuclid.Three
theorem middle_window_256_512 {b k x y : ℕ} (lower : 10000<b) (upper : b≤30071232849)
    (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (mod : b%16=1)
    (start : 337≤k) (allowedK : ∀ p∈k.primeFactors,p%8=1)
    (xp : 0<x) (xy : x<y) (yp : y≤1325648472) (cop : x.Coprime y)
    (eq : x^4+y^4=b^3*k^2) (limit : b^3*k^2<3088257489493360278725196965477359217) (size:b.primeFactors.card=3) : ∃ a c d:ℕ,Five.Good a ∧ Five.Good c ∧ Five.Good d ∧ a<c ∧ c<d ∧ b=a*c*d ∧ a*d<1520417 ∧ 1520417≤c*d ∧ 2048≤c ∧ c<4096 ∧ c≤9562 ∧ d≤89436 := by
  obtain ⟨_,_,triple⟩:=composite_shapes lower upper sq allowed mod start allowedK xp xy yp cop eq limit
  obtain ⟨_,a,c,d,ap,cp,dp,ac,cd,prod,pair,_,_,_,_,dmax⟩:=triple size
  obtain ⟨_,cap⟩:=PowerfulCofactorCharts.lower28673 start allowedK cop eq limit
  have amin : 17≤a:=by
    by_contra! small
    exact (by decide +kernel : ∀ n:Fin 17,n.val.Prime → n.val%8≠1) ⟨a,small⟩ ap.1 ap.2
  have am : a≤1022:=by
    by_contra! high
    have b:=Nat.mul_le_mul high pair
    rw [←Nat.mul_assoc,←prod] at b
    omega
  have cm : c≤9562:=by
    by_contra! high
    have b:=Nat.mul_le_mul (Nat.mul_le_mul amin high) (show 9563≤d by omega)
    omega
  have under : x^4+y^4<N:=eq ▸ limit
  have cap3 : a*c*d≤2257391423:=by omega
  have small : a*d<1520417:=by
    by_contra! high
    have test:=screened ap.1 ap.2 (possible_first ac cd cap3 high (by omega)) dp.1 dp.2 (by omega) (Or.inl (by omega))
    exact eliminate_pair test cp.1 cp.2 high (by rw [prod];ring) (by omega) xp xy yp cop eq under
  have no : ¬(c/8<256 ∨ 512≤c/8):=by
    intro yes
    have test:=screened cp.1 cp.2 (possible_middle amin cd cap3 small pair) dp.1 dp.2 (by omega) yes
    exact eliminate_pair test ap.1 ap.2 pair (by rw [prod];ring) (by omega) xp xy yp cop eq under
  exact ⟨a,c,d,ap,cp,dp,ac,cd,prod,small,pair,by omega,by omega,cm,dmax⟩
#print axioms middle_window_256_512
end PowerfulEuclid.PrimeFactorBound.SmallComplement
