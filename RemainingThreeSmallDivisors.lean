import ThreeAfter3126305
import CofactorBound9377
import PrimeBand390788to456324
import PrimeBand456324to521860
import PrimeBand521860to587396
namespace PowerfulEuclid.Three
theorem remaining_three_small_divisors {b k x y : ℕ} (sq : Squarefree b) (size : b.primeFactors.card=3)
    (allowed : ∀ p∈b.primeFactors,p%8=1) (mod : b%16=1) (start : 337≤k)
    (allowedK : ∀ p∈k.primeFactors,p%8=1) (xp : 0<x) (xy : x<y) (yp : y≤1325648472)
    (cop : x.Coprime y) (eq : x^4+y^4=b^3*k^2) (limit : b^3*k^2<3088257489493360278725196965477359217) :
    4578170<b ∧ b≤3274878739 ∧ 9377≤k ∧ ∃ a c d : ℕ,
      Five.Good a ∧ Five.Good c ∧ Five.Good d ∧ a<c ∧ c<d ∧ b=a*c*d ∧ d<1520417 ∧
      (a=17 → d<89441 ∨ 100001≤d) ∧ (a=41 → d<37089 ∨ 60001≤d) := by
  obtain ⟨kl,cap⟩:=PowerfulCofactorCharts.lower9377 start allowedK cop eq limit
  obtain ⟨big,bc,_,a,c,d,ha,hc,hd,ac,cd,bd,_,branches,ad,ct⟩:=three_after3126305 sq size allowed mod start allowedK xp xy yp cop eq limit
  refine ⟨big,cap,kl,a,c,d,ha,hc,hd,ac,cd,bd,?_,ad,ct⟩
  rcases branches with low|⟨lo,rfl,rfl⟩
  · exact low
  have max : d<4699169 := by omega
  have divides : d∣b := bd ▸ dvd_mul_left _ _
  have old : b≤5687575723 := by omega
  have size' : x^4+y^4<3088257489493360278725196965477359217 := eq ▸ limit
  exfalso
  by_cases first : d<3650593
  · exact PrimeFactorBound.range3126305to3650593 hd.1 hd.2 lo first b k x y old divides xp xy yp cop eq size'
  by_cases next : d<4174881
  · exact PrimeFactorBound.range3650593to4174881 hd.1 hd.2 (by omega) next b k x y old divides xp xy yp cop eq size'
  exact PrimeFactorBound.range4174881to4699169 hd.1 hd.2 (by omega) max b k x y old divides xp xy yp cop eq size'
end PowerfulEuclid.Three
