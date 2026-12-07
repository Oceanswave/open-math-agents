import CofactorBound20481
import TriplesByLargestPair
import PossibleBlock0
import PossibleBlock64
import TightGroup0
import TightGroup16
import TightGroup32
import TightGroup48
import TightGroup64
import TightGroup80
import TightGroup96
import TightGroup112
open private PowerfulEuclid.Three.lower_primes from ThreeRemaining
namespace PowerfulEuclid.Three
open PrimeFactorBound PrimeFactorBound.SmallComplement

private theorem partial_pair {p d : ℕ} (prime : p.Prime) (mod : p%8=1) (inside : Possible p d) (dp : d.Prime) (dm : d%8=1) (small : p<1024) : ExcludesPrime (p*d) := by
  by_cases cut : p/8<64
  · exact possibleBlock0 prime mod inside dp dm (by omega) cut
  exact possibleBlock64 prime mod inside dp dm (by omega) (by omega)

private theorem partial_tight {a c d : ℕ} (ac : a<c) (cd : c<d) (ap : a.Prime) (am : a%8=1) (prime : c.Prime) (mod : c%8=1) (dp : d.Prime) (dm : d%8=1) (small : c*d<1520417) (big : 4578170<a*c*d) (shape : (a*c*d)%16=1) (bound : c<1024) : Excludes (a*c*d) (a*c*d) := by
  by_cases z0 : c/8<16
  · exact TightTriple.tightGroup0 ac cd ap am prime mod dp dm small big shape (by omega) z0
  by_cases z16 : c/8<32
  · exact TightTriple.tightGroup16 ac cd ap am prime mod dp dm small big shape (by omega) z16
  by_cases z32 : c/8<48
  · exact TightTriple.tightGroup32 ac cd ap am prime mod dp dm small big shape (by omega) z32
  by_cases z48 : c/8<64
  · exact TightTriple.tightGroup48 ac cd ap am prime mod dp dm small big shape (by omega) z48
  by_cases z64 : c/8<80
  · exact TightTriple.tightGroup64 ac cd ap am prime mod dp dm small big shape (by omega) z64
  by_cases z80 : c/8<96
  · exact TightTriple.tightGroup80 ac cd ap am prime mod dp dm small big shape (by omega) z80
  by_cases z96 : c/8<112
  · exact TightTriple.tightGroup96 ac cd ap am prime mod dp dm small big shape (by omega) z96
  exact TightTriple.tightGroup112 ac cd ap am prime mod dp dm small big shape (by omega) (by omega)

theorem quarter_triple_shape1024 {b k x y : ℕ}
    (sq : Squarefree b) (size : b.primeFactors.card=3) (allowed : ∀ p∈b.primeFactors,p%8=1)
    (mod : b%16=1) (start : 337≤k) (allowedK : ∀ p∈k.primeFactors,p%8=1)
    (xp : 0<x) (xy : x<y) (yp : y≤1325648472) (cop : x.Coprime y)
    (eq : x^4+y^4=b^3*k^2) (limit : b^3*k^2<3088257489493360278725196965477359217) :
    17843200≤b ∧ ∃ a c d : ℕ, Five.Good a ∧ Five.Good c ∧ Five.Good d ∧ a<c ∧ c<d ∧ b=a*c*d ∧
      1024≤c ∧ d≤89436 := by
  obtain ⟨big,old,_,a,c,d,ha,hc,hd,ac,cd,prod,dsmall,_,_⟩:=
    remaining_three_small_divisors sq size allowed mod start allowedK xp xy yp cop eq limit
  obtain ⟨_,bmax⟩:=PowerfulCofactorCharts.lower20481 start allowedK cop eq limit
  obtain ⟨amin,cmin⟩:=PowerfulEuclid.Three.lower_primes ha hc ac
  have lim : x^4+y^4<N:=eq ▸ limit
  have cap : a*c*d≤2257391423:=prod ▸ (by omega : b≤2257391423)
  have first (small : a<1024) : a*d<1520417:=by
    by_contra! high
    have ok:=partial_pair ha.1 ha.2 (possible_first ac cd cap high dsmall) hd.1 hd.2 small
    exact eliminate_pair ok hc.1 hc.2 high (by rw [prod];ring) old xp xy yp cop eq lim
  have cm : 1024≤c:=by
    by_contra! low
    have small:=first (by omega)
    by_cases large : 1520417≤c*d
    · have ok:=partial_pair hc.1 hc.2 (possible_middle amin cd cap small large) hd.1 hd.2 (by omega)
      exact eliminate_pair ok ha.1 ha.2 large (by rw [prod];ring) old xp xy yp cop eq lim
    · have ok:=partial_tight ac cd ha.1 ha.2 hc.1 hc.2 hd.1 hd.2 (by omega) (prod ▸ big) (prod ▸ mod) low
      exact ok b k x y prod.le (prod ▸ dvd_refl _) xp xy yp cop eq lim
  have cdmin : 1025≤d:=by omega
  have lower:=Nat.mul_le_mul (Nat.mul_le_mul amin cm) cdmin
  have upper : d≤89436:=by
    by_cases minimal : a<1024
    · have f:=first minimal
      have u:=Nat.mul_le_mul_right d amin
      omega
    · by_contra! high
      have la : 1024≤a:=by omega
      have lc : 1024≤c:=by omega
      have large:=Nat.mul_le_mul (Nat.mul_le_mul la lc) high
      omega
  exact ⟨prod.symm ▸ lower,a,c,d,ha,hc,hd,ac,cd,prod,cm,upper⟩
#print axioms quarter_triple_shape1024
end PowerfulEuclid.Three
