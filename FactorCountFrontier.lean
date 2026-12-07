import FourExcluded
import FiveAll
import RemainingThreeSmallDivisors
namespace PowerfulEuclid

theorem factor_count_frontier {b k x y : ℕ} (pos : 0<b) (hi : b≤30071232849)
    (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (mod : b%16=1)
    (start : 337≤k) (allowedK : ∀ p∈k.primeFactors,p%8=1)
    (xp : 0<x) (xy : x<y) (yp : y≤1325648472) (cop : x.Coprime y)
    (eq : x^4+y^4=b^3*k^2) (limit : b^3*k^2<3088257489493360278725196965477359217) :
    9377≤k ∧ b≤3274878739 ∧ b.primeFactors.card≤3 ∧
    (b.primeFactors.card=3 → 4578170<b ∧ ∃ a c d : ℕ,
      Five.Good a ∧ Five.Good c ∧ Five.Good d ∧ a<c ∧ c<d ∧ b=a*c*d ∧ d<1520417 ∧
      (a=17 → d<89441 ∨ 100001≤d) ∧ (a=41 → d<37089 ∨ 60001≤d)) := by
  obtain ⟨kmin,bmax⟩:=PowerfulCofactorCharts.lower9377 start allowedK cop eq limit
  have small : x^4+y^4<3088257489493360278725196965477359217:=eq ▸ limit
  refine ⟨kmin,bmax,?_,?_⟩
  · by_contra! more
    by_cases four : b.primeFactors.card=4
    · exact no_four pos hi sq four allowed xp xy yp cop eq small
    · exact Five.excluded allowed (by omega) pos hi xp xy yp cop eq small
  · intro three
    obtain ⟨large,_,_,rem⟩:=Three.remaining_three_small_divisors sq three allowed mod start allowedK xp xy yp cop eq limit
    exact ⟨large,rem⟩

#print axioms factor_count_frontier
end PowerfulEuclid

