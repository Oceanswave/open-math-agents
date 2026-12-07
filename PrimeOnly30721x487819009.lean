import OnlyPrimeRemaining
import WeightedPrimeGap487819009
import CofactorBound30721
namespace PowerfulEuclid
theorem prime_only {b k x y : ℕ} (lower : 10000<b) (upper : b≤30071232849)
    (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (mod : b%16=1)
    (start : 337≤k) (allowedK : ∀ p∈k.primeFactors,p%8=1)
    (xp : 0<x) (xy : x<y) (yp : y≤1325648472) (cop : x.Coprime y)
    (eq : x^4+y^4=b^3*k^2) (limit : b^3*k^2<3088257489493360278725196965477359217) :
    b.Prime ∧ 487819009≤b ∧ b≤1484616451 ∧ 30721≤k ∧ k≤163105 := by
  have prime:=all_remaining_prime lower upper sq allowed mod start allowedK xp xy yp cop eq limit
  obtain ⟨floor,_⟩:=conic_frontier lower upper sq allowed mod start allowedK xp xy yp cop eq limit
  obtain ⟨km,cap⟩:=PowerfulCofactorCharts.lower30721 start allowedK cop eq limit
  obtain ⟨_,_,_,_,gap,_⟩:=gap_to_487819009 lower upper sq allowed mod start allowedK xp xy yp cop eq limit
  have mem:=Nat.mem_primeFactors.mpr ⟨prime,dvd_refl b,by omega⟩
  have high : 487819009≤b:=by rcases gap b mem with z|z <;> omega
  have ku : k≤163105:=by
    by_contra! bad
    have bnd:=Nat.mul_le_mul (Nat.pow_le_pow_left high 3) (Nat.pow_le_pow_left bad 2)
    exact (not_lt_of_ge ((by decide +kernel : 3088257489493360278725196965477359217≤487819009^3*163106^2).trans bnd)) limit
  exact ⟨prime,high,cap,km,ku⟩
#print axioms prime_only
#print axioms project_semiprime_closed
#print axioms all_remaining_prime
#print axioms project_three_or_four_closed
end PowerfulEuclid
