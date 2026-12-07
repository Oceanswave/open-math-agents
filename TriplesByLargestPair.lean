import PairUse
import SmallPairTriples
import RemainingThreeSmallDivisors
open private PowerfulEuclid.Three.lower_primes from ThreeRemaining
namespace PowerfulEuclid.Three
open PowerfulEuclid.PrimeFactorBound PowerfulEuclid.PrimeFactorBound.SmallComplement

theorem exclude_from_pair_tests {b k x y : ℕ}
    (pair : ∀ p d : ℕ, p.Prime → p%8=1 → Possible p d → d.Prime → d%8=1 → 17≤p → ExcludesPrime (p*d))
    (tight : ∀ a c d : ℕ, a<c → c<d → a.Prime → a%8=1 → c.Prime → c%8=1 → d.Prime → d%8=1 →
      c*d<1520417 → 4578170<a*c*d → (a*c*d)%16=1 → Excludes (a*c*d) (a*c*d))
    (sq : Squarefree b) (size : b.primeFactors.card=3) (allowed : ∀ p∈b.primeFactors,p%8=1)
    (mod : b%16=1) (start : 337≤k) (allowedK : ∀ p∈k.primeFactors,p%8=1)
    (xp : 0<x) (xy : x<y) (yp : y≤1325648472) (cop : x.Coprime y)
    (eq : x^4+y^4=b^3*k^2) (limit : b^3*k^2<3088257489493360278725196965477359217)
    (cap : b≤2257391423) : False := by
  obtain ⟨big,old,_,a,c,d,ha,hc,hd,ac,cd,rfl,dsmall,_,_⟩:=
    remaining_three_small_divisors sq size allowed mod start allowedK xp xy yp cop eq limit
  have lim : x^4+y^4<N:=eq ▸ limit
  obtain ⟨amin,cmin⟩:=PowerfulEuclid.Three.lower_primes ha hc ac
  by_cases ad : 1520417≤a*d
  · have clear:=pair a d ha.1 ha.2 (possible_first ac cd cap ad dsmall) hd.1 hd.2 amin
    exact eliminate_pair clear hc.1 hc.2 ad (show a*c*d=(a*d)*c by ring) old xp xy yp cop eq lim
  by_cases cdlarge : 1520417≤c*d
  · have clear:=pair c d hc.1 hc.2 (possible_middle amin cd cap (by omega) cdlarge) hd.1 hd.2 (by omega)
    exact eliminate_pair clear ha.1 ha.2 cdlarge (show a*c*d=(c*d)*a by ring) old xp xy yp cop eq lim
  exact tight a c d ac cd ha.1 ha.2 hc.1 hc.2 hd.1 hd.2 (by omega) big mod _ k x y (le_refl _) (dvd_refl _) xp xy yp cop eq lim
end PowerfulEuclid.Three

