import OneOrTwoFactors
import SemiRange500001to1520417
import PrimeSqRange1000001to1520417
import PrimeSqRange700001to1000001
import PrimeSqRange500001to700001
namespace PowerfulEuclid
theorem no_middle_squarefree {b k x y : ℕ} (lo : 500001≤b) (hi : b<1520417)
    (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (mod : b%16=1)
    (start : 337≤k) (allowedK : ∀ p∈k.primeFactors,p%8=1)
    (xp : 0<x) (xy : x<y) (yp : y≤1325648472) (cop : x.Coprime y)
    (eq : x^4+y^4=b^3*k^2) (limit : b^3*k^2<3088257489493360278725196965477359217) : False := by
  apply no_interval lo hi (by decide) (by decide) _
    (fun p q => @Cube.Primitive.semiRange500001 p q) sq allowed mod start allowedK xp xy yp cop eq limit
  intro p pr md lo hi
  by_cases low : p<700001
  · exact Cube.Primitive.primes500001to700001 pr md lo low
  by_cases mid : p<1000001
  · exact Cube.Primitive.primes700001to1000001 pr md (by omega) mid
  exact Cube.Primitive.primes1000001to1520417 pr md (by omega) hi
#print axioms no_middle_squarefree
end PowerfulEuclid

