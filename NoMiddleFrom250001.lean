import PrimeSqRange250001to350001
import PrimeSqRange350001to500001
import NoMiddleSquarefree
import SemiRange250001to500001
namespace PowerfulEuclid
theorem noMiddleFrom250001 {b k x y : ℕ} (lo : 250001≤b) (hi : b<1520417)
    (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (mod : b%16=1)
    (start : 337≤k) (allowedK : ∀ p∈k.primeFactors,p%8=1)
    (xp : 0<x) (xy : x<y) (yp : y≤1325648472) (cop : x.Coprime y)
    (eq : x^4+y^4=b^3*k^2) (limit : b^3*k^2<3088257489493360278725196965477359217) : False := by
  by_cases top : 500001≤b
  · exact no_middle_squarefree top hi sq allowed mod start allowedK xp xy yp cop eq limit
  apply no_interval (U:=500001) lo (by omega) (by decide) (by decide) _ (fun p q => @Cube.Primitive.semiRange250001 p q) sq allowed mod start allowedK xp xy yp cop eq limit
  intro p pr md lo hi
  by_cases h350001 : p<350001
  · exact Cube.Primitive.primes250001to350001 pr md (by omega) h350001
  exact Cube.Primitive.primes350001to500001 pr md (by omega) (by omega)
#print axioms noMiddleFrom250001
end PowerfulEuclid
