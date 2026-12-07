import PrimeSqRange150001to200001
import PrimeSqRange200001to250001
import NoMiddleFrom250001
import SemiRange150001to250001
namespace PowerfulEuclid
theorem noMiddleFrom150001 {b k x y : ℕ} (lo : 150001≤b) (hi : b<1520417)
    (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (mod : b%16=1)
    (start : 337≤k) (allowedK : ∀ p∈k.primeFactors,p%8=1)
    (xp : 0<x) (xy : x<y) (yp : y≤1325648472) (cop : x.Coprime y)
    (eq : x^4+y^4=b^3*k^2) (limit : b^3*k^2<3088257489493360278725196965477359217) : False := by
  by_cases top : 250001≤b
  · exact noMiddleFrom250001 top hi sq allowed mod start allowedK xp xy yp cop eq limit
  apply no_interval (U:=250001) lo (by omega) (by decide) (by decide) _ (fun p q => @Cube.Primitive.semiRange150001 p q) sq allowed mod start allowedK xp xy yp cop eq limit
  intro p pr md lo hi
  by_cases h200001 : p<200001
  · exact Cube.Primitive.primes150001to200001 pr md (by omega) h200001
  exact Cube.Primitive.primes200001to250001 pr md (by omega) (by omega)
#print axioms noMiddleFrom150001
end PowerfulEuclid
