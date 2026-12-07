import ConicSpan10001to150001
import TriplePairFloor
namespace PowerfulEuclid
open Cube.Primitive
theorem excludeBelow150001 {b k x y : ℕ} (lower : 10000<b) (upper : b≤30071232849)
    (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (mod : b%16=1)
    (start : 337≤k) (allowedK : ∀ p∈k.primeFactors,p%8=1)
    (xp : 0<x) (xy : x<y) (yp : y≤1325648472) (cop : x.Coprime y)
    (eq : x^4+y^4=b^3*k^2) (limit : b^3*k^2<3088257489493360278725196965477359217) : 150001≤b := by
  by_contra! small
  have ct:=at_most_three (by omega : 0<b) upper sq allowed xp xy yp cop eq (show x^4+y^4<3088257489493360278725196965477359217 from eq ▸ limit)
  obtain ⟨_,_,triple⟩:=composite_shapes lower upper sq allowed mod start allowedK xp xy yp cop eq limit
  have size : b.primeFactors.card≤2:=by
    by_contra! large
    have bound:=(triple (by omega)).1
    omega
  exact conicSpan10001to150001 (by omega) (by omega) mod sq allowed size k x y (Three.cofactor_square (by omega) allowedK) xp xy yp cop eq (eq ▸ limit)
#print axioms excludeBelow150001
end PowerfulEuclid
