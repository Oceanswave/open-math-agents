import CubeAll
import LargeAll
namespace PowerfulEuclid
theorem no_four {b k x y : ℕ} (pos : 0<b) (hi : b≤30071232849) (sq : Squarefree b)
    (size : b.primeFactors.card=4) (allowed : ∀ p∈b.primeFactors,p%8=1)
    (xp : 0<x) (xy : x<y) (yp : y≤1325648472) (cop : x.Coprime y)
    (eq : x^4+y^4=b^3*k^2) (limit : x^4+y^4<3088257489493360278725196965477359217) : False := by
  obtain ⟨a,c,d,e,ha,hc,hd,ac,cd,de,div⟩:=Four.pick (b:=b) (by omega) allowed
  obtain ⟨dl,fit⟩:=Four.bounds pos hi ha hc ac cd de div
  have part : a*c*d∣b := (dvd_mul_right _ _).trans div
  by_cases small : (a*c*d)^3≤2*1325648472^2
  · obtain ⟨q,mem,factor⟩:=Cube.fourth sq size pos ha.1 hc.1 hd.1 ac cd part
    have clear:=Cube.covered ha hc hd ac cd dl fit small
    exact clear q k x y (Nat.prime_of_mem_primeFactors mem) (allowed q mem) (factor ▸ hi)
      xp xy yp cop (factor ▸ eq) limit
  · exact Three.large_core ha hc hd ac cd dl fit (lt_of_not_ge small) b k x y part xp xy yp cop eq limit
end PowerfulEuclid

