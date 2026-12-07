import NoMiddleSquarefree
import CofactorBound12801
import AllDirections20000000
import PrimeCompRange1000001to1520417
namespace PowerfulEuclid

theorem squarefree_gap {b k x y : ℕ} (lower : 10000<b) (upper : b≤30071232849)
    (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (mod : b%16=1)
    (start : 337≤k) (allowedK : ∀ p∈k.primeFactors,p%8=1)
    (xp : 0<x) (xy : x<y) (yp : y≤1325648472) (cop : x.Coprime y)
    (eq : x^4+y^4=b^3*k^2) (limit : b^3*k^2<3088257489493360278725196965477359217) :
    12801≤k ∧ b≤2661186036 ∧ (b≤500000 ∨ 1520417≤b) ∧ b.primeFactors.card≤3 ∧
    (∀ p∈b.primeFactors,p<1520417 ∨ 20509145≤p) ∧
    (∀ a d : ℕ,a.Prime → d.Prime → a<d → b=a*d → d<1000001 ∨ 20509145≤d) := by
  obtain ⟨km,bm⟩:=PowerfulCofactorCharts.lower12801 start allowedK cop eq limit
  have under : x^4+y^4<3088257489493360278725196965477359217:=eq ▸ limit
  have size:=at_most_three (by omega) upper sq allowed xp xy yp cop eq under
  have gap : b≤500000 ∨ 1520417≤b := by
    by_contra! mid
    exact no_middle_squarefree (by omega) (by omega) sq allowed mod start allowedK xp xy yp cop eq limit
  have primeGap (p : ℕ) (mem : p∈b.primeFactors) : p<1520417 ∨ 20509145≤p := by
    by_contra! mid
    exact PrimeFactorBound.largeThrough20000000 (Nat.prime_of_mem_primeFactors mem) (allowed p mem)
      mid.1 mid.2 b k x y (by omega) (Nat.dvd_of_mem_primeFactors mem) xp xy yp cop eq under
  refine ⟨km,bm,gap,size,primeGap,?_⟩
  intro a d ap dp ad prod
  have pa : a∈b.primeFactors:=Nat.mem_primeFactors.mpr ⟨ap,prod ▸ dvd_mul_right a d,by omega⟩
  have pd : d∈b.primeFactors:=Nat.mem_primeFactors.mpr ⟨dp,prod ▸ dvd_mul_left d a,by omega⟩
  by_contra! mid
  have dsmall : d<1520417:=(primeGap d pd).resolve_right (by omega)
  have acap : a≤4096:=by
    by_contra! bad
    have bign:=Nat.mul_le_mul (show 4097≤a by omega) mid.1
    omega
  have odd:=Three.cofactor_square (by omega : k≠0) allowedK
  have eq' : x^4+y^4=(d*a)^3*k^2:=by simpa only [←Nat.mul_comm a d,←prod] using eq
  exact PrimeFactorBound.ComplementSquare.factors1000001to1520417 dp (allowed d pd) mid.1 dsmall
    a k x y ap (allowed a pa) acap (by omega) xp xy yp cop eq' under
#print axioms squarefree_gap
end PowerfulEuclid
