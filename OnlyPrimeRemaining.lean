import ClosedSemiprimes
import FinitePrimePairsReduction
import ThreeFactorProjectEvidence
import FinitePrimePairsEvidence
namespace PowerfulEuclid
theorem project_semiprime_closed : OMA.R_mo_191889_R1_H3_R1_H2_R2_H1_R1.H2 := by
  intro a d k x y ap am dp dm lt _ lo hi md big cap _ _ xp xy yp co eq limit
  exact semiClosed20480to175104 ap am dp dm lt big md cap lo (by omega) (a*d) k x y le_rfl (dvd_refl _) xp xy yp co eq limit

theorem all_remaining_prime {b k x y : ℕ} (lower : 10000<b) (upper : b≤30071232849)
    (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (mod : b%16=1)
    (start : 337≤k) (allowedK : ∀ p∈k.primeFactors,p%8=1)
    (xp : 0<x) (xy : x<y) (yp : y≤1325648472) (cop : x.Coprime y)
    (eq : x^4+y^4=b^3*k^2) (limit : b^3*k^2<3088257489493360278725196965477359217) : b.Prime := by
  have two:=at_most_two_factors lower upper sq allowed mod start allowedK xp xy yp cop eq limit
  obtain ⟨lb,ub,kb,prime|semi⟩:=native_two_factor_classification b k x y lower upper two sq allowed mod start allowedK xp xy yp cop eq limit
  · exact prime.1
  · obtain ⟨a,d,ap,am,dp,dm,lt,rfl,aa,dl,du⟩:=semi
    exact False.elim (project_semiprime_closed a d k x y ap am dp dm lt aa dl du mod lb ub kb allowedK xp xy yp cop eq (eq ▸ limit))
#print axioms project_semiprime_closed
#print axioms all_remaining_prime
end PowerfulEuclid
