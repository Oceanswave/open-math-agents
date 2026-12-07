import ThreeRemaining
import PrimeBand194180to259716
import PrimeBand259716to325252
import PrimeBand325252to390788
import PairInterval17to100000
import PairInterval41to60000
import CofactorBound8193
open private PowerfulEuclid.Three.lower_primes from ThreeRemaining
namespace PowerfulEuclid.Three
theorem three_after3126305 {b k x y : ℕ} (sq : Squarefree b) (size : b.primeFactors.card=3)
    (allowed : ∀ p∈b.primeFactors,p%8=1) (mod : b%16=1) (start : 337≤k)
    (allowedK : ∀ p∈k.primeFactors,p%8=1) (xp : 0<x) (xy : x<y) (yp : y≤1325648472)
    (cop : x.Coprime y) (eq : x^4+y^4=b^3*k^2) (limit : b^3*k^2<3088257489493360278725196965477359217) :
    4578170<b ∧ b≤3583239727 ∧ 8193≤k ∧ ∃ a c d : ℕ,
      Five.Good a ∧ Five.Good c ∧ Five.Good d ∧ a<c ∧ c<d ∧ b=a*c*d ∧ d≤5140946 ∧
      (d<1520417 ∨ (3126305≤d ∧ a=17 ∧ c=41)) ∧ (a=17 → d<89441 ∨ 100001≤d) ∧ (a=41 → d<37089 ∨ 60001≤d) := by
  obtain ⟨kl,bcap⟩:=PowerfulCofactorCharts.lower8193 start allowedK cop eq limit
  obtain ⟨big,old,_,a,c,d,ha,hc,hd,ac,cd,bd,_,alt⟩:=remaining_three sq size allowed mod start allowedK xp xy yp cop eq limit
  obtain ⟨amin,cmin⟩:=PowerfulEuclid.Three.lower_primes ha hc ac
  have cap : a*c*d≤3583239727 := bd ▸ bcap
  have dl:=Nat.mul_le_mul_right d (Nat.mul_le_mul amin cmin)
  have size' : x^4+y^4<3088257489493360278725196965477359217 := eq ▸ limit
  have divd : d∣b := bd ▸ dvd_mul_left _ _
  have divad : a*d∣b := by rw [bd,show a*c*d=a*d*c by ring];exact dvd_mul_right _ _
  refine ⟨big,bcap,kl,a,c,d,ha,hc,hd,ac,cd,bd,by omega,?_,?_,?_⟩
  · rcases alt with low|⟨high,choices⟩
    · exact Or.inl low
    · have lower : 2077729≤d := by
        by_contra! no
        exact PrimeFactorBound.range1553441to2077729 hd.1 hd.2 high no b k x y old divd xp xy yp cop eq size'
      have higher : 2602017≤d := by
        by_contra! no
        exact PrimeFactorBound.range2077729to2602017 hd.1 hd.2 lower no b k x y old divd xp xy yp cop eq size'
      have latest : 3126305≤d := by
        by_contra! no
        exact PrimeFactorBound.range2602017to3126305 hd.1 hd.2 higher no b k x y old divd xp xy yp cop eq size'
      refine Or.inr ⟨latest,?_⟩
      have cprod:=Nat.mul_le_mul_left (a*c) latest
      have small : a*c≤1146 := by omega
      simp only [pairOptions,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at choices
      rcases choices with h|h|h|h|h|h|h|h|h <;> obtain ⟨rfl,rfl⟩:=h <;> first | decide | omega
  · rintro rfl
    by_contra! bad
    exact PrimeFactorBound.through17to100000 hd.1 hd.2 (by omega) (by omega) b k x y old divad xp xy yp cop eq size'
  · rintro rfl
    by_contra! bad
    exact PrimeFactorBound.through41to60000 hd.1 hd.2 (by omega) (by omega) b k x y old divad xp xy yp cop eq size'
end PowerfulEuclid.Three
