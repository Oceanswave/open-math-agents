import TriplePairFloor
import PrimeCompRange175001to250001
import WeightedPrimeGap143886081
import CofactorBound24577
namespace PowerfulEuclid

private theorem first_prime {a:ℕ} (ha:Five.Good a) : 17≤a := by
  by_contra! small
  exact (by decide +kernel : ∀ n:Fin 17,n.val.Prime → n.val%8≠1) ⟨a,small⟩ ha.1 ha.2

private theorem cofactor_cap {b k B K:ℕ} (lo:B≤b)
    (cut:3088257489493360278725196965477359217≤B^3*(K+1)^2)
    (limit:b^3*k^2<3088257489493360278725196965477359217) : k≤K := by
  by_contra! high
  have bound:=Nat.mul_le_mul (Nat.pow_le_pow_left lo 3) (Nat.pow_le_pow_left high 2)
  exact (not_lt_of_ge (cut.trans bound)) limit

theorem narrow_shapes {b k x y : ℕ} (lower : 10000<b) (upper : b≤30071232849)
    (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (mod : b%16=1)
    (start : 337≤k) (allowedK : ∀ p∈k.primeFactors,p%8=1)
    (xp : 0<x) (xy : x<y) (yp : y≤1325648472) (cop : x.Coprime y)
    (eq : x^4+y^4=b^3*k^2) (limit : b^3*k^2<3088257489493360278725196965477359217) :
    24577≤k ∧ b≤1722735440 ∧
    ((b.Prime ∧ (b≤150000 ∨ (143886081≤b ∧ k≤1018189))) ∨
     (∃ a d:ℕ,Five.Good a ∧ Five.Good d ∧ a<d ∧ b=a*d ∧ a≤41505 ∧
        ((b≤150000 ∧ d≤8823) ∨ (1520417≤b ∧ 16384≤d ∧ d≤175000))) ∨
     (25847089≤b ∧ k≤13373321 ∧ ∃ a c d:ℕ,Five.Good a ∧ Five.Good c ∧ Five.Good d ∧
       a<c ∧ c<d ∧ b=a*c*d ∧ 1520417≤c*d ∧ a≤1133 ∧ 1033≤c ∧ c≤10066 ∧ 1234≤d ∧ d≤89436)) := by
  obtain ⟨kn,cap⟩:=PowerfulCofactorCharts.lower24577 start allowedK cop eq limit
  obtain ⟨_,_,_,ct,gap,_⟩:=gap_to_143886081 lower upper sq allowed mod start allowedK xp xy yp cop eq limit
  obtain ⟨span,sem,triple⟩:=composite_shapes lower upper sq allowed mod start allowedK xp xy yp cop eq limit
  have under : x^4+y^4<3088257489493360278725196965477359217:=eq ▸ limit
  refine ⟨kn,cap,?_⟩
  by_cases two : b.primeFactors.card≤2
  · rcases one_or_two (by omega) sq two allowed with prime|⟨a,d,ap,dp,ad,prod⟩
    · left
      refine ⟨prime,?_⟩
      rcases span with low|high
      · exact Or.inl low
      · have mem:=Nat.mem_primeFactors.mpr ⟨prime,dvd_refl b,(by omega : b≠0)⟩
        rcases gap b mem with small|large
        · omega
        · exact Or.inr ⟨large,cofactor_cap large (by decide +kernel) limit⟩
    · right;left
      have amin:=first_prime ap
      have amax : a≤41505:=by
        by_contra! high
        have bound:=Nat.mul_le_mul high (show 41506≤d by omega)
        omega
      refine ⟨a,d,ap,dp,ad,prod,amax,?_⟩
      rcases span with low|high
      · left
        have bound:=Nat.mul_le_mul_right d amin
        exact ⟨low,by omega⟩
      · right
        obtain ⟨dmin,dmax⟩:=sem a d ap.1 dp.1 ad prod high
        refine ⟨high,dmin,?_⟩
        by_contra! large
        have amax' : a≤16384:=by
          by_contra! hi
          have bound:=Nat.mul_le_mul hi (show 175001≤d by omega)
          omega
        have even_ : k^2%8=1:=by have hv:=Three.cofactor_square (by omega : k≠0) allowedK;omega
        exact PrimeFactorBound.ComplementSquare.factors175001to250001 dp.1 dp.2 (by omega) (by omega)
          a k x y ap.1 ap.2 amax' even_ xp xy yp cop (by simpa only [←Nat.mul_comm a d,←prod] using eq) under
  · right;right
    obtain ⟨big,a,c,d,ap,cp,dp,ac,cd,prod,pair,_,cmin,_,dmin,dmax⟩:=triple (by omega)
    have amin:=first_prime ap
    have amax : a≤1133:=by
      by_contra! high
      have bound:=Nat.mul_le_mul high pair
      rw [←Nat.mul_assoc,←prod] at bound
      omega
    have cmax : c≤10066:=by
      by_contra! high
      have bound:=Nat.mul_le_mul (Nat.mul_le_mul amin high) (show 10067≤d by omega)
      omega
    exact ⟨big,cofactor_cap big (by decide +kernel) limit,a,c,d,ap,cp,dp,ac,cd,prod,pair,amax,cmin,cmax,dmin,dmax⟩
#print axioms narrow_shapes
end PowerfulEuclid

