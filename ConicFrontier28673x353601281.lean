import ClassifiedFrontier28673x353601281
import BelowCensus150001
import SmallSemiThrough20480
namespace PowerfulEuclid
theorem conic_frontier {b k x y : ℕ} (lower : 10000<b) (upper : b≤30071232849)
    (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (mod : b%16=1)
    (start : 337≤k) (allowedK : ∀ p∈k.primeFactors,p%8=1)
    (xp : 0<x) (xy : x<y) (yp : y≤1325648472) (cop : x.Coprime y)
    (eq : x^4+y^4=b^3*k^2) (limit : b^3*k^2<3088257489493360278725196965477359217) :
    1520417≤b ∧ 28673≤k ∧ b≤1554494099 ∧
    ((b.Prime ∧ 353601281≤b ∧ k≤264293) ∨
     (∃ a d:ℕ,Five.Good a ∧ Five.Good d ∧ a<d ∧ b=a*d ∧ a≤39427 ∧ 20480≤d ∧ d≤175000) ∨
     (62701440≤b ∧ k≤3539488 ∧ ∃ a c d:ℕ,Five.Good a ∧ Five.Good c ∧ Five.Good d ∧ a<c ∧ c<d ∧ b=a*c*d ∧
       a*d<1520417 ∧ 1520417≤c*d ∧ a≤421 ∧ 1920≤c ∧ c<4352 ∧ d≤47625)) := by
  have eliminated:=excludeBelow150001 lower upper sq allowed mod start allowedK xp xy yp cop eq limit
  obtain ⟨sp,_,_⟩:=composite_shapes lower upper sq allowed mod start allowedK xp xy yp cop eq limit
  have lb:1520417≤b:=by omega
  obtain ⟨km,bm,test⟩:=classified_frontier lower upper sq allowed mod start allowedK xp xy yp cop eq limit
  refine ⟨lb,km,bm,?_⟩
  rcases test with ⟨pr,sm|large⟩|⟨a,d,ap,dp,lt,prod,aa,poss⟩|triple
  · omega
  · exact Or.inl ⟨pr,large⟩
  · right;left
    rcases poss with small|big
    · omega
    · refine ⟨a,d,ap,dp,lt,prod,aa,?_,big.2.2⟩
      by_contra! small
      have test:=PrimeFactorBound.SmallSemiprime.through20480 ap.1 ap.2 dp.1 dp.2 lt (prod ▸ lb) (prod ▸ mod) small
      exact test b k x y prod.le (prod ▸ dvd_refl _) xp xy yp cop eq (eq ▸ limit)
  · exact Or.inr (Or.inr triple)
#print axioms conic_frontier
end PowerfulEuclid
