import NoMiddleFrom250001
import CofactorBound15105
import PrimeCompRange250001to350001
import PrimeCompRange350001to500001
import PrimeCompRange500001to700001
import PrimeCompRange700001to1000001
import PrimeCompRange1000001to1520417
import PairUse
namespace PowerfulEuclid
open PrimeFactorBound

private theorem semi_large {a d k x y : ℕ} (ap : Five.Good a) (dp : Five.Good d)
    (lo : 250001≤d) (hi : d<1520417) (cap : a*d≤2383182757)
    (odd : k^2%8=1) (xp : 0<x) (xy : x<y) (yp : y≤1325648472) (cop : x.Coprime y)
    (eq : x^4+y^4=(a*d)^3*k^2) (under : x^4+y^4<3088257489493360278725196965477359217) : False := by
  rw [Nat.mul_comm a d] at eq
  by_cases tiny : d<350001
  · have bound : a≤16384:=by
      by_contra! bad
      have big:=Nat.mul_le_mul (show 16385≤a by omega) lo
      omega
    exact ComplementSquare.factors250001to350001 dp.1 dp.2 lo tiny a k x y ap.1 ap.2 bound odd xp xy yp cop eq under
  by_cases first : d<500001
  · have bound : a≤8192:=by
      by_contra! bad
      have big:=Nat.mul_le_mul (show 8193≤a by omega) (show 350001≤d by omega)
      omega
    exact ComplementSquare.factors350001to500001 dp.1 dp.2 (by omega) first a k x y ap.1 ap.2 bound odd xp xy yp cop eq under
  by_cases low : d<700001
  · have bound : a≤8192:=by
      by_contra! bad
      have big:=Nat.mul_le_mul (show 8193≤a by omega) (show 350001≤d by omega)
      omega
    exact ComplementSquare.factors500001to700001 dp.1 dp.2 (by omega) low a k x y ap.1 ap.2 bound odd xp xy yp cop eq under
  have bound : a≤4096:=by
    by_contra! bad
    have big:=Nat.mul_le_mul (show 4097≤a by omega) (show 700001≤d by omega)
    omega
  by_cases mid : d<1000001
  · exact ComplementSquare.factors700001to1000001 dp.1 dp.2 (by omega) mid a k x y ap.1 ap.2 bound odd xp xy yp cop eq under
  exact ComplementSquare.factors1000001to1520417 dp.1 dp.2 (by omega) hi a k x y ap.1 ap.2 bound odd xp xy yp cop eq under

theorem divisor_quarter_million
    (q17 : ∀ {d : ℕ},SmallComplement.Possible 17 d → d.Prime → d%8=1 → SmallComplement.ExcludesPrime (17*d))
    (q41 : ∀ {d : ℕ},SmallComplement.Possible 41 d → d.Prime → d%8=1 → SmallComplement.ExcludesPrime (41*d))
    (q73 : ∀ {d : ℕ},SmallComplement.Possible 73 d → d.Prime → d%8=1 → SmallComplement.ExcludesPrime (73*d))
    (q89 : ∀ {d : ℕ},SmallComplement.Possible 89 d → d.Prime → d%8=1 → SmallComplement.ExcludesPrime (89*d))
    {b k x y p : ℕ} (mem : p∈b.primeFactors) (lo : 250001≤p) (hi : p<1520417)
    (lower : 10000<b) (upper : b≤30071232849)
    (sq : Squarefree b) (allowed : ∀ q∈b.primeFactors,q%8=1) (mod : b%16=1)
    (start : 337≤k) (allowedK : ∀ q∈k.primeFactors,q%8=1)
    (xp : 0<x) (xy : x<y) (yp : y≤1325648472) (cop : x.Coprime y)
    (eq : x^4+y^4=b^3*k^2) (limit : b^3*k^2<3088257489493360278725196965477359217) : False := by
  have pr:=Nat.prime_of_mem_primeFactors mem
  have dv:=Nat.dvd_of_mem_primeFactors mem
  have under : x^4+y^4<3088257489493360278725196965477359217:=eq ▸ limit
  obtain ⟨_,cap⟩:=PowerfulCofactorCharts.lower15105 start allowedK cop eq limit
  have three:=at_most_three (by omega) upper sq allowed xp xy yp cop eq under
  by_cases low : b.primeFactors.card≤2
  · rcases one_or_two (by omega) sq low allowed with prime|⟨a,d,ap,dp,lt,prod⟩
    · rcases (Nat.dvd_prime prime).mp dv with one|same
      · exact pr.ne_one one
      · rw [←same] at eq limit sq allowed mod
        exact noMiddleFrom250001 (by omega) hi sq allowed mod start allowedK xp xy yp cop eq limit
    · rw [prod] at dv cap eq
      rcases pr.dvd_mul.mp dv with first|last
      · have big:=Nat.le_of_dvd ap.1.pos first
        have bound:=Nat.mul_le_mul (lo.trans big) (lo.trans (big.trans lt.le))
        omega
      · rcases (Nat.dvd_prime dp.1).mp last with one|same
        · exact pr.ne_one one
        · subst p
          exact semi_large ap dp lo hi cap (by have h:=Three.cofactor_square (by omega : k≠0) allowedK;omega) xp xy yp cop eq under
  obtain ⟨_,_,_,a,c,d,ap,cp,dp,ac,cd,prod,small,_⟩:=Three.remaining_three_small_divisors sq (by omega) allowed mod start allowedK xp xy yp cop eq limit
  rw [prod] at dv cap
  have dl : 250001≤d:=by
    rcases pr.dvd_mul.mp dv with first|last
    · rcases pr.dvd_mul.mp first with aa|cc
      · exact lo.trans ((Nat.le_of_dvd ap.1.pos aa).trans (ac.trans cd).le)
      · exact lo.trans ((Nat.le_of_dvd cp.1.pos cc).trans cd.le)
    · exact lo.trans (Nat.le_of_dvd dp.1.pos last)
  have tiny : a<101:=by
    by_contra! fail
    have bound:=Nat.mul_le_mul (Nat.mul_le_mul fail (fail.trans ac.le)) dl
    omega
  have choices : a=17 ∨ a=41 ∨ a=73 ∨ a=89 ∨ a=97:=(by decide +kernel : ∀ i : Fin 101,i.val.Prime → i.val%8=1 → i.val=17 ∨ i.val=41 ∨ i.val=73 ∨ i.val=89 ∨ i.val=97) ⟨a,tiny⟩ ap.1 ap.2
  have pair : 1520417≤a*d:=by
    have bound:=Nat.mul_le_mul (show 17≤a by rcases choices with h|h|h|h|h <;> omega) dl
    omega
  have clear_ : SmallComplement.ExcludesPrime (a*d):=by
    rcases choices with rfl|rfl|rfl|rfl|rfl
    · exact q17 ⟨ac.trans cd,pair,small,Or.inl (by omega)⟩ dp.1 dp.2
    · have cmin : 73≤c:=by
        by_contra! bad
        have h:=(by decide +kernel : ∀ i : Fin 73,i.val.Prime → i.val%8=1 → i.val=17 ∨ i.val=41) ⟨c,bad⟩ cp.1 cp.2
        change c=17 ∨ c=41 at h
        rcases h with h|h <;> omega
      have cb:=Nat.mul_le_mul_right d (Nat.mul_le_mul_left 41 cmin)
      exact q41 ⟨ac.trans cd,pair,small,Or.inl (by omega)⟩ dp.1 dp.2
    · have cmin : 89≤c:=by
        by_contra! bad
        have h:=(by decide +kernel : ∀ i : Fin 89,i.val.Prime → i.val%8=1 → i.val=17 ∨ i.val=41 ∨ i.val=73) ⟨c,bad⟩ cp.1 cp.2
        change c=17 ∨ c=41 ∨ c=73 at h
        rcases h with h|h|h <;> omega
      have cb:=Nat.mul_le_mul_right d (Nat.mul_le_mul_left 73 cmin)
      exact q73 ⟨ac.trans cd,pair,small,Or.inl (by omega)⟩ dp.1 dp.2
    · have cmin : 97≤c:=by
        by_contra! bad
        have h:=(by decide +kernel : ∀ i : Fin 97,i.val.Prime → i.val%8=1 → i.val≤89) ⟨c,bad⟩ cp.1 cp.2
        change c≤89 at h
        omega
      have cb:=Nat.mul_le_mul_right d (Nat.mul_le_mul_left 89 cmin)
      exact q89 ⟨ac.trans cd,pair,small,Or.inl (by omega)⟩ dp.1 dp.2
    · have cmin : 113≤c:=by
        by_contra! bad
        have h:=(by decide +kernel : ∀ i : Fin 113,i.val.Prime → i.val%8=1 → i.val≤97) ⟨c,bad⟩ cp.1 cp.2
        change c≤97 at h
        omega
      have cb:=Nat.mul_le_mul_right d (Nat.mul_le_mul_left 97 cmin)
      omega
  apply SmallComplement.eliminate_pair clear_ cp.1 cp.2 pair _ (by omega) xp xy yp cop eq under
  rw [prod];ring
#print axioms divisor_quarter_million
end PowerfulEuclid

