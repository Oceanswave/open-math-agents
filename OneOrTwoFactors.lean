import FactorCountFrontier
import PrimeSquareBands
import ThreePrefixBounds
namespace PowerfulEuclid
open Finset

theorem one_or_two {b : ℕ} (lower : 2≤b) (sq : Squarefree b) (size : b.primeFactors.card≤2)
    (allowed : ∀ p∈b.primeFactors,p%8=1) : b.Prime ∨ ∃ p q : ℕ,Five.Good p ∧ Five.Good q ∧ p<q ∧ b=p*q := by
  let l:=b.primeFactors.sort (·≤·)
  have len : l.length≤2 := by simpa [l] using size
  have nd : l.Nodup:=b.primeFactors.sort_nodup _
  have ord : l.Pairwise (·≤·):=b.primeFactors.pairwise_sort _
  have lt : l.Pairwise (·<·):=(ord.and nd).imp (fun h=>lt_of_le_of_ne h.1 h.2)
  have good (v : ℕ) (mem : v∈l) : Five.Good v := by
    have h : v∈b.primeFactors:=by simpa [l] using mem
    exact ⟨Nat.prime_of_mem_primeFactors h,allowed v h⟩
  have value : b=l.prod := by
    rw [←Nat.prod_primeFactors_of_squarefree sq]
    simpa [l] using List.prod_toFinset id nd
  match hl : l with
  | []=>simp [hl] at value;omega
  | [p]=>
    have gp:=good p (by simp [hl])
    left
    have vb : b=p:=by simpa using value
    rw [vb]
    exact gp.1
  | [p,q]=>
    right
    have gp:=good p (by simp [hl])
    have gq:=good q (by simp [hl])
    refine ⟨p,q,gp,gq,by simpa [hl] using lt,by simpa [hl] using value⟩
  | _::_::_::_=>simp [hl] at len

theorem no_interval {L U b k x y : ℕ} (lo : L≤b) (hi : b<U) (bottom : 2≤L) (upper : U≤4578171)
    (prime : ∀ p : ℕ,p.Prime → p%16=1 → L≤p → p<U → Cube.Primitive.SquareGoal p)
    (two : ∀ p q : ℕ, p.Prime → p%8=1 → q.Prime → q%8=1 → p<q → (p*q)%16=1 → L≤p*q → p*q<U → Cube.Primitive.SquareGoal (p*q))
    (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (mod : b%16=1)
    (start : 337≤k) (allowedK : ∀ p∈k.primeFactors,p%8=1)
    (xp : 0<x) (xy : x<y) (yp : y≤1325648472) (cop : x.Coprime y)
    (eq : x^4+y^4=b^3*k^2) (limit : b^3*k^2<3088257489493360278725196965477359217) : False := by
  obtain ⟨_,_,bound,three⟩:=factor_count_frontier (by omega) (by omega) sq allowed mod start allowedK xp xy yp cop eq limit
  have twoMax : b.primeFactors.card≤2 := by
    by_contra! bad
    have large:=(three (by omega)).1
    omega
  have odd:=Three.cofactor_square (by omega : k≠0) allowedK
  have under : x^4+y^4<3088257489493360278725196965477359217:=eq ▸ limit
  rcases one_or_two (by omega) sq twoMax allowed with pr|⟨p,q,hp,hq,pq,rfl⟩
  · exact prime b pr mod lo hi k x y odd xp xy yp cop eq under
  · exact two p q hp.1 hp.2 hq.1 hq.2 pq mod lo hi k x y odd xp xy yp cop eq under
end PowerfulEuclid

