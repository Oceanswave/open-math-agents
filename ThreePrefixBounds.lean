import FourExcluded
import FiveAll
open private PowerfulEuclid.Four.early from PickFour
namespace PowerfulEuclid

theorem at_most_three {b k x y : ℕ} (pos : 0<b) (hi : b≤30071232849) (sq : Squarefree b)
    (allowed : ∀ p∈b.primeFactors,p%8=1) (xp : 0<x) (xy : x<y) (yp : y≤1325648472)
    (cop : x.Coprime y) (eq : x^4+y^4=b^3*k^2)
    (limit : x^4+y^4<3088257489493360278725196965477359217) : b.primeFactors.card≤3 := by
  by_contra! many
  by_cases four : b.primeFactors.card=4
  · exact no_four pos hi sq four allowed xp xy yp cop eq limit
  · exact Five.excluded allowed (by omega) pos hi xp xy yp cop eq limit

namespace Three
open Finset
theorem pick_exact {b : ℕ} (sq : Squarefree b) (size : b.primeFactors.card=3)
    (modp : ∀ p∈b.primeFactors,p%8=1) :
    ∃ a c d,Five.Good a ∧ Five.Good c ∧ Five.Good d ∧ a<c ∧ c<d ∧ b=a*c*d := by
  let l:=b.primeFactors.sort (·≤·)
  have len : l.length=3 := by simpa [l] using size
  have parts : ∃ a c d,l=[a,c,d] := by
    match l,len with
    | [a,c,d],_ => exact ⟨a,c,d,rfl⟩
    | [],h | [_],h | [_,_],h | _::_::_::_::_,h => simp at h
  obtain ⟨a,c,d,split⟩:=parts
  have ord : l.Pairwise (·≤·) := b.primeFactors.pairwise_sort _
  have unique : l.Nodup := b.primeFactors.sort_nodup _
  have lt : l.Pairwise (·<·) := (ord.and unique).imp (fun h=>lt_of_le_of_ne h.1 h.2)
  have good (v : ℕ) (hv : v∈[a,c,d]) : Five.Good v := by
    have z : v∈b.primeFactors := by simpa [l] using (show v∈l from split ▸ hv)
    exact ⟨Nat.prime_of_mem_primeFactors z,modp v z⟩
  have eq : (∏ p∈b.primeFactors,p)=l.prod := by
    simpa [l] using List.prod_toFinset id unique
  rw [Nat.prod_primeFactors_of_squarefree sq,split] at eq
  rw [split] at lt
  simp only [List.pairwise_cons,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,
    forall_eq,and_true,List.Pairwise.nil] at lt
  exact ⟨a,c,d,good a (by simp),good c (by simp),good d (by simp),by tauto,by tauto,by simpa [Nat.mul_assoc] using eq⟩

theorem prefix_bounds {a c d : ℕ} (ha : Five.Good a) (hc : Five.Good c) (ac : a<c)
    (top : a*c*d≤4578170) : d≤6569 ∧ a*c*d*d≤30071232849 := by
  have ra : 17≤a := by
    by_contra! small
    have h:=PowerfulEuclid.Four.early ⟨a,by omega⟩ ha
    change a=17 at h;omega
  have rc : 41≤c := by
    by_contra! small
    have h:=PowerfulEuclid.Four.early ⟨c,by omega⟩ hc
    change c=17 at h;omega
  have product:=Nat.mul_le_mul_right d (Nat.mul_le_mul ra rc)
  have bound : d≤6568 := by omega
  exact ⟨by omega,(Nat.mul_le_mul top bound).trans (by decide)⟩

theorem cofactor_square {k : ℕ} (nz : k≠0) (allowed : ∀ p∈k.primeFactors,p%8=1) :
    k^2%16=1 := by
  have prod (xs : List ℕ) (allp : ∀ p∈xs,p%8=1) : xs.prod%8=1 := by
    induction xs with
    | nil => decide
    | cons p ps ih =>
      rw [List.prod_cons,Nat.mul_mod,allp p (by simp),ih (fun a h=>allp a (by simp [h]))]
  have md:=prod k.primeFactorsList (fun p h=>allowed p (List.mem_toFinset.mpr h))
  rw [Nat.prod_primeFactorsList nz] at md
  have choices : k%16=1 ∨ k%16=9 := by omega
  rw [Nat.pow_mod]
  rcases choices with h|h <;> rw [h] <;> decide

end Three
end PowerfulEuclid

