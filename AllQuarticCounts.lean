import QuarticPairRecurrence
namespace PowerfulEuclid.EqualityCase

def rootNumber (p e:ℕ):ℕ:=if p=2 then (if e=1 then 1 else 0) else if p%8=1 then 4 else 0

theorem prime_power_root_number {p e:ℕ} (prime:p.Prime) (ep:0<e):
    Nat.card (Root (p^e))=rootNumber p e:=by
  by_cases two:p=2
  · subst p;by_cases one:e=1
    · subst e;simpa [rootNumber] using root_count_two
    · letI:=two_power_no_roots (show 2≤e by omega)
      simp [rootNumber,one,Nat.card_of_isEmpty]
  · by_cases split_:p%8=1
    · simpa [rootNumber,two,split_] using prime_power_four_roots prime split_ ep
    · letI:=prime_power_no_roots prime two split_ ep
      simp [rootNumber,two,split_,Nat.card_of_isEmpty]

def primitiveNumber (p e:ℕ):ℕ:=rootNumber p e*(p^(e-1)*(p-1))
def allNumber (p:ℕ):ℕ→ℕ
  | 0=>1
  | 1=>primitiveNumber p 1+1
  | 2=>primitiveNumber p 2+p^2
  | 3=>primitiveNumber p 3+(p^2)^2
  | e+4=>primitiveNumber p (e+4)+p^6*allNumber p e

theorem local_pair_number {p:ℕ} (prime:p.Prime) (e:ℕ):Nat.card (AllPair (p^e))=allNumber p e:=by
  have primitive (e:ℕ) (ep:0<e):Nat.card (Root (p^e))*(p^e).totient=primitiveNumber p e:=by
    rw [prime_power_root_number prime ep,Nat.totient_prime_pow prime ep];rfl
  induction e using Nat.strong_induction_on with
  | h e ih=>
    match e with
    | 0=>
      rw [pow_zero]
      letI:Unique (AllPair 1):={default:=⟨(0,0),by simp⟩,uniq:=fun _=>Subsingleton.elim ..}
      exact Nat.card_unique
    | 1=>rw [pair_count_small_power (e:=0) prime (by decide),primitive 1 (by decide)];simp [allNumber]
    | 2=>simpa only [primitive 2 (by decide),pow_one,allNumber] using pair_count_small_power (e:=1) prime (by decide)
    | 3=>simpa only [primitive 3 (by decide),allNumber] using pair_count_small_power (e:=2) prime (by decide)
    | e+4=>rw [pair_count_four_step prime e,primitive _ (by omega),ih e (by omega),allNumber]

theorem all_pair_number (m:ℕ) (mp:0 < m):
    Nat.card (AllPair m)=∏ p ∈ m.primeFactors,allNumber p (m.factorization p):=by
  induction m using Nat.recOnPosPrimePosCoprime with
  | zero=>omega
  | one=>simpa [allNumber] using local_pair_number (show Nat.Prime 2 by decide) 0
  | prime_pow p e prime ep=>
    rw [Nat.primeFactors_prime_pow ep.ne' prime,Finset.prod_singleton,Nat.factorization_pow_self prime,local_pair_number prime]
  | coprime a b ha hb co ia ib=>
    rw [all_pair_mul co,ia (by omega),ib (by omega),Nat.primeFactors_mul (by omega) (by omega),
      Finset.prod_union co.disjoint_primeFactors]
    congr 1
    · apply Finset.prod_congr rfl
      intro p mem
      have nb:¬p∣b:=by
        intro pb
        exact (Finset.disjoint_left.mp co.disjoint_primeFactors mem)
          (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors mem,pb,by omega⟩)
      rw [Nat.factorization_mul (by omega) (by omega),Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd nb,add_zero]
    · apply Finset.prod_congr rfl
      intro p mem
      have na:¬p∣a:=by
        intro pa
        exact (Finset.disjoint_right.mp co.disjoint_primeFactors mem)
          (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors mem,pa,by omega⟩)
      rw [Nat.factorization_mul (by omega) (by omega),Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd na,zero_add]

#print axioms prime_power_root_number
#print axioms local_pair_number
#print axioms all_pair_number
end PowerfulEuclid.EqualityCase

