import QuarticLocalCounts
open private OMA.R_mo_191889_R1.not_four from OMAReductions.R_mo_191889_R1
namespace PowerfulEuclid.EqualityCase

def rootsCRT {m n:ℕ} (co:m.Coprime n):Root (m*n) ≃ Root m × Root n:=by
  let E:=ZMod.chineseRemainder co
  have both (x:ZMod (m*n)):x^4= -1 ↔ (E x).1^4= -1 ∧ (E x).2^4= -1:=by
    rw [←E.injective.eq_iff,map_pow,map_neg,map_one,Prod.ext_iff]
    rfl
  exact {
    toFun := fun x=>(⟨(E x.val).1,((both _).mp x.2).1⟩,⟨(E x.val).2,((both _).mp x.2).2⟩)
    invFun := fun x=>⟨E.symm (x.1.val,x.2.val),(both _).mpr (by simpa using And.intro x.1.2 x.2.2)⟩
    left_inv := fun x=>Subtype.ext (by simp)
    right_inv := fun x=>Prod.ext (Subtype.ext (by simp)) (Subtype.ext (by simp)) }

theorem root_count_mul {m n:ℕ} (co:m.Coprime n):Nat.card (Root (m*n))=Nat.card (Root m)*Nat.card (Root n):=
  (Nat.card_congr (rootsCRT co)).trans (Nat.card_prod _ _)

theorem root_count_one:Nat.card (Root 1)=1:=by
  letI:Unique (Root 1):={default:=⟨0,Subsingleton.elim ..⟩,uniq:=fun _=>Subsingleton.elim ..}
  exact Nat.card_unique

theorem root_count_two:Nat.card (Root 2)=1:=by
  rw [Nat.card_eq_fintype_card]
  decide +kernel

theorem odd_root_count (m:ℕ) (odd:Odd m):Nat.card (Root m)=
    ∏ p∈m.primeFactors,(if p%8=1 then 4 else 0):=by
  induction m using Nat.recOnPosPrimePosCoprime with
  | zero=>simp at odd
  | one=>simpa using root_count_one
  | prime_pow p e prime ep=>
    have po:p≠2:=by rintro rfl;exact (Nat.not_even_iff_odd.mpr odd) ((even_two).pow_of_ne_zero ep.ne')
    rw [Nat.primeFactors_prime_pow ep.ne' prime,Finset.prod_singleton]
    split <;> rename_i mod_
    · exact prime_power_four_roots prime mod_ ep
    · letI:=prime_power_no_roots prime po mod_ ep
      exact Nat.card_of_isEmpty
  | coprime a b ha hb co ia ib=>
    obtain ⟨oa,ob⟩:=Nat.odd_mul.mp odd
    rw [root_count_mul co,ia oa,ib ob,Nat.primeFactors_mul (by omega) (by omega),Finset.prod_union co.disjoint_primeFactors]

theorem twice_odd_root_count {m:ℕ} (odd:Odd m):Nat.card (Root (2*m))=Nat.card (Root m):=by
  rw [root_count_mul (Nat.coprime_two_left.mpr odd),root_count_two,one_mul]

theorem four_dvd_no_roots {m:ℕ} [NeZero m] (four:4∣m):IsEmpty (Root m):=by
  refine ⟨fun r=>OMA.R_mo_191889_R1.not_four (Nat.coprime_one_right r.val.val) ?_⟩
  simpa using four.trans (val_norm_divides r)

#print axioms rootsCRT
#print axioms root_count_mul
#print axioms odd_root_count
#print axioms twice_odd_root_count
#print axioms four_dvd_no_roots
end PowerfulEuclid.EqualityCase

