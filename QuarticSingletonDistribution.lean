import QuarticPrimePatterns
namespace PowerfulEuclid.EqualityCase
open Finset
noncomputable section

def singleBit (p x y:ℕ):ℕ:=by classical exact if depthIs p 1 x y then 1 else 0
def hitSum : List ℕ→ℕ→ℕ→ℕ
  | [],_,_=>0
  | p::ps,x,y=>singleBit p x y+hitSum ps x y

theorem bit_mod (p:ℕ) {x y a b:ℕ} (hx:x≡a [MOD p^2]) (hy:y≡b [MOD p^2]):
    singleBit p x y=singleBit p a b:=by
  unfold singleBit;rw [propext (depth_stable p 1 hx hy)]

theorem hits_mod (s:List ℕ) {x y a b:ℕ} (hx:x≡a [MOD sieveMod s]) (hy:y≡b [MOD sieveMod s]):
    hitSum s x y=hitSum s a b:=by
  induction s with
  | nil=>rfl
  | cons p ps ih=>
    change Nat.ModEq (p^2*sieveMod ps) x a at hx
    change Nat.ModEq (p^2*sieveMod ps) y b at hy
    exact congrArg₂ (·+·) (bit_mod p (hx.of_mul_right _) (hy.of_mul_right _)) (ih (hx.of_mul_left _) (hy.of_mul_left _))

theorem local_generating {R:Type*} [CommSemiring R] {p:ℕ} (hp:splitPrime p) (t:R):
    (∑z:Fin (p^2) × Fin (p^2),t^(singleBit p z.1.val z.2.val))=
       (localGood p:R)+(4*p*(p-1)^2:ℕ)*t:=by
  classical
  let P:=fun z:Fin (p^2) × Fin (p^2)=>depthIs p 1 z.1.val z.2.val
  let F:=fun z:Fin (p^2) × Fin (p^2)=>t^(singleBit p z.1.val z.2.val)
  change (∑z,F z)=_
  rw [←Fintype.sum_subtype_add_sum_subtype P F]
  have good:∀z:Subtype P,F z.val=t:=by intro z;simp [F,singleBit,show depthIs p 1 _ _ from z.property]
  have bad:∀z:{a // ¬P a},F z.val=1:=by intro z;simp [F,singleBit,show ¬depthIs p 1 _ _ from z.property]
  simp only [good,bad,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one]
  have A:Fintype.card (Subtype P)=4*p*(p-1)^2:=(Nat.card_eq_fintype_card.symm).trans (single_count hp)
  have B:Fintype.card {a // ¬P a}=localGood p:=(Nat.card_eq_fintype_card.symm).trans (local_good_count hp)
  rw [A,B,add_comm]

theorem generating_product {R:Type*} [CommSemiring R] (s:List ℕ) (nd:s.Nodup) (all_:∀p∈s,splitPrime p) (t:R):
    (∑z:Fin (sieveMod s) × Fin (sieveMod s),t^(hitSum s z.1.val z.2.val))=
      (s.map (fun p=> (localGood p:R)+(4*p*(p-1)^2:ℕ)*t)).prod:=by
  classical
  induction s with
  | nil=>
    change (∑z:Fin 1 × Fin 1,t^0)=1
    simp only [pow_zero,Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,one_mul,one_nsmul]
  | cons p ps ih=>
    obtain ⟨abs,tail⟩:=List.nodup_cons.mp nd
    have hp:=all_ _ List.mem_cons_self
    have hs:∀q∈ps,splitPrime q:=fun q h=>all_ q (List.mem_cons_of_mem _ h)
    let E:=naturalCRT (pow_pos hp.1.pos 2) (sieveMod_pos hs) (coprime_sieve hp.1 abs hs)
    let G:Fin (p^2*sieveMod ps) × Fin (p^2*sieveMod ps) ≃ (Fin (p^2) × Fin (p^2)) × (Fin (sieveMod ps) × Fin (sieveMod ps)):=
      (E.prodCongr E).trans (Equiv.prodProdProdComm ..)
    let a:=fun z:Fin (p^2) × Fin (p^2)=>t^singleBit p z.1.val z.2.val
    let b:=fun z:Fin (sieveMod ps) × Fin (sieveMod ps)=>t^hitSum ps z.1.val z.2.val
    have val (z:Fin (p^2*sieveMod ps) × Fin (p^2*sieveMod ps)):
        t^hitSum (p::ps) z.1.val z.2.val=a (G z).1*b (G z).2:=by
      unfold hitSum
      rw [pow_add]
      exact congrArg₂ (·*·) (congrArg (t^·) (bit_mod p (Nat.mod_modEq _ _).symm (Nat.mod_modEq _ _).symm))
        (congrArg (t^·) (hits_mod ps (Nat.mod_modEq _ _).symm (Nat.mod_modEq _ _).symm))
    change (∑z:Fin (p^2*sieveMod ps) × Fin (p^2*sieveMod ps),_)=_
    simp_rw [val]
    rw [G.sum_comp (fun z=>a z.1*b z.2),Fintype.sum_prod_type]
    simp_rw [←Finset.mul_sum]
    rw [←Finset.sum_mul]
    exact congrArg₂ (·*·) (local_generating hp t) (ih tail hs)

#print axioms local_generating
#print axioms generating_product
end
end PowerfulEuclid.EqualityCase

