import CanonicalTwistWalk
namespace PowerfulEuclid.TwistSymbols

private theorem signs_certificate:(List.range 64).all (fun m=>(List.range 64).all fun t=>
    decide (fastEdge (64-m) t=fastEdge m t))=true:=by decide +kernel

private theorem even_edge {m t:ℕ} (hm:m<64) (ht:t<64):packedEdge (64-m) t=packedEdge m t:=by
  simp only [←packed_edge,←fastEdge_eq]
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp signs_certificate m (List.mem_range.mpr hm)) t (List.mem_range.mpr ht))

def unsigned (b a l m:ℕ):ℤ:=
  if a=0 then 0 else let t:=(b/a*m+l)%64;packedEdge m t+unsigned a (b%a) m t
termination_by a
decreasing_by exact Nat.mod_lt _ (by omega)

theorem unsigned_eq (b a l m:ℕ) (s:Bool) (hm:m<64):canonical b a l m s=unsigned b a l m:=by
  induction a using Nat.strong_induction_on generalizing b l m s with
  | h a ih=>
    rw [canonical_law,unsigned]
    by_cases z:a=0
    · simp only [z,if_true]
    · simp only [if_neg z]
      rw [ih (b%a) (Nat.mod_lt _ (by omega)) a m _ (!s) (Nat.mod_lt _ (by decide))]
      cases s <;> simp [even_edge hm (Nat.mod_lt _ (by decide : 0<64))]

theorem path_reflect_small {b a:ℕ} (ap:0<a) (lt:2*a<b):pathScore (b-a) b=pathScore a b:=by
  change 2+canonical b (b-a) 0 1 true=2+canonical b a 0 1 true
  rw [unsigned_eq _ _ _ _ _ (by decide),unsigned_eq _ _ _ _ _ (by decide)]
  have d: b/(b-a)=1:=by
    apply Nat.div_eq_of_lt_le (k:=1) <;> omega
  have r:b%(b-a)=a:=by rw [Nat.mod_eq_sub_mod (by omega)];simp [show b-(b-a)=a by omega,Nat.mod_eq_of_lt (by omega : a<b-a)]
  have q:(b-a)/a+1=b/a:=by
    conv_rhs => rw [show b=(b-a)+a by omega,Nat.add_div_right _ ap]
  have v:(b-a)%a=b%a:=by
    conv_rhs => rw [show b=(b-a)+a by omega,Nat.add_mod_right]
  have zero:packedEdge 1 1=0:=by decide +kernel
  conv_lhs=>rw [unsigned]
  simp only [if_neg (by omega : b-a≠0),d,r,one_mul,add_zero,Nat.reduceMod,zero,zero_add]
  conv_lhs=>rw [unsigned]
  conv_rhs=>rw [unsigned]
  simp only [if_neg ap.ne',mul_one,add_zero,q,v]

theorem summand_reflect_small {b a:ℕ} (one:b%4=1) (ap:0<a) (lt:2*a<b):summand b (b-a)=summand b a:=by
  have odd:b%2=1:=by omega
  have sym:jacobiSym ((b-a:ℕ):ℤ) b=jacobiSym (a:ℤ) b:=by
    rw [Nat.cast_sub (by omega)]
    calc
      jacobiSym ((b:ℤ)-a) b=jacobiSym (-(a:ℤ)) b:=by
        apply jacobiSym.mod_left'
        rw [sub_eq_add_neg,Int.add_emod,Int.emod_self,zero_add,Int.emod_emod]
      _=jacobiSym (a:ℤ) b:=by rw [jacobiSym.neg _ (Nat.odd_iff.mpr odd),ZMod.χ₄_nat_one_mod_four one,one_mul]
  simp only [summand,fastWalk_eq]
  change jac (b-a+1) (b-a) b*pathScore (b-a) b=jac (a+1) a b*pathScore a b
  rw [jac_correct (b-a+1) (b-a) b (by omega) odd,jac_correct (a+1) a b (by omega) odd,sym,path_reflect_small ap lt]
#print axioms unsigned_eq
#print axioms path_reflect_small
#print axioms summand_reflect_small
end PowerfulEuclid.TwistSymbols
