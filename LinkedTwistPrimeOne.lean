import OMAReductions.R_mo_191889_R1_H1_R1_H1_R2_H2_R1_H2_R1
import Mathlib
/-! The normalized level-64 character sums on the listed parameters are nonzero. The Euclidean paths and the quadratic characters are evaluated in bounded blocks. Credit: @Oceanswave. -/
namespace PowerfulEuclid.LinkedTwistPrimeOne
def inv64:Array ℕ:=#[0,1,0,43,0,13,0,55,0,57,0,35,0,5,0,47,0,49,0,27,0,61,0,39,0,41,0,19,0,53,0,31,0,33,0,11,0,45,0,23,0,25,0,3,0,37,0,15,0,17,0,59,0,29,0,7,0,9,0,51,0,21,0,63]
def manin:Array ℤ:=#[2,0,4,4,2,0,0,0,1,0,0,4,2,0,0,0,0,0,0,0,-2,-4,0,0,-1,0,0,0,-2,-4,-4,0,-2,0,-4,-4,-2,0,0,0,-1,0,0,-4,-2,0,0,0,0,0,0,0,2,4,0,0,1,0,0,0,2,4,4,0,-2,-4,-2,0,-1,0,-2,0,0,0,2,0,1,0,2,4,2,4,2,0,1,0,2,0,0,0,-2,0,-1,0,-2,-4]

def edge (c d:ℕ):ℤ:=if d%2=1 then manin[(c*inv64[d%64]!)%64]!
    else manin[64+((d*inv64[c%64]!)%64)/2]!

def jac:ℕ→ℕ→ℕ→ℤ
  | 0,_,_=>0
  | fuel+1,a,b=>
    if a=0 then (if b=1 then 1 else 0)
    else if a%2=0 then
      let j:=jac fuel (a/2) b
      if b%8=3 ∨ b%8=5 then -j else j
    else
      let j:=jac fuel (b%a) a
      if a%4=3 ∧ b%4=3 then -j else j

theorem jac_correct (n a b:ℕ) (fit:a<n) (odd:b%2=1):jac n a b=jacobiSym a b:=by
  induction n generalizing a b with
  | zero=>omega
  | succ n ih=>
    rw [jac]
    by_cases az:a=0
    · subst a
      by_cases b1:b=1
      · subst b;simp
      · simp [b1,jacobiSym.zero_left (show 1<b by omega)]
    rw [if_neg az]
    by_cases ev:a%2=0
    · rw [if_pos ev]
      have lt:a/2<a:=Nat.div_lt_self (by omega) (by decide)
      rw [ih _ _ (by omega) odd]
      have z:=jacobiSym.even_odd (a:=(a:ℤ)) (by exact_mod_cast ev) odd
      simpa only [Int.natCast_ediv,Nat.cast_ofNat] using z
    · rw [if_neg ev,ih _ _ ((Nat.mod_lt _ (show 0<a by omega)).trans_le (by omega)) (by omega)]
      simp only [Int.natCast_mod,←jacobiSym.mod_left]
      exact jacobiSym.quadratic_reciprocity_if (by omega) odd

def walk:ℕ→ℕ→ℕ→ℕ→ℕ→Bool→ℤ
  | 0,_,_,_,_,_=>0
  | fuel+1,b,a,l,m,neg=>
    if a=0 then 0 else
      let nxt:=((b/a)*m+l)%64
      edge (if neg then 64-m else m) nxt + walk fuel a (b%a) m nxt (!neg)

def pathScore (a b:ℕ):ℤ:=2+walk (a+1) b a 0 1 true
def twist (b:ℕ):ℤ:=(List.range b).foldl (fun v a=>v+jac (a+1) a b*pathScore a b) 0

theorem twist_eq (b:ℕ) (odd:b%2=1):twist b=(List.range b).foldl (fun (v:ℤ) (a:ℕ)=>v+jacobiSym (a:ℤ) b*pathScore a b) 0:=by
  unfold twist
  congr 1
  funext v a
  rw [jac_correct _ _ _ (by omega) odd]

def fastInv (i:ℕ):ℕ:=(0xfc0540cc02401c0740ec04403c09400c06405c0b402c08407c0d404c0a409c0f406c0c40bc01408c0e40dc0340ac0040 >>> (6*(i%64)))%64
def fastWeight (i:ℕ):ℤ:=(((0x24342444645468686454644424342024886444544864444444204434442004240024443440244444446844544468846 >>> (4*i))%16:ℕ):ℤ)-4
def fastEdge (c d:ℕ):ℤ:=fastWeight (if d%2=1 then (c*fastInv d)%64 else 64+((d*fastInv c)%64)/2)
private theorem inv_cells : (List.range 64).all (fun i=>decide (fastInv i=inv64[i]!))=true:=by decide +kernel
private theorem weight_cells : (List.range 96).all (fun i=>decide (fastWeight i=manin[i]!))=true:=by decide +kernel
private theorem inv_eq (i:ℕ):fastInv i=inv64[i%64]!:=by
  have h:=of_decide_eq_true (List.all_eq_true.mp inv_cells (i%64) (List.mem_range.mpr (Nat.mod_lt _ (by decide))))
  simpa only [fastInv,Nat.mod_mod] using h
private theorem weight_eq (i:ℕ) (h:i<96):fastWeight i=manin[i]!:=of_decide_eq_true (List.all_eq_true.mp weight_cells i (List.mem_range.mpr h))
theorem fastEdge_eq (c d:ℕ):fastEdge c d=edge c d:=by
  unfold fastEdge edge
  split <;> rw [weight_eq,inv_eq] <;> omega

def fastWalk:ℕ→ℕ→ℕ→ℕ→ℕ→Bool→ℤ
  | 0,_,_,_,_,_=>0
  | f+1,b,a,l,m,s=>if a=0 then 0 else
    let t:=(b/a*m+l)%64
    fastEdge (if s then 64-m else m) t+fastWalk f a (b%a) m t (!s)
theorem fastWalk_eq (f b a l m:ℕ) (s:Bool):fastWalk f b a l m s=walk f b a l m s:=by
  induction f generalizing b a l m s with
  | zero=>rfl
  | succ f ih=>simp only [fastWalk,walk,fastEdge_eq,ih]

def summand (b a:ℕ):ℤ:=jac (a+1) a b*(2+fastWalk (a+1) b a 0 1 true)
def segment (b start n:ℕ):ℤ:=((List.range' start n).map (summand b)).sum
private theorem fold_eq (b:ℕ) (xs:List ℕ) (i:ℤ):
    xs.foldl (fun t a=>t+jac (a+1) a b*pathScore a b) i=i+(xs.map (summand b)).sum:=by
  induction xs generalizing i with
  | nil=>simp
  | cons a xs ih=>
    rw [List.foldl_cons,ih]
    simp only [List.map_cons,List.sum_cons,summand,fastWalk_eq,pathScore,add_assoc]
theorem twist_segment (b:ℕ):twist b=segment b 0 b:=by
  unfold twist segment
  rw [fold_eq,zero_add,List.range_eq_range']
theorem segment_split (b s n m:ℕ):segment b s (n+m)=segment b s n+segment b (s+n) m:=by
  simp only [segment,←List.range'_append_1,List.map_append,List.sum_append]
def packedWeight (i:ℕ):ℤ:=((1243176254803498859483248481013472049486753093930040179492527202222510389387851312650624640/9^i%9:ℕ):ℤ)-4
def packedEdge (c d:ℕ):ℤ:=packedWeight (if d%2=1 then c*d^15%64 else 64+(d*c^15%64)/2)
private theorem digits:(List.range 96).all (fun i=>decide (manin[i]! = packedWeight i))=true:=by decide +kernel
private theorem inverse_cells:(List.range 64).all (fun i=>decide (inv64[i]! = i^15%64))=true:=by decide +kernel
private theorem inverse_power (i:ℕ):inv64[i%64]! = i^15%64:=by
  rw [Nat.pow_mod i 15 64]
  exact of_decide_eq_true (List.all_eq_true.mp inverse_cells _ (List.mem_range.mpr (Nat.mod_lt _ (by decide))))
private theorem digit (i:ℕ) (hi:i<96):manin[i]! = packedWeight i:=of_decide_eq_true (List.all_eq_true.mp digits _ (List.mem_range.mpr hi))
theorem packed_edge (c d:ℕ):edge c d=packedEdge c d:=by
  unfold edge packedEdge
  split <;> rw [inverse_power,Nat.mul_mod_mod,digit] <;> omega

theorem walk_stable (a:ℕ):∀b l m f g:ℕ,∀s:Bool,a<f → a<g → walk f b a l m s=walk g b a l m s:=by
  induction a using Nat.strong_induction_on with
  | h a ih=>
    intro b l m f g s af ag
    cases f with
    | zero=>omega
    | succ f=>
      cases g with
      | zero=>omega
      | succ g=>
        by_cases z:a=0
        · simp only [walk,z,if_true]
        · have rem:=Nat.mod_lt b (show 0<a by omega)
          simp only [walk,if_neg z]
          rw [ih (b%a) rem a m ((b/a*m+l)%64) f g (!s) (by omega) (by omega)]

def canonical (b a l m:ℕ) (s:Bool):ℤ:=walk (a+1) b a l m s
theorem canonical_law (b a l m:ℕ) (s:Bool):canonical b a l m s=
    (if a=0 then 0 else let t:=(b/a*m+l)%64;packedEdge (if s then 64-m else m) t+canonical a (b%a) m t (!s)):=by
  unfold canonical
  rw [walk]
  by_cases z:a=0
  · simp only [z,if_true]
  · simp only [if_neg z,packed_edge]
    rw [walk_stable (b%a) a m ((b/a*m+l)%64) a (b%a+1) (!s) (Nat.mod_lt _ (by omega)) (by omega)]
theorem canonical_value (b:ℕ) (odd:b%2=1):
    (List.range b).foldl (fun (v:ℤ) (a:ℕ)=>v+jacobiSym (a:ℤ) b*(2+canonical b a 0 1 true)) 0=twist b:=(twist_eq b odd).symm
private theorem canonical_unique {w:ℕ→ℕ→ℕ→ℕ→Bool→ℤ}
    (law:∀b a l m:ℕ,∀s:Bool,w b a l m s=(if a=0 then 0 else let t:=(b/a*m+l)%64;
      packedEdge (if s then 64-m else m) t+w a (b%a) m t (!s))):w=canonical:=by
  funext b a l m s
  induction a using Nat.strong_induction_on generalizing b l m s with
  | h a ih=>
    rw [law,canonical_law]
    by_cases z:a=0
    · simp only [z,if_true]
    · simp only [if_neg z]
      rw [ih (b%a) (Nat.mod_lt _ (by omega))]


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
open Finset
private theorem segment_range (b s n:ℕ):segment b s n=∑a∈range n,summand b (s+a):=by
  induction n with
  | zero=>simp [segment]
  | succ n ih=>
    rw [segment_split b s n 1,ih,Finset.sum_range_succ]
    simp [segment]

theorem half_twist {b:ℕ} (one:b%4=1) (more:1<b):twist b=2*segment b 1 (b/2):=by
  let t:=b/2
  have size:b=1+t+t:=by dsimp [t];omega
  have first:segment b 0 1=0:=by simp [segment,summand,jac,show b≠1 by omega]
  have pair:segment b (1+t) t=segment b 1 t:=by
    rw [segment_range,segment_range,←Finset.sum_range_reflect (fun i=>summand b (1+i)) t]
    apply Finset.sum_congr rfl
    intro i hi
    have small:=Finset.mem_range.mp hi
    have ap:0<1+(t-1-i):=by omega
    have lt:2*(1+(t-1-i))<b:=by omega
    have e:1+t+i=b-(1+(t-1-i)):=by omega
    rw [e,summand_reflect_small one ap lt]
  rw [twist_segment]
  change segment b 0 b=2*segment b 1 t
  conv_lhs=>arg 3;rw [size]
  rw [segment_split b 0 (1+t) t,segment_split b 0 1 t,zero_add,zero_add,first,zero_add,pair,two_mul]
namespace Value41
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1:segment 41 1 20=16:=by decide +kernel
private theorem combine {b s n m:ℕ} {x y:ℤ} (h:segment b s n=x) (k:segment b (s+n) m=y):segment b s (n+m)=x+y:=by rw [segment_split,h,k]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 120000000 in
theorem value:twist 41=32:=by
  have h:segment 41 1 (41/2)=16:=block1
  rw [half_twist (by decide) (by decide),h] <;> decide
end Value41
namespace Value73
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1:segment 73 1 36=16:=by decide +kernel
private theorem combine {b s n m:ℕ} {x y:ℤ} (h:segment b s n=x) (k:segment b (s+n) m=y):segment b s (n+m)=x+y:=by rw [segment_split,h,k]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 120000000 in
theorem value:twist 73=32:=by
  have h:segment 73 1 (73/2)=16:=block1
  rw [half_twist (by decide) (by decide),h] <;> decide
end Value73
namespace Value89
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1:segment 89 1 44=16:=by decide +kernel
private theorem combine {b s n m:ℕ} {x y:ℤ} (h:segment b s n=x) (k:segment b (s+n) m=y):segment b s (n+m)=x+y:=by rw [segment_split,h,k]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 120000000 in
theorem value:twist 89=32:=by
  have h:segment 89 1 (89/2)=16:=block1
  rw [half_twist (by decide) (by decide),h] <;> decide
end Value89
namespace Value137
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1:segment 137 1 68=16:=by decide +kernel
private theorem combine {b s n m:ℕ} {x y:ℤ} (h:segment b s n=x) (k:segment b (s+n) m=y):segment b s (n+m)=x+y:=by rw [segment_split,h,k]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 120000000 in
theorem value:twist 137=32:=by
  have h:segment 137 1 (137/2)=16:=block1
  rw [half_twist (by decide) (by decide),h] <;> decide
end Value137
namespace Value233
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1:segment 233 1 116=16:=by decide +kernel
private theorem combine {b s n m:ℕ} {x y:ℤ} (h:segment b s n=x) (k:segment b (s+n) m=y):segment b s (n+m)=x+y:=by rw [segment_split,h,k]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 120000000 in
theorem value:twist 233=32:=by
  have h:segment 233 1 (233/2)=16:=block1
  rw [half_twist (by decide) (by decide),h] <;> decide
end Value233
namespace Value241
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1:segment 241 1 120=64:=by decide +kernel
private theorem combine {b s n m:ℕ} {x y:ℤ} (h:segment b s n=x) (k:segment b (s+n) m=y):segment b s (n+m)=x+y:=by rw [segment_split,h,k]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 120000000 in
theorem value:twist 241=128:=by
  have h:segment 241 1 (241/2)=64:=block1
  rw [half_twist (by decide) (by decide),h] <;> decide
end Value241
namespace Value281
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1:segment 281 1 128=4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block129:segment 281 129 12=12:=by decide +kernel
private theorem combine {b s n m:ℕ} {x y:ℤ} (h:segment b s n=x) (k:segment b (s+n) m=y):segment b s (n+m)=x+y:=by rw [segment_split,h,k]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 120000000 in
theorem value:twist 281=32:=by
  have h:segment 281 1 (281/2)=16:=combine block1 (block129)
  rw [half_twist (by decide) (by decide),h] <;> decide
end Value281
namespace Value313
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1:segment 313 1 128=20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block129:segment 313 129 28=-4:=by decide +kernel
private theorem combine {b s n m:ℕ} {x y:ℤ} (h:segment b s n=x) (k:segment b (s+n) m=y):segment b s (n+m)=x+y:=by rw [segment_split,h,k]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 120000000 in
theorem value:twist 313=32:=by
  have h:segment 313 1 (313/2)=16:=combine block1 (block129)
  rw [half_twist (by decide) (by decide),h] <;> decide
end Value313
namespace Value353
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1:segment 353 1 128=76:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block129:segment 353 129 48=-12:=by decide +kernel
private theorem combine {b s n m:ℕ} {x y:ℤ} (h:segment b s n=x) (k:segment b (s+n) m=y):segment b s (n+m)=x+y:=by rw [segment_split,h,k]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 120000000 in
theorem value:twist 353=128:=by
  have h:segment 353 1 (353/2)=64:=combine block1 (block129)
  rw [half_twist (by decide) (by decide),h] <;> decide
end Value353
namespace Value401
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1:segment 401 1 128=76:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block129:segment 401 129 72=-12:=by decide +kernel
private theorem combine {b s n m:ℕ} {x y:ℤ} (h:segment b s n=x) (k:segment b (s+n) m=y):segment b s (n+m)=x+y:=by rw [segment_split,h,k]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 120000000 in
theorem value:twist 401=128:=by
  have h:segment 401 1 (401/2)=64:=combine block1 (block129)
  rw [half_twist (by decide) (by decide),h] <;> decide
end Value401
namespace Value409
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1:segment 409 1 128=8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block129:segment 409 129 76=8:=by decide +kernel
private theorem combine {b s n m:ℕ} {x y:ℤ} (h:segment b s n=x) (k:segment b (s+n) m=y):segment b s (n+m)=x+y:=by rw [segment_split,h,k]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 120000000 in
theorem value:twist 409=32:=by
  have h:segment 409 1 (409/2)=16:=combine block1 (block129)
  rw [half_twist (by decide) (by decide),h] <;> decide
end Value409
namespace Value449
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1:segment 449 1 128=36:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block129:segment 449 129 96=28:=by decide +kernel
private theorem combine {b s n m:ℕ} {x y:ℤ} (h:segment b s n=x) (k:segment b (s+n) m=y):segment b s (n+m)=x+y:=by rw [segment_split,h,k]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 120000000 in
theorem value:twist 449=128:=by
  have h:segment 449 1 (449/2)=64:=combine block1 (block129)
  rw [half_twist (by decide) (by decide),h] <;> decide
end Value449
namespace Value457
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1:segment 457 1 128=32:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block129:segment 457 129 100=-16:=by decide +kernel
private theorem combine {b s n m:ℕ} {x y:ℤ} (h:segment b s n=x) (k:segment b (s+n) m=y):segment b s (n+m)=x+y:=by rw [segment_split,h,k]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 120000000 in
theorem value:twist 457=32:=by
  have h:segment 457 1 (457/2)=16:=combine block1 (block129)
  rw [half_twist (by decide) (by decide),h] <;> decide
end Value457
namespace Value521
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1:segment 521 1 128=-36:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block129:segment 521 129 128=48:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block257:segment 521 257 4=4:=by decide +kernel
private theorem combine {b s n m:ℕ} {x y:ℤ} (h:segment b s n=x) (k:segment b (s+n) m=y):segment b s (n+m)=x+y:=by rw [segment_split,h,k]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 120000000 in
theorem value:twist 521=32:=by
  have h:segment 521 1 (521/2)=16:=combine block1 (combine block129 (block257))
  rw [half_twist (by decide) (by decide),h] <;> decide
end Value521
namespace Value569
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1:segment 569 1 128=20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block129:segment 569 129 128=-12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block257:segment 569 257 28=8:=by decide +kernel
private theorem combine {b s n m:ℕ} {x y:ℤ} (h:segment b s n=x) (k:segment b (s+n) m=y):segment b s (n+m)=x+y:=by rw [segment_split,h,k]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 120000000 in
theorem value:twist 569=32:=by
  have h:segment 569 1 (569/2)=16:=combine block1 (combine block129 (block257))
  rw [half_twist (by decide) (by decide),h] <;> decide
end Value569
namespace Value601
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1:segment 601 1 128=24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block129:segment 601 129 128=-12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block257:segment 601 257 44=4:=by decide +kernel
private theorem combine {b s n m:ℕ} {x y:ℤ} (h:segment b s n=x) (k:segment b (s+n) m=y):segment b s (n+m)=x+y:=by rw [segment_split,h,k]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 120000000 in
theorem value:twist 601=32:=by
  have h:segment 601 1 (601/2)=16:=combine block1 (combine block129 (block257))
  rw [half_twist (by decide) (by decide),h] <;> decide
end Value601
namespace Value617
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1:segment 617 1 128=-4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block129:segment 617 129 128=24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block257:segment 617 257 52=-4:=by decide +kernel
private theorem combine {b s n m:ℕ} {x y:ℤ} (h:segment b s n=x) (k:segment b (s+n) m=y):segment b s (n+m)=x+y:=by rw [segment_split,h,k]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 120000000 in
theorem value:twist 617=32:=by
  have h:segment 617 1 (617/2)=16:=combine block1 (combine block129 (block257))
  rw [half_twist (by decide) (by decide),h] <;> decide
end Value617
namespace Value761
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1:segment 761 1 128=56:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block129:segment 761 129 128=-8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block257:segment 761 257 124=96:=by decide +kernel
private theorem combine {b s n m:ℕ} {x y:ℤ} (h:segment b s n=x) (k:segment b (s+n) m=y):segment b s (n+m)=x+y:=by rw [segment_split,h,k]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 120000000 in
theorem value:twist 761=288:=by
  have h:segment 761 1 (761/2)=144:=combine block1 (combine block129 (block257))
  rw [half_twist (by decide) (by decide),h] <;> decide
end Value761
namespace Value769
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1:segment 769 1 128=44:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block129:segment 769 129 128=0:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block257:segment 769 257 128=20:=by decide +kernel
private theorem combine {b s n m:ℕ} {x y:ℤ} (h:segment b s n=x) (k:segment b (s+n) m=y):segment b s (n+m)=x+y:=by rw [segment_split,h,k]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 120000000 in
theorem value:twist 769=128:=by
  have h:segment 769 1 (769/2)=64:=combine block1 (combine block129 (block257))
  rw [half_twist (by decide) (by decide),h] <;> decide
end Value769
namespace Value809
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1:segment 809 1 128=-20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block129:segment 809 129 128=-16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block257:segment 809 257 128=56:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block385:segment 809 385 20=-4:=by decide +kernel
private theorem combine {b s n m:ℕ} {x y:ℤ} (h:segment b s n=x) (k:segment b (s+n) m=y):segment b s (n+m)=x+y:=by rw [segment_split,h,k]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 120000000 in
theorem value:twist 809=32:=by
  have h:segment 809 1 (809/2)=16:=combine block1 (combine block129 (combine block257 (block385)))
  rw [half_twist (by decide) (by decide),h] <;> decide
end Value809
namespace Value857
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1:segment 857 1 128=16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block129:segment 857 129 128=-8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block257:segment 857 257 128=24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block385:segment 857 385 44=-16:=by decide +kernel
private theorem combine {b s n m:ℕ} {x y:ℤ} (h:segment b s n=x) (k:segment b (s+n) m=y):segment b s (n+m)=x+y:=by rw [segment_split,h,k]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 120000000 in
theorem value:twist 857=32:=by
  have h:segment 857 1 (857/2)=16:=combine block1 (combine block129 (combine block257 (block385)))
  rw [half_twist (by decide) (by decide),h] <;> decide
end Value857
namespace Value937
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1:segment 937 1 128=64:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block129:segment 937 129 128=-8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block257:segment 937 257 128=-32:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block385:segment 937 385 84=-8:=by decide +kernel
private theorem combine {b s n m:ℕ} {x y:ℤ} (h:segment b s n=x) (k:segment b (s+n) m=y):segment b s (n+m)=x+y:=by rw [segment_split,h,k]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 120000000 in
theorem value:twist 937=32:=by
  have h:segment 937 1 (937/2)=16:=combine block1 (combine block129 (combine block257 (block385)))
  rw [half_twist (by decide) (by decide),h] <;> decide
end Value937
namespace Value953
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1:segment 953 1 128=48:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block129:segment 953 129 128=-44:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block257:segment 953 257 128=28:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block385:segment 953 385 92=-16:=by decide +kernel
private theorem combine {b s n m:ℕ} {x y:ℤ} (h:segment b s n=x) (k:segment b (s+n) m=y):segment b s (n+m)=x+y:=by rw [segment_split,h,k]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 120000000 in
theorem value:twist 953=32:=by
  have h:segment 953 1 (953/2)=16:=combine block1 (combine block129 (combine block257 (block385)))
  rw [half_twist (by decide) (by decide),h] <;> decide
end Value953
namespace Value977
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1:segment 977 1 128=60:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block129:segment 977 129 128=-20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block257:segment 977 257 128=56:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block385:segment 977 385 104=-32:=by decide +kernel
private theorem combine {b s n m:ℕ} {x y:ℤ} (h:segment b s n=x) (k:segment b (s+n) m=y):segment b s (n+m)=x+y:=by rw [segment_split,h,k]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 120000000 in
theorem value:twist 977=128:=by
  have h:segment 977 1 (977/2)=64:=combine block1 (combine block129 (combine block257 (block385)))
  rw [half_twist (by decide) (by decide),h] <;> decide
end Value977
namespace Value1009
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1:segment 1009 1 128=56:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block129:segment 1009 129 128=20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block257:segment 1009 257 128=60:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block385:segment 1009 385 120=-72:=by decide +kernel
private theorem combine {b s n m:ℕ} {x y:ℤ} (h:segment b s n=x) (k:segment b (s+n) m=y):segment b s (n+m)=x+y:=by rw [segment_split,h,k]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 120000000 in
theorem value:twist 1009=128:=by
  have h:segment 1009 1 (1009/2)=64:=combine block1 (combine block129 (combine block257 (block385)))
  rw [half_twist (by decide) (by decide),h] <;> decide
end Value1009
namespace Value1033
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1:segment 1033 1 128=56:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block129:segment 1033 129 128=-12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block257:segment 1033 257 128=-52:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block385:segment 1033 385 128=28:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block513:segment 1033 513 4=-4:=by decide +kernel
private theorem combine {b s n m:ℕ} {x y:ℤ} (h:segment b s n=x) (k:segment b (s+n) m=y):segment b s (n+m)=x+y:=by rw [segment_split,h,k]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 120000000 in
theorem value:twist 1033=32:=by
  have h:segment 1033 1 (1033/2)=16:=combine block1 (combine block129 (combine block257 (combine block385 (block513))))
  rw [half_twist (by decide) (by decide),h] <;> decide
end Value1033
namespace Value1049
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1:segment 1049 1 128=24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block129:segment 1049 129 128=-32:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block257:segment 1049 257 128=44:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block385:segment 1049 385 128=-12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block513:segment 1049 513 12=-8:=by decide +kernel
private theorem combine {b s n m:ℕ} {x y:ℤ} (h:segment b s n=x) (k:segment b (s+n) m=y):segment b s (n+m)=x+y:=by rw [segment_split,h,k]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 120000000 in
theorem value:twist 1049=32:=by
  have h:segment 1049 1 (1049/2)=16:=combine block1 (combine block129 (combine block257 (combine block385 (block513))))
  rw [half_twist (by decide) (by decide),h] <;> decide
end Value1049
namespace Value1097
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1:segment 1097 1 128=-12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block129:segment 1097 129 128=24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block257:segment 1097 257 128=36:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block385:segment 1097 385 128=4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block513:segment 1097 513 36=-36:=by decide +kernel
private theorem combine {b s n m:ℕ} {x y:ℤ} (h:segment b s n=x) (k:segment b (s+n) m=y):segment b s (n+m)=x+y:=by rw [segment_split,h,k]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 120000000 in
theorem value:twist 1097=32:=by
  have h:segment 1097 1 (1097/2)=16:=combine block1 (combine block129 (combine block257 (combine block385 (block513))))
  rw [half_twist (by decide) (by decide),h] <;> decide
end Value1097
namespace Value1129
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1:segment 1129 1 128=24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block129:segment 1129 129 128=0:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block257:segment 1129 257 128=0:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block385:segment 1129 385 128=-32:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block513:segment 1129 513 52=24:=by decide +kernel
private theorem combine {b s n m:ℕ} {x y:ℤ} (h:segment b s n=x) (k:segment b (s+n) m=y):segment b s (n+m)=x+y:=by rw [segment_split,h,k]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 120000000 in
theorem value:twist 1129=32:=by
  have h:segment 1129 1 (1129/2)=16:=combine block1 (combine block129 (combine block257 (combine block385 (block513))))
  rw [half_twist (by decide) (by decide),h] <;> decide
end Value1129
namespace Value1193
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1:segment 1193 1 128=-8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block129:segment 1193 129 128=-16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block257:segment 1193 257 128=64:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block385:segment 1193 385 128=24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block513:segment 1193 513 84=-48:=by decide +kernel
private theorem combine {b s n m:ℕ} {x y:ℤ} (h:segment b s n=x) (k:segment b (s+n) m=y):segment b s (n+m)=x+y:=by rw [segment_split,h,k]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 120000000 in
theorem value:twist 1193=32:=by
  have h:segment 1193 1 (1193/2)=16:=combine block1 (combine block129 (combine block257 (combine block385 (block513))))
  rw [half_twist (by decide) (by decide),h] <;> decide
end Value1193
namespace Value1201
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1:segment 1201 1 128=60:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block129:segment 1201 129 128=0:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block257:segment 1201 257 128=-32:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block385:segment 1201 385 128=36:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block513:segment 1201 513 88=0:=by decide +kernel
private theorem combine {b s n m:ℕ} {x y:ℤ} (h:segment b s n=x) (k:segment b (s+n) m=y):segment b s (n+m)=x+y:=by rw [segment_split,h,k]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 120000000 in
theorem value:twist 1201=128:=by
  have h:segment 1201 1 (1201/2)=64:=combine block1 (combine block129 (combine block257 (combine block385 (block513))))
  rw [half_twist (by decide) (by decide),h] <;> decide
end Value1201
namespace Value1249
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1:segment 1249 1 128=48:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block129:segment 1249 129 128=-32:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block257:segment 1249 257 128=80:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block385:segment 1249 385 128=8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block513:segment 1249 513 112=-40:=by decide +kernel
private theorem combine {b s n m:ℕ} {x y:ℤ} (h:segment b s n=x) (k:segment b (s+n) m=y):segment b s (n+m)=x+y:=by rw [segment_split,h,k]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 120000000 in
theorem value:twist 1249=128:=by
  have h:segment 1249 1 (1249/2)=64:=combine block1 (combine block129 (combine block257 (combine block385 (block513))))
  rw [half_twist (by decide) (by decide),h] <;> decide
end Value1249
namespace Value1289
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1:segment 1289 1 128=-12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block129:segment 1289 129 128=28:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block257:segment 1289 257 128=-28:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block385:segment 1289 385 128=20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block513:segment 1289 513 128=12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block641:segment 1289 641 4=-4:=by decide +kernel
private theorem combine {b s n m:ℕ} {x y:ℤ} (h:segment b s n=x) (k:segment b (s+n) m=y):segment b s (n+m)=x+y:=by rw [segment_split,h,k]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 120000000 in
theorem value:twist 1289=32:=by
  have h:segment 1289 1 (1289/2)=16:=combine block1 (combine block129 (combine block257 (combine block385 (combine block513 (block641)))))
  rw [half_twist (by decide) (by decide),h] <;> decide
end Value1289
namespace Value1321
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1:segment 1321 1 128=36:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block129:segment 1321 129 128=20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block257:segment 1321 257 128=-8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block385:segment 1321 385 128=12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block513:segment 1321 513 128=-4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block641:segment 1321 641 20=-40:=by decide +kernel
private theorem combine {b s n m:ℕ} {x y:ℤ} (h:segment b s n=x) (k:segment b (s+n) m=y):segment b s (n+m)=x+y:=by rw [segment_split,h,k]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 120000000 in
theorem value:twist 1321=32:=by
  have h:segment 1321 1 (1321/2)=16:=combine block1 (combine block129 (combine block257 (combine block385 (combine block513 (block641)))))
  rw [half_twist (by decide) (by decide),h] <;> decide
end Value1321
namespace Value1361
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1:segment 1361 1 128=12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block129:segment 1361 129 128=0:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block257:segment 1361 257 128=32:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block385:segment 1361 385 128=52:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block513:segment 1361 513 128=-16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block641:segment 1361 641 40=-16:=by decide +kernel
private theorem combine {b s n m:ℕ} {x y:ℤ} (h:segment b s n=x) (k:segment b (s+n) m=y):segment b s (n+m)=x+y:=by rw [segment_split,h,k]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 120000000 in
theorem value:twist 1361=128:=by
  have h:segment 1361 1 (1361/2)=64:=combine block1 (combine block129 (combine block257 (combine block385 (combine block513 (block641)))))
  rw [half_twist (by decide) (by decide),h] <;> decide
end Value1361
namespace Value1433
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1:segment 1433 1 128=28:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block129:segment 1433 129 128=-40:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block257:segment 1433 257 128=-16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block385:segment 1433 385 128=16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block513:segment 1433 513 128=32:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block641:segment 1433 641 76=-4:=by decide +kernel
private theorem combine {b s n m:ℕ} {x y:ℤ} (h:segment b s n=x) (k:segment b (s+n) m=y):segment b s (n+m)=x+y:=by rw [segment_split,h,k]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 120000000 in
theorem value:twist 1433=32:=by
  have h:segment 1433 1 (1433/2)=16:=combine block1 (combine block129 (combine block257 (combine block385 (combine block513 (block641)))))
  rw [half_twist (by decide) (by decide),h] <;> decide
end Value1433
namespace Value1481
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1:segment 1481 1 128=44:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block129:segment 1481 129 128=-24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block257:segment 1481 257 128=-12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block385:segment 1481 385 128=32:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block513:segment 1481 513 128=12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block641:segment 1481 641 100=-36:=by decide +kernel
private theorem combine {b s n m:ℕ} {x y:ℤ} (h:segment b s n=x) (k:segment b (s+n) m=y):segment b s (n+m)=x+y:=by rw [segment_split,h,k]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 120000000 in
theorem value:twist 1481=32:=by
  have h:segment 1481 1 (1481/2)=16:=combine block1 (combine block129 (combine block257 (combine block385 (combine block513 (block641)))))
  rw [half_twist (by decide) (by decide),h] <;> decide
end Value1481
namespace Value1489
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1:segment 1489 1 128=28:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block129:segment 1489 129 128=16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block257:segment 1489 257 128=20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block385:segment 1489 385 128=-36:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block513:segment 1489 513 128=16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block641:segment 1489 641 104=20:=by decide +kernel
private theorem combine {b s n m:ℕ} {x y:ℤ} (h:segment b s n=x) (k:segment b (s+n) m=y):segment b s (n+m)=x+y:=by rw [segment_split,h,k]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 120000000 in
theorem value:twist 1489=128:=by
  have h:segment 1489 1 (1489/2)=64:=combine block1 (combine block129 (combine block257 (combine block385 (combine block513 (block641)))))
  rw [half_twist (by decide) (by decide),h] <;> decide
end Value1489
namespace Value1553
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1:segment 1553 1 128=40:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block129:segment 1553 129 128=0:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block257:segment 1553 257 128=20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block385:segment 1553 385 128=32:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block513:segment 1553 513 128=28:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block641:segment 1553 641 128=-44:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block769:segment 1553 769 8=-12:=by decide +kernel
private theorem combine {b s n m:ℕ} {x y:ℤ} (h:segment b s n=x) (k:segment b (s+n) m=y):segment b s (n+m)=x+y:=by rw [segment_split,h,k]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 120000000 in
theorem value:twist 1553=128:=by
  have h:segment 1553 1 (1553/2)=64:=combine block1 (combine block129 (combine block257 (combine block385 (combine block513 (combine block641 (block769))))))
  rw [half_twist (by decide) (by decide),h] <;> decide
end Value1553
namespace Value1601
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1:segment 1601 1 128=8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block129:segment 1601 129 128=76:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block257:segment 1601 257 128=28:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block385:segment 1601 385 128=48:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block513:segment 1601 513 128=36:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block641:segment 1601 641 128=40:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block769:segment 1601 769 32=20:=by decide +kernel
private theorem combine {b s n m:ℕ} {x y:ℤ} (h:segment b s n=x) (k:segment b (s+n) m=y):segment b s (n+m)=x+y:=by rw [segment_split,h,k]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 120000000 in
theorem value:twist 1601=512:=by
  have h:segment 1601 1 (1601/2)=256:=combine block1 (combine block129 (combine block257 (combine block385 (combine block513 (combine block641 (block769))))))
  rw [half_twist (by decide) (by decide),h] <;> decide
end Value1601
namespace Value1609
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1:segment 1609 1 128=44:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block129:segment 1609 129 128=4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block257:segment 1609 257 128=-60:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block385:segment 1609 385 128=60:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block513:segment 1609 513 128=-28:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block641:segment 1609 641 128=20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block769:segment 1609 769 36=-24:=by decide +kernel
private theorem combine {b s n m:ℕ} {x y:ℤ} (h:segment b s n=x) (k:segment b (s+n) m=y):segment b s (n+m)=x+y:=by rw [segment_split,h,k]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 120000000 in
theorem value:twist 1609=32:=by
  have h:segment 1609 1 (1609/2)=16:=combine block1 (combine block129 (combine block257 (combine block385 (combine block513 (combine block641 (block769))))))
  rw [half_twist (by decide) (by decide),h] <;> decide
end Value1609
namespace Value1657
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1:segment 1657 1 128=44:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block129:segment 1657 129 128=12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block257:segment 1657 257 128=12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block385:segment 1657 385 128=4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block513:segment 1657 513 128=40:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block641:segment 1657 641 128=24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block769:segment 1657 769 60=8:=by decide +kernel
private theorem combine {b s n m:ℕ} {x y:ℤ} (h:segment b s n=x) (k:segment b (s+n) m=y):segment b s (n+m)=x+y:=by rw [segment_split,h,k]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 120000000 in
theorem value:twist 1657=288:=by
  have h:segment 1657 1 (1657/2)=144:=combine block1 (combine block129 (combine block257 (combine block385 (combine block513 (combine block641 (block769))))))
  rw [half_twist (by decide) (by decide),h] <;> decide
end Value1657
namespace Value1697
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1:segment 1697 1 128=68:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block129:segment 1697 129 128=0:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block257:segment 1697 257 128=-12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block385:segment 1697 385 128=24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block513:segment 1697 513 128=24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block641:segment 1697 641 128=-20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block769:segment 1697 769 80=-20:=by decide +kernel
private theorem combine {b s n m:ℕ} {x y:ℤ} (h:segment b s n=x) (k:segment b (s+n) m=y):segment b s (n+m)=x+y:=by rw [segment_split,h,k]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 120000000 in
theorem value:twist 1697=128:=by
  have h:segment 1697 1 (1697/2)=64:=combine block1 (combine block129 (combine block257 (combine block385 (combine block513 (combine block641 (block769))))))
  rw [half_twist (by decide) (by decide),h] <;> decide
end Value1697
namespace Value1721
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1:segment 1721 1 128=68:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block129:segment 1721 129 128=40:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block257:segment 1721 257 128=20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block385:segment 1721 385 128=-24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block513:segment 1721 513 128=4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block641:segment 1721 641 128=32:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block769:segment 1721 769 92=4:=by decide +kernel
private theorem combine {b s n m:ℕ} {x y:ℤ} (h:segment b s n=x) (k:segment b (s+n) m=y):segment b s (n+m)=x+y:=by rw [segment_split,h,k]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 120000000 in
theorem value:twist 1721=288:=by
  have h:segment 1721 1 (1721/2)=144:=combine block1 (combine block129 (combine block257 (combine block385 (combine block513 (combine block641 (block769))))))
  rw [half_twist (by decide) (by decide),h] <;> decide
end Value1721
namespace Value1753
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1:segment 1753 1 128=52:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block129:segment 1753 129 128=-28:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block257:segment 1753 257 128=32:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block385:segment 1753 385 128=-16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block513:segment 1753 513 128=-16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block641:segment 1753 641 128=48:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block769:segment 1753 769 108=-56:=by decide +kernel
private theorem combine {b s n m:ℕ} {x y:ℤ} (h:segment b s n=x) (k:segment b (s+n) m=y):segment b s (n+m)=x+y:=by rw [segment_split,h,k]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 120000000 in
theorem value:twist 1753=32:=by
  have h:segment 1753 1 (1753/2)=16:=combine block1 (combine block129 (combine block257 (combine block385 (combine block513 (combine block641 (block769))))))
  rw [half_twist (by decide) (by decide),h] <;> decide
end Value1753
namespace Value1801
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1:segment 1801 1 128=56:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block129:segment 1801 129 128=32:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block257:segment 1801 257 128=8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block385:segment 1801 385 128=-36:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block513:segment 1801 513 128=-52:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block641:segment 1801 641 128=12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block769:segment 1801 769 128=0:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block897:segment 1801 897 4=-4:=by decide +kernel
private theorem combine {b s n m:ℕ} {x y:ℤ} (h:segment b s n=x) (k:segment b (s+n) m=y):segment b s (n+m)=x+y:=by rw [segment_split,h,k]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 120000000 in
theorem value:twist 1801=32:=by
  have h:segment 1801 1 (1801/2)=16:=combine block1 (combine block129 (combine block257 (combine block385 (combine block513 (combine block641 (combine block769 (block897)))))))
  rw [half_twist (by decide) (by decide),h] <;> decide
end Value1801
namespace Value1913
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1:segment 1913 1 128=60:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block129:segment 1913 129 128=36:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block257:segment 1913 257 128=-12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block385:segment 1913 385 128=64:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block513:segment 1913 513 128=-8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block641:segment 1913 641 128=44:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block769:segment 1913 769 128=-4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block897:segment 1913 897 60=-36:=by decide +kernel
private theorem combine {b s n m:ℕ} {x y:ℤ} (h:segment b s n=x) (k:segment b (s+n) m=y):segment b s (n+m)=x+y:=by rw [segment_split,h,k]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 120000000 in
theorem value:twist 1913=288:=by
  have h:segment 1913 1 (1913/2)=144:=combine block1 (combine block129 (combine block257 (combine block385 (combine block513 (combine block641 (combine block769 (block897)))))))
  rw [half_twist (by decide) (by decide),h] <;> decide
end Value1913
namespace Value1993
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1:segment 1993 1 128=20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block129:segment 1993 129 128=24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block257:segment 1993 257 128=-44:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block385:segment 1993 385 128=8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block513:segment 1993 513 128=16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block641:segment 1993 641 128=4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block769:segment 1993 769 128=56:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block897:segment 1993 897 100=-68:=by decide +kernel
private theorem combine {b s n m:ℕ} {x y:ℤ} (h:segment b s n=x) (k:segment b (s+n) m=y):segment b s (n+m)=x+y:=by rw [segment_split,h,k]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 120000000 in
theorem value:twist 1993=32:=by
  have h:segment 1993 1 (1993/2)=16:=combine block1 (combine block129 (combine block257 (combine block385 (combine block513 (combine block641 (combine block769 (block897)))))))
  rw [half_twist (by decide) (by decide),h] <;> decide
end Value1993
namespace Value2017
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1:segment 2017 1 128=24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block129:segment 2017 129 128=16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block257:segment 2017 257 128=28:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block385:segment 2017 385 128=-44:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block513:segment 2017 513 128=16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block641:segment 2017 641 128=-12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block769:segment 2017 769 128=20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block897:segment 2017 897 112=16:=by decide +kernel
private theorem combine {b s n m:ℕ} {x y:ℤ} (h:segment b s n=x) (k:segment b (s+n) m=y):segment b s (n+m)=x+y:=by rw [segment_split,h,k]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 120000000 in
theorem value:twist 2017=128:=by
  have h:segment 2017 1 (2017/2)=64:=combine block1 (combine block129 (combine block257 (combine block385 (combine block513 (combine block641 (combine block769 (block897)))))))
  rw [half_twist (by decide) (by decide),h] <;> decide
end Value2017
namespace Value2081
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1:segment 2081 1 128=36:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block129:segment 2081 129 128=0:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block257:segment 2081 257 128=-8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block385:segment 2081 385 128=-4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block513:segment 2081 513 128=16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block641:segment 2081 641 128=40:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block769:segment 2081 769 128=-8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block897:segment 2081 897 128=-20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1025:segment 2081 1025 16=12:=by decide +kernel
private theorem combine {b s n m:ℕ} {x y:ℤ} (h:segment b s n=x) (k:segment b (s+n) m=y):segment b s (n+m)=x+y:=by rw [segment_split,h,k]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 120000000 in
theorem value:twist 2081=128:=by
  have h:segment 2081 1 (2081/2)=64:=combine block1 (combine block129 (combine block257 (combine block385 (combine block513 (combine block641 (combine block769 (combine block897 (block1025))))))))
  rw [half_twist (by decide) (by decide),h] <;> decide
end Value2081
namespace Value2089
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1:segment 2089 1 128=88:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block129:segment 2089 129 128=48:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block257:segment 2089 257 128=-12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block385:segment 2089 385 128=-56:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block513:segment 2089 513 128=-4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block641:segment 2089 641 128=40:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block769:segment 2089 769 128=28:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block897:segment 2089 897 128=12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1025:segment 2089 1025 20=0:=by decide +kernel
private theorem combine {b s n m:ℕ} {x y:ℤ} (h:segment b s n=x) (k:segment b (s+n) m=y):segment b s (n+m)=x+y:=by rw [segment_split,h,k]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 120000000 in
theorem value:twist 2089=288:=by
  have h:segment 2089 1 (2089/2)=144:=combine block1 (combine block129 (combine block257 (combine block385 (combine block513 (combine block641 (combine block769 (combine block897 (block1025))))))))
  rw [half_twist (by decide) (by decide),h] <;> decide
end Value2089
namespace Value2113
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1:segment 2113 1 128=92:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block129:segment 2113 129 128=0:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block257:segment 2113 257 128=8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block385:segment 2113 385 128=-4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block513:segment 2113 513 128=-24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block641:segment 2113 641 128=20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block769:segment 2113 769 128=-8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block897:segment 2113 897 128=-20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1025:segment 2113 1025 32=0:=by decide +kernel
private theorem combine {b s n m:ℕ} {x y:ℤ} (h:segment b s n=x) (k:segment b (s+n) m=y):segment b s (n+m)=x+y:=by rw [segment_split,h,k]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 120000000 in
theorem value:twist 2113=128:=by
  have h:segment 2113 1 (2113/2)=64:=combine block1 (combine block129 (combine block257 (combine block385 (combine block513 (combine block641 (combine block769 (combine block897 (block1025))))))))
  rw [half_twist (by decide) (by decide),h] <;> decide
end Value2113
namespace Value2137
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1:segment 2137 1 128=16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block129:segment 2137 129 128=60:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block257:segment 2137 257 128=-32:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block385:segment 2137 385 128=20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block513:segment 2137 513 128=56:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block641:segment 2137 641 128=-4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block769:segment 2137 769 128=12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block897:segment 2137 897 128=28:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1025:segment 2137 1025 44=-12:=by decide +kernel
private theorem combine {b s n m:ℕ} {x y:ℤ} (h:segment b s n=x) (k:segment b (s+n) m=y):segment b s (n+m)=x+y:=by rw [segment_split,h,k]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 120000000 in
theorem value:twist 2137=288:=by
  have h:segment 2137 1 (2137/2)=144:=combine block1 (combine block129 (combine block257 (combine block385 (combine block513 (combine block641 (combine block769 (combine block897 (block1025))))))))
  rw [half_twist (by decide) (by decide),h] <;> decide
end Value2137
namespace Value2153
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1:segment 2153 1 128=68:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block129:segment 2153 129 128=92:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block257:segment 2153 257 128=-20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block385:segment 2153 385 128=8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block513:segment 2153 513 128=-48:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block641:segment 2153 641 128=52:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block769:segment 2153 769 128=52:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block897:segment 2153 897 128=-68:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1025:segment 2153 1025 52=8:=by decide +kernel
private theorem combine {b s n m:ℕ} {x y:ℤ} (h:segment b s n=x) (k:segment b (s+n) m=y):segment b s (n+m)=x+y:=by rw [segment_split,h,k]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 120000000 in
theorem value:twist 2153=288:=by
  have h:segment 2153 1 (2153/2)=144:=combine block1 (combine block129 (combine block257 (combine block385 (combine block513 (combine block641 (combine block769 (combine block897 (block1025))))))))
  rw [half_twist (by decide) (by decide),h] <;> decide
end Value2153
namespace Value2161
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1:segment 2161 1 128=8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block129:segment 2161 129 128=36:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block257:segment 2161 257 128=-8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block385:segment 2161 385 128=-20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block513:segment 2161 513 128=20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block641:segment 2161 641 128=60:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block769:segment 2161 769 128=-12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block897:segment 2161 897 128=24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1025:segment 2161 1025 56=-44:=by decide +kernel
private theorem combine {b s n m:ℕ} {x y:ℤ} (h:segment b s n=x) (k:segment b (s+n) m=y):segment b s (n+m)=x+y:=by rw [segment_split,h,k]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 120000000 in
theorem value:twist 2161=128:=by
  have h:segment 2161 1 (2161/2)=64:=combine block1 (combine block129 (combine block257 (combine block385 (combine block513 (combine block641 (combine block769 (combine block897 (block1025))))))))
  rw [half_twist (by decide) (by decide),h] <;> decide
end Value2161
namespace Value2273
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1:segment 2273 1 128=4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block129:segment 2273 129 128=8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block257:segment 2273 257 128=8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block385:segment 2273 385 128=-36:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block513:segment 2273 513 128=28:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block641:segment 2273 641 128=44:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block769:segment 2273 769 128=-4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block897:segment 2273 897 128=36:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1025:segment 2273 1025 112=-24:=by decide +kernel
private theorem combine {b s n m:ℕ} {x y:ℤ} (h:segment b s n=x) (k:segment b (s+n) m=y):segment b s (n+m)=x+y:=by rw [segment_split,h,k]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 120000000 in
theorem value:twist 2273=128:=by
  have h:segment 2273 1 (2273/2)=64:=combine block1 (combine block129 (combine block257 (combine block385 (combine block513 (combine block641 (combine block769 (combine block897 (block1025))))))))
  rw [half_twist (by decide) (by decide),h] <;> decide
end Value2273
namespace Value2281
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1:segment 2281 1 128=44:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block129:segment 2281 129 128=-28:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block257:segment 2281 257 128=-24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block385:segment 2281 385 128=-4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block513:segment 2281 513 128=-24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block641:segment 2281 641 128=-4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block769:segment 2281 769 128=0:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block897:segment 2281 897 128=12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1025:segment 2281 1025 116=44:=by decide +kernel
private theorem combine {b s n m:ℕ} {x y:ℤ} (h:segment b s n=x) (k:segment b (s+n) m=y):segment b s (n+m)=x+y:=by rw [segment_split,h,k]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 120000000 in
theorem value:twist 2281=32:=by
  have h:segment 2281 1 (2281/2)=16:=combine block1 (combine block129 (combine block257 (combine block385 (combine block513 (combine block641 (combine block769 (combine block897 (block1025))))))))
  rw [half_twist (by decide) (by decide),h] <;> decide
end Value2281
namespace Value2297
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1:segment 2297 1 128=16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block129:segment 2297 129 128=52:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block257:segment 2297 257 128=56:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block385:segment 2297 385 128=-68:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block513:segment 2297 513 128=-8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block641:segment 2297 641 128=36:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block769:segment 2297 769 128=40:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block897:segment 2297 897 128=-8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1025:segment 2297 1025 124=-100:=by decide +kernel
private theorem combine {b s n m:ℕ} {x y:ℤ} (h:segment b s n=x) (k:segment b (s+n) m=y):segment b s (n+m)=x+y:=by rw [segment_split,h,k]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 120000000 in
theorem value:twist 2297=32:=by
  have h:segment 2297 1 (2297/2)=16:=combine block1 (combine block129 (combine block257 (combine block385 (combine block513 (combine block641 (combine block769 (combine block897 (block1025))))))))
  rw [half_twist (by decide) (by decide),h] <;> decide
end Value2297
namespace Value2377
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1:segment 2377 1 128=52:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block129:segment 2377 129 128=-44:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block257:segment 2377 257 128=40:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block385:segment 2377 385 128=-20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block513:segment 2377 513 128=-36:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block641:segment 2377 641 128=40:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block769:segment 2377 769 128=32:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block897:segment 2377 897 128=0:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1025:segment 2377 1025 128=40:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1153:segment 2377 1153 36=40:=by decide +kernel
private theorem combine {b s n m:ℕ} {x y:ℤ} (h:segment b s n=x) (k:segment b (s+n) m=y):segment b s (n+m)=x+y:=by rw [segment_split,h,k]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 120000000 in
theorem value:twist 2377=288:=by
  have h:segment 2377 1 (2377/2)=144:=combine block1 (combine block129 (combine block257 (combine block385 (combine block513 (combine block641 (combine block769 (combine block897 (combine block1025 (block1153)))))))))
  rw [half_twist (by decide) (by decide),h] <;> decide
end Value2377
namespace Value2393
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1:segment 2393 1 128=0:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block129:segment 2393 129 128=-12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block257:segment 2393 257 128=4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block385:segment 2393 385 128=-44:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block513:segment 2393 513 128=-8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block641:segment 2393 641 128=44:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block769:segment 2393 769 128=-8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block897:segment 2393 897 128=28:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1025:segment 2393 1025 128=16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1153:segment 2393 1153 44=-4:=by decide +kernel
private theorem combine {b s n m:ℕ} {x y:ℤ} (h:segment b s n=x) (k:segment b (s+n) m=y):segment b s (n+m)=x+y:=by rw [segment_split,h,k]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 120000000 in
theorem value:twist 2393=32:=by
  have h:segment 2393 1 (2393/2)=16:=combine block1 (combine block129 (combine block257 (combine block385 (combine block513 (combine block641 (combine block769 (combine block897 (combine block1025 (block1153)))))))))
  rw [half_twist (by decide) (by decide),h] <;> decide
end Value2393
namespace Value2441
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1:segment 2441 1 128=60:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block129:segment 2441 129 128=52:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block257:segment 2441 257 128=4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block385:segment 2441 385 128=40:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block513:segment 2441 513 128=12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block641:segment 2441 641 128=12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block769:segment 2441 769 128=12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block897:segment 2441 897 128=32:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1025:segment 2441 1025 128=-84:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1153:segment 2441 1153 68=4:=by decide +kernel
private theorem combine {b s n m:ℕ} {x y:ℤ} (h:segment b s n=x) (k:segment b (s+n) m=y):segment b s (n+m)=x+y:=by rw [segment_split,h,k]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 120000000 in
theorem value:twist 2441=288:=by
  have h:segment 2441 1 (2441/2)=144:=combine block1 (combine block129 (combine block257 (combine block385 (combine block513 (combine block641 (combine block769 (combine block897 (combine block1025 (block1153)))))))))
  rw [half_twist (by decide) (by decide),h] <;> decide
end Value2441
namespace Value2473
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1:segment 2473 1 128=48:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block129:segment 2473 129 128=44:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block257:segment 2473 257 128=40:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block385:segment 2473 385 128=-72:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block513:segment 2473 513 128=-64:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block641:segment 2473 641 128=-96:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block769:segment 2473 769 128=24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block897:segment 2473 897 128=24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1025:segment 2473 1025 128=40:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1153:segment 2473 1153 84=28:=by decide +kernel
private theorem combine {b s n m:ℕ} {x y:ℤ} (h:segment b s n=x) (k:segment b (s+n) m=y):segment b s (n+m)=x+y:=by rw [segment_split,h,k]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 120000000 in
theorem value:twist 2473=32:=by
  have h:segment 2473 1 (2473/2)=16:=combine block1 (combine block129 (combine block257 (combine block385 (combine block513 (combine block641 (combine block769 (combine block897 (combine block1025 (block1153)))))))))
  rw [half_twist (by decide) (by decide),h] <;> decide
end Value2473
namespace Value2521
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1:segment 2521 1 128=52:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block129:segment 2521 129 128=48:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block257:segment 2521 257 128=68:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block385:segment 2521 385 128=4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block513:segment 2521 513 128=-48:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block641:segment 2521 641 128=4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block769:segment 2521 769 128=-80:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block897:segment 2521 897 128=16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1025:segment 2521 1025 128=32:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1153:segment 2521 1153 108=48:=by decide +kernel
private theorem combine {b s n m:ℕ} {x y:ℤ} (h:segment b s n=x) (k:segment b (s+n) m=y):segment b s (n+m)=x+y:=by rw [segment_split,h,k]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 120000000 in
theorem value:twist 2521=288:=by
  have h:segment 2521 1 (2521/2)=144:=combine block1 (combine block129 (combine block257 (combine block385 (combine block513 (combine block641 (combine block769 (combine block897 (combine block1025 (block1153)))))))))
  rw [half_twist (by decide) (by decide),h] <;> decide
end Value2521
namespace Value2593
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1:segment 2593 1 128=40:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block129:segment 2593 129 128=8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block257:segment 2593 257 128=-12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block385:segment 2593 385 128=-36:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block513:segment 2593 513 128=-12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block641:segment 2593 641 128=-12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block769:segment 2593 769 128=32:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block897:segment 2593 897 128=-4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1025:segment 2593 1025 128=24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1153:segment 2593 1153 128=20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1281:segment 2593 1281 16=16:=by decide +kernel
private theorem combine {b s n m:ℕ} {x y:ℤ} (h:segment b s n=x) (k:segment b (s+n) m=y):segment b s (n+m)=x+y:=by rw [segment_split,h,k]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 120000000 in
theorem value:twist 2593=128:=by
  have h:segment 2593 1 (2593/2)=64:=combine block1 (combine block129 (combine block257 (combine block385 (combine block513 (combine block641 (combine block769 (combine block897 (combine block1025 (combine block1153 (block1281))))))))))
  rw [half_twist (by decide) (by decide),h] <;> decide
end Value2593
namespace Value2609
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1:segment 2609 1 128=12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block129:segment 2609 129 128=48:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block257:segment 2609 257 128=-8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block385:segment 2609 385 128=8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block513:segment 2609 513 128=-20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block641:segment 2609 641 128=-4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block769:segment 2609 769 128=8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block897:segment 2609 897 128=28:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1025:segment 2609 1025 128=0:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1153:segment 2609 1153 128=-16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1281:segment 2609 1281 24=8:=by decide +kernel
private theorem combine {b s n m:ℕ} {x y:ℤ} (h:segment b s n=x) (k:segment b (s+n) m=y):segment b s (n+m)=x+y:=by rw [segment_split,h,k]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 120000000 in
theorem value:twist 2609=128:=by
  have h:segment 2609 1 (2609/2)=64:=combine block1 (combine block129 (combine block257 (combine block385 (combine block513 (combine block641 (combine block769 (combine block897 (combine block1025 (combine block1153 (block1281))))))))))
  rw [half_twist (by decide) (by decide),h] <;> decide
end Value2609
namespace Value2617
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1:segment 2617 1 128=36:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block129:segment 2617 129 128=12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block257:segment 2617 257 128=-32:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block385:segment 2617 385 128=-20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block513:segment 2617 513 128=-56:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block641:segment 2617 641 128=-24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block769:segment 2617 769 128=12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block897:segment 2617 897 128=48:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1025:segment 2617 1025 128=24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1153:segment 2617 1153 128=16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1281:segment 2617 1281 28=0:=by decide +kernel
private theorem combine {b s n m:ℕ} {x y:ℤ} (h:segment b s n=x) (k:segment b (s+n) m=y):segment b s (n+m)=x+y:=by rw [segment_split,h,k]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 120000000 in
theorem value:twist 2617=32:=by
  have h:segment 2617 1 (2617/2)=16:=combine block1 (combine block129 (combine block257 (combine block385 (combine block513 (combine block641 (combine block769 (combine block897 (combine block1025 (combine block1153 (block1281))))))))))
  rw [half_twist (by decide) (by decide),h] <;> decide
end Value2617
namespace Value2633
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1:segment 2633 1 128=-8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block129:segment 2633 129 128=8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block257:segment 2633 257 128=32:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block385:segment 2633 385 128=-16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block513:segment 2633 513 128=-4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block641:segment 2633 641 128=24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block769:segment 2633 769 128=16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block897:segment 2633 897 128=24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1025:segment 2633 1025 128=0:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1153:segment 2633 1153 128=-44:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1281:segment 2633 1281 36=-16:=by decide +kernel
private theorem combine {b s n m:ℕ} {x y:ℤ} (h:segment b s n=x) (k:segment b (s+n) m=y):segment b s (n+m)=x+y:=by rw [segment_split,h,k]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 120000000 in
theorem value:twist 2633=32:=by
  have h:segment 2633 1 (2633/2)=16:=combine block1 (combine block129 (combine block257 (combine block385 (combine block513 (combine block641 (combine block769 (combine block897 (combine block1025 (combine block1153 (block1281))))))))))
  rw [half_twist (by decide) (by decide),h] <;> decide
end Value2633
namespace Value2689
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1:segment 2689 1 128=24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block129:segment 2689 129 128=-36:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block257:segment 2689 257 128=12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block385:segment 2689 385 128=8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block513:segment 2689 513 128=12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block641:segment 2689 641 128=52:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block769:segment 2689 769 128=32:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block897:segment 2689 897 128=-28:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1025:segment 2689 1025 128=-36:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1153:segment 2689 1153 128=72:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1281:segment 2689 1281 64=-48:=by decide +kernel
private theorem combine {b s n m:ℕ} {x y:ℤ} (h:segment b s n=x) (k:segment b (s+n) m=y):segment b s (n+m)=x+y:=by rw [segment_split,h,k]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 120000000 in
theorem value:twist 2689=128:=by
  have h:segment 2689 1 (2689/2)=64:=combine block1 (combine block129 (combine block257 (combine block385 (combine block513 (combine block641 (combine block769 (combine block897 (combine block1025 (combine block1153 (block1281))))))))))
  rw [half_twist (by decide) (by decide),h] <;> decide
end Value2689
namespace Value2713
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1:segment 2713 1 128=36:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block129:segment 2713 129 128=4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block257:segment 2713 257 128=24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block385:segment 2713 385 128=-24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block513:segment 2713 513 128=-4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block641:segment 2713 641 128=-32:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block769:segment 2713 769 128=-36:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block897:segment 2713 897 128=-8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1025:segment 2713 1025 128=32:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1153:segment 2713 1153 128=4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1281:segment 2713 1281 76=20:=by decide +kernel
private theorem combine {b s n m:ℕ} {x y:ℤ} (h:segment b s n=x) (k:segment b (s+n) m=y):segment b s (n+m)=x+y:=by rw [segment_split,h,k]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 120000000 in
theorem value:twist 2713=32:=by
  have h:segment 2713 1 (2713/2)=16:=combine block1 (combine block129 (combine block257 (combine block385 (combine block513 (combine block641 (combine block769 (combine block897 (combine block1025 (combine block1153 (block1281))))))))))
  rw [half_twist (by decide) (by decide),h] <;> decide
end Value2713
namespace Value2729
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1:segment 2729 1 128=32:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block129:segment 2729 129 128=16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block257:segment 2729 257 128=-12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block385:segment 2729 385 128=-52:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block513:segment 2729 513 128=20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block641:segment 2729 641 128=-36:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block769:segment 2729 769 128=16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block897:segment 2729 897 128=28:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1025:segment 2729 1025 128=40:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1153:segment 2729 1153 128=0:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1281:segment 2729 1281 84=-36:=by decide +kernel
private theorem combine {b s n m:ℕ} {x y:ℤ} (h:segment b s n=x) (k:segment b (s+n) m=y):segment b s (n+m)=x+y:=by rw [segment_split,h,k]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 120000000 in
theorem value:twist 2729=32:=by
  have h:segment 2729 1 (2729/2)=16:=combine block1 (combine block129 (combine block257 (combine block385 (combine block513 (combine block641 (combine block769 (combine block897 (combine block1025 (combine block1153 (block1281))))))))))
  rw [half_twist (by decide) (by decide),h] <;> decide
end Value2729
namespace Value2777
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1:segment 2777 1 128=-4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block129:segment 2777 129 128=48:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block257:segment 2777 257 128=24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block385:segment 2777 385 128=-16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block513:segment 2777 513 128=-4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block641:segment 2777 641 128=24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block769:segment 2777 769 128=76:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block897:segment 2777 897 128=24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1025:segment 2777 1025 128=4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1153:segment 2777 1153 128=-20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1281:segment 2777 1281 108=-12:=by decide +kernel
private theorem combine {b s n m:ℕ} {x y:ℤ} (h:segment b s n=x) (k:segment b (s+n) m=y):segment b s (n+m)=x+y:=by rw [segment_split,h,k]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 120000000 in
theorem value:twist 2777=288:=by
  have h:segment 2777 1 (2777/2)=144:=combine block1 (combine block129 (combine block257 (combine block385 (combine block513 (combine block641 (combine block769 (combine block897 (combine block1025 (combine block1153 (block1281))))))))))
  rw [half_twist (by decide) (by decide),h] <;> decide
end Value2777
namespace Value2857
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1:segment 2857 1 128=60:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block129:segment 2857 129 128=32:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block257:segment 2857 257 128=-24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block385:segment 2857 385 128=-20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block513:segment 2857 513 128=-20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block641:segment 2857 641 128=-4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block769:segment 2857 769 128=-12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block897:segment 2857 897 128=-12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1025:segment 2857 1025 128=44:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1153:segment 2857 1153 128=8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1281:segment 2857 1281 128=-28:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1409:segment 2857 1409 20=-8:=by decide +kernel
private theorem combine {b s n m:ℕ} {x y:ℤ} (h:segment b s n=x) (k:segment b (s+n) m=y):segment b s (n+m)=x+y:=by rw [segment_split,h,k]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 120000000 in
theorem value:twist 2857=32:=by
  have h:segment 2857 1 (2857/2)=16:=combine block1 (combine block129 (combine block257 (combine block385 (combine block513 (combine block641 (combine block769 (combine block897 (combine block1025 (combine block1153 (combine block1281 (block1409)))))))))))
  rw [half_twist (by decide) (by decide),h] <;> decide
end Value2857
namespace Value2953
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1:segment 2953 1 128=20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block129:segment 2953 129 128=-28:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block257:segment 2953 257 128=28:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block385:segment 2953 385 128=-8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block513:segment 2953 513 128=-40:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block641:segment 2953 641 128=0:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block769:segment 2953 769 128=56:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block897:segment 2953 897 128=4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1025:segment 2953 1025 128=24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1153:segment 2953 1153 128=68:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1281:segment 2953 1281 128=32:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1409:segment 2953 1409 68=-12:=by decide +kernel
private theorem combine {b s n m:ℕ} {x y:ℤ} (h:segment b s n=x) (k:segment b (s+n) m=y):segment b s (n+m)=x+y:=by rw [segment_split,h,k]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 120000000 in
theorem value:twist 2953=288:=by
  have h:segment 2953 1 (2953/2)=144:=combine block1 (combine block129 (combine block257 (combine block385 (combine block513 (combine block641 (combine block769 (combine block897 (combine block1025 (combine block1153 (combine block1281 (block1409)))))))))))
  rw [half_twist (by decide) (by decide),h] <;> decide
end Value2953
namespace Value2969
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1:segment 2969 1 128=56:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block129:segment 2969 129 128=0:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block257:segment 2969 257 128=20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block385:segment 2969 385 128=-20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block513:segment 2969 513 128=0:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block641:segment 2969 641 128=-28:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block769:segment 2969 769 128=-12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block897:segment 2969 897 128=12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1025:segment 2969 1025 128=0:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1153:segment 2969 1153 128=-12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1281:segment 2969 1281 128=-4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1409:segment 2969 1409 76=4:=by decide +kernel
private theorem combine {b s n m:ℕ} {x y:ℤ} (h:segment b s n=x) (k:segment b (s+n) m=y):segment b s (n+m)=x+y:=by rw [segment_split,h,k]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 120000000 in
theorem value:twist 2969=32:=by
  have h:segment 2969 1 (2969/2)=16:=combine block1 (combine block129 (combine block257 (combine block385 (combine block513 (combine block641 (combine block769 (combine block897 (combine block1025 (combine block1153 (combine block1281 (block1409)))))))))))
  rw [half_twist (by decide) (by decide),h] <;> decide
end Value2969
namespace Value3001
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1:segment 3001 1 128=60:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block129:segment 3001 129 128=56:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block257:segment 3001 257 128=48:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block385:segment 3001 385 128=72:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block513:segment 3001 513 128=4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block641:segment 3001 641 128=-4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block769:segment 3001 769 128=56:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block897:segment 3001 897 128=64:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1025:segment 3001 1025 128=36:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1153:segment 3001 1153 128=-20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1281:segment 3001 1281 128=44:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1409:segment 3001 1409 92=-16:=by decide +kernel
private theorem combine {b s n m:ℕ} {x y:ℤ} (h:segment b s n=x) (k:segment b (s+n) m=y):segment b s (n+m)=x+y:=by rw [segment_split,h,k]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 120000000 in
theorem value:twist 3001=800:=by
  have h:segment 3001 1 (3001/2)=400:=combine block1 (combine block129 (combine block257 (combine block385 (combine block513 (combine block641 (combine block769 (combine block897 (combine block1025 (combine block1153 (combine block1281 (block1409)))))))))))
  rw [half_twist (by decide) (by decide),h] <;> decide
end Value3001
namespace Value3041
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1:segment 3041 1 128=0:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block129:segment 3041 129 128=36:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block257:segment 3041 257 128=28:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block385:segment 3041 385 128=-8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block513:segment 3041 513 128=-28:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block641:segment 3041 641 128=60:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block769:segment 3041 769 128=-8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block897:segment 3041 897 128=-20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1025:segment 3041 1025 128=48:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1153:segment 3041 1153 128=-16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1281:segment 3041 1281 128=4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1409:segment 3041 1409 112=-32:=by decide +kernel
private theorem combine {b s n m:ℕ} {x y:ℤ} (h:segment b s n=x) (k:segment b (s+n) m=y):segment b s (n+m)=x+y:=by rw [segment_split,h,k]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 120000000 in
theorem value:twist 3041=128:=by
  have h:segment 3041 1 (3041/2)=64:=combine block1 (combine block129 (combine block257 (combine block385 (combine block513 (combine block641 (combine block769 (combine block897 (combine block1025 (combine block1153 (combine block1281 (block1409)))))))))))
  rw [half_twist (by decide) (by decide),h] <;> decide
end Value3041
namespace Value3049
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1:segment 3049 1 128=-4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block129:segment 3049 129 128=-12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block257:segment 3049 257 128=48:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block385:segment 3049 385 128=20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block513:segment 3049 513 128=-8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block641:segment 3049 641 128=-4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block769:segment 3049 769 128=-52:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block897:segment 3049 897 128=52:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1025:segment 3049 1025 128=8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1153:segment 3049 1153 128=16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1281:segment 3049 1281 128=112:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1409:segment 3049 1409 116=-32:=by decide +kernel
private theorem combine {b s n m:ℕ} {x y:ℤ} (h:segment b s n=x) (k:segment b (s+n) m=y):segment b s (n+m)=x+y:=by rw [segment_split,h,k]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 120000000 in
theorem value:twist 3049=288:=by
  have h:segment 3049 1 (3049/2)=144:=combine block1 (combine block129 (combine block257 (combine block385 (combine block513 (combine block641 (combine block769 (combine block897 (combine block1025 (combine block1153 (combine block1281 (block1409)))))))))))
  rw [half_twist (by decide) (by decide),h] <;> decide
end Value3049
namespace Value3089
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1:segment 3089 1 128=4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block129:segment 3089 129 128=24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block257:segment 3089 257 128=16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block385:segment 3089 385 128=8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block513:segment 3089 513 128=32:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block641:segment 3089 641 128=-52:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block769:segment 3089 769 128=-16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block897:segment 3089 897 128=40:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1025:segment 3089 1025 128=48:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1153:segment 3089 1153 128=8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1281:segment 3089 1281 128=-60:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1409:segment 3089 1409 128=24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1537:segment 3089 1537 8=-12:=by decide +kernel
private theorem combine {b s n m:ℕ} {x y:ℤ} (h:segment b s n=x) (k:segment b (s+n) m=y):segment b s (n+m)=x+y:=by rw [segment_split,h,k]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 120000000 in
theorem value:twist 3089=128:=by
  have h:segment 3089 1 (3089/2)=64:=combine block1 (combine block129 (combine block257 (combine block385 (combine block513 (combine block641 (combine block769 (combine block897 (combine block1025 (combine block1153 (combine block1281 (combine block1409 (block1537))))))))))))
  rw [half_twist (by decide) (by decide),h] <;> decide
end Value3089
namespace Value3169
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1:segment 3169 1 128=40:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block129:segment 3169 129 128=-20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block257:segment 3169 257 128=16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block385:segment 3169 385 128=24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block513:segment 3169 513 128=8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block641:segment 3169 641 128=4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block769:segment 3169 769 128=4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block897:segment 3169 897 128=24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1025:segment 3169 1025 128=-20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1153:segment 3169 1153 128=-12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1281:segment 3169 1281 128=-4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1409:segment 3169 1409 128=-8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1537:segment 3169 1537 48=8:=by decide +kernel
private theorem combine {b s n m:ℕ} {x y:ℤ} (h:segment b s n=x) (k:segment b (s+n) m=y):segment b s (n+m)=x+y:=by rw [segment_split,h,k]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 120000000 in
theorem value:twist 3169=128:=by
  have h:segment 3169 1 (3169/2)=64:=combine block1 (combine block129 (combine block257 (combine block385 (combine block513 (combine block641 (combine block769 (combine block897 (combine block1025 (combine block1153 (combine block1281 (combine block1409 (block1537))))))))))))
  rw [half_twist (by decide) (by decide),h] <;> decide
end Value3169
namespace Value3209
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1:segment 3209 1 128=24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block129:segment 3209 129 128=20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block257:segment 3209 257 128=-4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block385:segment 3209 385 128=-8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block513:segment 3209 513 128=28:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block641:segment 3209 641 128=-4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block769:segment 3209 769 128=-8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block897:segment 3209 897 128=-12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1025:segment 3209 1025 128=28:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1153:segment 3209 1153 128=-24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1281:segment 3209 1281 128=-16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1409:segment 3209 1409 128=-20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1537:segment 3209 1537 68=12:=by decide +kernel
private theorem combine {b s n m:ℕ} {x y:ℤ} (h:segment b s n=x) (k:segment b (s+n) m=y):segment b s (n+m)=x+y:=by rw [segment_split,h,k]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 120000000 in
theorem value:twist 3209=32:=by
  have h:segment 3209 1 (3209/2)=16:=combine block1 (combine block129 (combine block257 (combine block385 (combine block513 (combine block641 (combine block769 (combine block897 (combine block1025 (combine block1153 (combine block1281 (combine block1409 (block1537))))))))))))
  rw [half_twist (by decide) (by decide),h] <;> decide
end Value3209
namespace Value3217
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1:segment 3217 1 128=24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block129:segment 3217 129 128=16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block257:segment 3217 257 128=-12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block385:segment 3217 385 128=28:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block513:segment 3217 513 128=-12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block641:segment 3217 641 128=-4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block769:segment 3217 769 128=32:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block897:segment 3217 897 128=-12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1025:segment 3217 1025 128=-28:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1153:segment 3217 1153 128=12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1281:segment 3217 1281 128=-16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1409:segment 3217 1409 128=40:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1537:segment 3217 1537 72=-4:=by decide +kernel
private theorem combine {b s n m:ℕ} {x y:ℤ} (h:segment b s n=x) (k:segment b (s+n) m=y):segment b s (n+m)=x+y:=by rw [segment_split,h,k]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 120000000 in
theorem value:twist 3217=128:=by
  have h:segment 3217 1 (3217/2)=64:=combine block1 (combine block129 (combine block257 (combine block385 (combine block513 (combine block641 (combine block769 (combine block897 (combine block1025 (combine block1153 (combine block1281 (combine block1409 (block1537))))))))))))
  rw [half_twist (by decide) (by decide),h] <;> decide
end Value3217
namespace Value3257
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1:segment 3257 1 128=4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block129:segment 3257 129 128=-4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block257:segment 3257 257 128=40:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block385:segment 3257 385 128=28:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block513:segment 3257 513 128=-80:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block641:segment 3257 641 128=0:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block769:segment 3257 769 128=8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block897:segment 3257 897 128=36:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1025:segment 3257 1025 128=-8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1153:segment 3257 1153 128=16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1281:segment 3257 1281 128=24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1409:segment 3257 1409 128=-36:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1537:segment 3257 1537 92=-12:=by decide +kernel
private theorem combine {b s n m:ℕ} {x y:ℤ} (h:segment b s n=x) (k:segment b (s+n) m=y):segment b s (n+m)=x+y:=by rw [segment_split,h,k]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 120000000 in
theorem value:twist 3257=32:=by
  have h:segment 3257 1 (3257/2)=16:=combine block1 (combine block129 (combine block257 (combine block385 (combine block513 (combine block641 (combine block769 (combine block897 (combine block1025 (combine block1153 (combine block1281 (combine block1409 (block1537))))))))))))
  rw [half_twist (by decide) (by decide),h] <;> decide
end Value3257
namespace Value3313
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1:segment 3313 1 128=56:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block129:segment 3313 129 128=8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block257:segment 3313 257 128=-36:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block385:segment 3313 385 128=-8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block513:segment 3313 513 128=12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block641:segment 3313 641 128=12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block769:segment 3313 769 128=0:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block897:segment 3313 897 128=-48:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1025:segment 3313 1025 128=0:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1153:segment 3313 1153 128=-8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1281:segment 3313 1281 128=88:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1409:segment 3313 1409 128=40:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1537:segment 3313 1537 120=-52:=by decide +kernel
private theorem combine {b s n m:ℕ} {x y:ℤ} (h:segment b s n=x) (k:segment b (s+n) m=y):segment b s (n+m)=x+y:=by rw [segment_split,h,k]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 120000000 in
theorem value:twist 3313=128:=by
  have h:segment 3313 1 (3313/2)=64:=combine block1 (combine block129 (combine block257 (combine block385 (combine block513 (combine block641 (combine block769 (combine block897 (combine block1025 (combine block1153 (combine block1281 (combine block1409 (block1537))))))))))))
  rw [half_twist (by decide) (by decide),h] <;> decide
end Value3313
namespace Value3361
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1:segment 3361 1 128=16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block129:segment 3361 129 128=8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block257:segment 3361 257 128=52:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block385:segment 3361 385 128=44:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block513:segment 3361 513 128=-24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block641:segment 3361 641 128=-20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block769:segment 3361 769 128=84:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block897:segment 3361 897 128=-24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1025:segment 3361 1025 128=-44:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1153:segment 3361 1153 128=24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1281:segment 3361 1281 128=-12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1409:segment 3361 1409 128=-28:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1537:segment 3361 1537 128=-20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1665:segment 3361 1665 16=8:=by decide +kernel
private theorem combine {b s n m:ℕ} {x y:ℤ} (h:segment b s n=x) (k:segment b (s+n) m=y):segment b s (n+m)=x+y:=by rw [segment_split,h,k]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 120000000 in
theorem value:twist 3361=128:=by
  have h:segment 3361 1 (3361/2)=64:=combine block1 (combine block129 (combine block257 (combine block385 (combine block513 (combine block641 (combine block769 (combine block897 (combine block1025 (combine block1153 (combine block1281 (combine block1409 (combine block1537 (block1665)))))))))))))
  rw [half_twist (by decide) (by decide),h] <;> decide
end Value3361
namespace Value3433
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1:segment 3433 1 128=28:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block129:segment 3433 129 128=8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block257:segment 3433 257 128=0:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block385:segment 3433 385 128=-28:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block513:segment 3433 513 128=24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block641:segment 3433 641 128=-60:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block769:segment 3433 769 128=-32:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block897:segment 3433 897 128=0:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1025:segment 3433 1025 128=-28:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1153:segment 3433 1153 128=40:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1281:segment 3433 1281 128=32:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1409:segment 3433 1409 128=64:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1537:segment 3433 1537 128=4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1665:segment 3433 1665 52=-36:=by decide +kernel
private theorem combine {b s n m:ℕ} {x y:ℤ} (h:segment b s n=x) (k:segment b (s+n) m=y):segment b s (n+m)=x+y:=by rw [segment_split,h,k]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 120000000 in
theorem value:twist 3433=32:=by
  have h:segment 3433 1 (3433/2)=16:=combine block1 (combine block129 (combine block257 (combine block385 (combine block513 (combine block641 (combine block769 (combine block897 (combine block1025 (combine block1153 (combine block1281 (combine block1409 (combine block1537 (block1665)))))))))))))
  rw [half_twist (by decide) (by decide),h] <;> decide
end Value3433
namespace Value3449
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1:segment 3449 1 128=24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block129:segment 3449 129 128=20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block257:segment 3449 257 128=28:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block385:segment 3449 385 128=0:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block513:segment 3449 513 128=-20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block641:segment 3449 641 128=32:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block769:segment 3449 769 128=-56:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block897:segment 3449 897 128=-40:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1025:segment 3449 1025 128=68:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1153:segment 3449 1153 128=16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1281:segment 3449 1281 128=-24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1409:segment 3449 1409 128=16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1537:segment 3449 1537 128=-36:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1665:segment 3449 1665 60=-12:=by decide +kernel
private theorem combine {b s n m:ℕ} {x y:ℤ} (h:segment b s n=x) (k:segment b (s+n) m=y):segment b s (n+m)=x+y:=by rw [segment_split,h,k]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 120000000 in
theorem value:twist 3449=32:=by
  have h:segment 3449 1 (3449/2)=16:=combine block1 (combine block129 (combine block257 (combine block385 (combine block513 (combine block641 (combine block769 (combine block897 (combine block1025 (combine block1153 (combine block1281 (combine block1409 (combine block1537 (block1665)))))))))))))
  rw [half_twist (by decide) (by decide),h] <;> decide
end Value3449
namespace Value3529
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1:segment 3529 1 128=96:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block129:segment 3529 129 128=-12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block257:segment 3529 257 128=-8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block385:segment 3529 385 128=60:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block513:segment 3529 513 128=-16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block641:segment 3529 641 128=4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block769:segment 3529 769 128=-24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block897:segment 3529 897 128=-32:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1025:segment 3529 1025 128=96:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1153:segment 3529 1153 128=-88:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1281:segment 3529 1281 128=-24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1409:segment 3529 1409 128=-36:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1537:segment 3529 1537 128=20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1665:segment 3529 1665 100=-20:=by decide +kernel
private theorem combine {b s n m:ℕ} {x y:ℤ} (h:segment b s n=x) (k:segment b (s+n) m=y):segment b s (n+m)=x+y:=by rw [segment_split,h,k]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 120000000 in
theorem value:twist 3529=32:=by
  have h:segment 3529 1 (3529/2)=16:=combine block1 (combine block129 (combine block257 (combine block385 (combine block513 (combine block641 (combine block769 (combine block897 (combine block1025 (combine block1153 (combine block1281 (combine block1409 (combine block1537 (block1665)))))))))))))
  rw [half_twist (by decide) (by decide),h] <;> decide
end Value3529
namespace Value3593
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1:segment 3593 1 128=24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block129:segment 3593 129 128=8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block257:segment 3593 257 128=12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block385:segment 3593 385 128=64:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block513:segment 3593 513 128=-80:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block641:segment 3593 641 128=-60:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block769:segment 3593 769 128=36:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block897:segment 3593 897 128=-32:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1025:segment 3593 1025 128=80:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1153:segment 3593 1153 128=36:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1281:segment 3593 1281 128=16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1409:segment 3593 1409 128=-16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1537:segment 3593 1537 128=-72:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1665:segment 3593 1665 128=-8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1793:segment 3593 1793 4=8:=by decide +kernel
private theorem combine {b s n m:ℕ} {x y:ℤ} (h:segment b s n=x) (k:segment b (s+n) m=y):segment b s (n+m)=x+y:=by rw [segment_split,h,k]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 120000000 in
theorem value:twist 3593=32:=by
  have h:segment 3593 1 (3593/2)=16:=combine block1 (combine block129 (combine block257 (combine block385 (combine block513 (combine block641 (combine block769 (combine block897 (combine block1025 (combine block1153 (combine block1281 (combine block1409 (combine block1537 (combine block1665 (block1793))))))))))))))
  rw [half_twist (by decide) (by decide),h] <;> decide
end Value3593
namespace Value3617
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1:segment 3617 1 128=44:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block129:segment 3617 129 128=44:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block257:segment 3617 257 128=-64:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block385:segment 3617 385 128=-20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block513:segment 3617 513 128=-12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block641:segment 3617 641 128=-40:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block769:segment 3617 769 128=12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block897:segment 3617 897 128=52:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1025:segment 3617 1025 128=80:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1153:segment 3617 1153 128=16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1281:segment 3617 1281 128=-28:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1409:segment 3617 1409 128=-4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1537:segment 3617 1537 128=-20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1665:segment 3617 1665 128=28:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1793:segment 3617 1793 16=-24:=by decide +kernel
private theorem combine {b s n m:ℕ} {x y:ℤ} (h:segment b s n=x) (k:segment b (s+n) m=y):segment b s (n+m)=x+y:=by rw [segment_split,h,k]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 120000000 in
theorem value:twist 3617=128:=by
  have h:segment 3617 1 (3617/2)=64:=combine block1 (combine block129 (combine block257 (combine block385 (combine block513 (combine block641 (combine block769 (combine block897 (combine block1025 (combine block1153 (combine block1281 (combine block1409 (combine block1537 (combine block1665 (block1793))))))))))))))
  rw [half_twist (by decide) (by decide),h] <;> decide
end Value3617
namespace Value3673
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1:segment 3673 1 128=16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block129:segment 3673 129 128=52:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block257:segment 3673 257 128=-20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block385:segment 3673 385 128=-44:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block513:segment 3673 513 128=12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block641:segment 3673 641 128=4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block769:segment 3673 769 128=-12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block897:segment 3673 897 128=-8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1025:segment 3673 1025 128=12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1153:segment 3673 1153 128=-92:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1281:segment 3673 1281 128=32:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1409:segment 3673 1409 128=-16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1537:segment 3673 1537 128=56:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1665:segment 3673 1665 128=32:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1793:segment 3673 1793 44=-8:=by decide +kernel
private theorem combine {b s n m:ℕ} {x y:ℤ} (h:segment b s n=x) (k:segment b (s+n) m=y):segment b s (n+m)=x+y:=by rw [segment_split,h,k]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 120000000 in
theorem value:twist 3673=32:=by
  have h:segment 3673 1 (3673/2)=16:=combine block1 (combine block129 (combine block257 (combine block385 (combine block513 (combine block641 (combine block769 (combine block897 (combine block1025 (combine block1153 (combine block1281 (combine block1409 (combine block1537 (combine block1665 (block1793))))))))))))))
  rw [half_twist (by decide) (by decide),h] <;> decide
end Value3673
namespace Value3761
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1:segment 3761 1 128=88:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block129:segment 3761 129 128=60:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block257:segment 3761 257 128=-4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block385:segment 3761 385 128=-28:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block513:segment 3761 513 128=36:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block641:segment 3761 641 128=40:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block769:segment 3761 769 128=24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block897:segment 3761 897 128=-16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1025:segment 3761 1025 128=-60:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1153:segment 3761 1153 128=40:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1281:segment 3761 1281 128=-8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1409:segment 3761 1409 128=-64:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1537:segment 3761 1537 128=8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1665:segment 3761 1665 128=-16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1793:segment 3761 1793 88=-36:=by decide +kernel
private theorem combine {b s n m:ℕ} {x y:ℤ} (h:segment b s n=x) (k:segment b (s+n) m=y):segment b s (n+m)=x+y:=by rw [segment_split,h,k]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 120000000 in
theorem value:twist 3761=128:=by
  have h:segment 3761 1 (3761/2)=64:=combine block1 (combine block129 (combine block257 (combine block385 (combine block513 (combine block641 (combine block769 (combine block897 (combine block1025 (combine block1153 (combine block1281 (combine block1409 (combine block1537 (combine block1665 (block1793))))))))))))))
  rw [half_twist (by decide) (by decide),h] <;> decide
end Value3761
namespace Value3769
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1:segment 3769 1 128=12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block129:segment 3769 129 128=76:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block257:segment 3769 257 128=52:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block385:segment 3769 385 128=-72:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block513:segment 3769 513 128=52:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block641:segment 3769 641 128=-20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block769:segment 3769 769 128=-40:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block897:segment 3769 897 128=-16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1025:segment 3769 1025 128=16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1153:segment 3769 1153 128=-40:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1281:segment 3769 1281 128=40:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1409:segment 3769 1409 128=-4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1537:segment 3769 1537 128=24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1665:segment 3769 1665 128=12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1793:segment 3769 1793 92=-76:=by decide +kernel
private theorem combine {b s n m:ℕ} {x y:ℤ} (h:segment b s n=x) (k:segment b (s+n) m=y):segment b s (n+m)=x+y:=by rw [segment_split,h,k]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 120000000 in
theorem value:twist 3769=32:=by
  have h:segment 3769 1 (3769/2)=16:=combine block1 (combine block129 (combine block257 (combine block385 (combine block513 (combine block641 (combine block769 (combine block897 (combine block1025 (combine block1153 (combine block1281 (combine block1409 (combine block1537 (combine block1665 (block1793))))))))))))))
  rw [half_twist (by decide) (by decide),h] <;> decide
end Value3769
namespace Value3793
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1:segment 3793 1 128=36:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block129:segment 3793 129 128=-56:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block257:segment 3793 257 128=20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block385:segment 3793 385 128=16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block513:segment 3793 513 128=16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block641:segment 3793 641 128=-12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block769:segment 3793 769 128=-44:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block897:segment 3793 897 128=48:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1025:segment 3793 1025 128=20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1153:segment 3793 1153 128=16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1281:segment 3793 1281 128=60:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1409:segment 3793 1409 128=-36:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1537:segment 3793 1537 128=4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1665:segment 3793 1665 128=-32:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1793:segment 3793 1793 104=8:=by decide +kernel
private theorem combine {b s n m:ℕ} {x y:ℤ} (h:segment b s n=x) (k:segment b (s+n) m=y):segment b s (n+m)=x+y:=by rw [segment_split,h,k]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 120000000 in
theorem value:twist 3793=128:=by
  have h:segment 3793 1 (3793/2)=64:=combine block1 (combine block129 (combine block257 (combine block385 (combine block513 (combine block641 (combine block769 (combine block897 (combine block1025 (combine block1153 (combine block1281 (combine block1409 (combine block1537 (combine block1665 (block1793))))))))))))))
  rw [half_twist (by decide) (by decide),h] <;> decide
end Value3793
namespace Value3833
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1:segment 3833 1 128=0:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block129:segment 3833 129 128=60:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block257:segment 3833 257 128=36:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block385:segment 3833 385 128=60:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block513:segment 3833 513 128=0:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block641:segment 3833 641 128=-36:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block769:segment 3833 769 128=-56:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block897:segment 3833 897 128=24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1025:segment 3833 1025 128=-12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1153:segment 3833 1153 128=20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1281:segment 3833 1281 128=16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1409:segment 3833 1409 128=68:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1537:segment 3833 1537 128=0:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1665:segment 3833 1665 128=-44:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1793:segment 3833 1793 124=8:=by decide +kernel
private theorem combine {b s n m:ℕ} {x y:ℤ} (h:segment b s n=x) (k:segment b (s+n) m=y):segment b s (n+m)=x+y:=by rw [segment_split,h,k]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 120000000 in
theorem value:twist 3833=288:=by
  have h:segment 3833 1 (3833/2)=144:=combine block1 (combine block129 (combine block257 (combine block385 (combine block513 (combine block641 (combine block769 (combine block897 (combine block1025 (combine block1153 (combine block1281 (combine block1409 (combine block1537 (combine block1665 (block1793))))))))))))))
  rw [half_twist (by decide) (by decide),h] <;> decide
end Value3833
namespace Value3881
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1:segment 3881 1 128=16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block129:segment 3881 129 128=64:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block257:segment 3881 257 128=-28:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block385:segment 3881 385 128=28:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block513:segment 3881 513 128=4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block641:segment 3881 641 128=-32:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block769:segment 3881 769 128=4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block897:segment 3881 897 128=0:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1025:segment 3881 1025 128=48:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1153:segment 3881 1153 128=28:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1281:segment 3881 1281 128=24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1409:segment 3881 1409 128=0:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1537:segment 3881 1537 128=32:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1665:segment 3881 1665 128=-4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1793:segment 3881 1793 128=-56:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1921:segment 3881 1921 20=16:=by decide +kernel
private theorem combine {b s n m:ℕ} {x y:ℤ} (h:segment b s n=x) (k:segment b (s+n) m=y):segment b s (n+m)=x+y:=by rw [segment_split,h,k]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 120000000 in
theorem value:twist 3881=288:=by
  have h:segment 3881 1 (3881/2)=144:=combine block1 (combine block129 (combine block257 (combine block385 (combine block513 (combine block641 (combine block769 (combine block897 (combine block1025 (combine block1153 (combine block1281 (combine block1409 (combine block1537 (combine block1665 (combine block1793 (block1921)))))))))))))))
  rw [half_twist (by decide) (by decide),h] <;> decide
end Value3881
namespace Value3889
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1:segment 3889 1 128=108:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block129:segment 3889 129 128=20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block257:segment 3889 257 128=-52:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block385:segment 3889 385 128=0:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block513:segment 3889 513 128=-12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block641:segment 3889 641 128=64:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block769:segment 3889 769 128=-92:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block897:segment 3889 897 128=56:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1025:segment 3889 1025 128=0:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1153:segment 3889 1153 128=32:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1281:segment 3889 1281 128=44:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1409:segment 3889 1409 128=84:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1537:segment 3889 1537 128=16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1665:segment 3889 1665 128=-64:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1793:segment 3889 1793 128=100:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1921:segment 3889 1921 24=-48:=by decide +kernel
private theorem combine {b s n m:ℕ} {x y:ℤ} (h:segment b s n=x) (k:segment b (s+n) m=y):segment b s (n+m)=x+y:=by rw [segment_split,h,k]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 120000000 in
theorem value:twist 3889=512:=by
  have h:segment 3889 1 (3889/2)=256:=combine block1 (combine block129 (combine block257 (combine block385 (combine block513 (combine block641 (combine block769 (combine block897 (combine block1025 (combine block1153 (combine block1281 (combine block1409 (combine block1537 (combine block1665 (combine block1793 (block1921)))))))))))))))
  rw [half_twist (by decide) (by decide),h] <;> decide
end Value3889
namespace Value3929
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1:segment 3929 1 128=36:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block129:segment 3929 129 128=-36:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block257:segment 3929 257 128=28:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block385:segment 3929 385 128=40:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block513:segment 3929 513 128=28:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block641:segment 3929 641 128=-4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block769:segment 3929 769 128=-44:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block897:segment 3929 897 128=-52:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1025:segment 3929 1025 128=24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1153:segment 3929 1153 128=-32:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1281:segment 3929 1281 128=20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1409:segment 3929 1409 128=20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1537:segment 3929 1537 128=-12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1665:segment 3929 1665 128=-16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1793:segment 3929 1793 128=20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1921:segment 3929 1921 44=-4:=by decide +kernel
private theorem combine {b s n m:ℕ} {x y:ℤ} (h:segment b s n=x) (k:segment b (s+n) m=y):segment b s (n+m)=x+y:=by rw [segment_split,h,k]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 120000000 in
theorem value:twist 3929=32:=by
  have h:segment 3929 1 (3929/2)=16:=combine block1 (combine block129 (combine block257 (combine block385 (combine block513 (combine block641 (combine block769 (combine block897 (combine block1025 (combine block1153 (combine block1281 (combine block1409 (combine block1537 (combine block1665 (combine block1793 (block1921)))))))))))))))
  rw [half_twist (by decide) (by decide),h] <;> decide
end Value3929
namespace Value4049
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1:segment 4049 1 128=68:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block129:segment 4049 129 128=28:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block257:segment 4049 257 128=-32:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block385:segment 4049 385 128=16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block513:segment 4049 513 128=-4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block641:segment 4049 641 128=-12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block769:segment 4049 769 128=96:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block897:segment 4049 897 128=20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1025:segment 4049 1025 128=4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1153:segment 4049 1153 128=28:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1281:segment 4049 1281 128=8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1409:segment 4049 1409 128=28:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1537:segment 4049 1537 128=4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1665:segment 4049 1665 128=16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1793:segment 4049 1793 128=4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1921:segment 4049 1921 104=-16:=by decide +kernel
private theorem combine {b s n m:ℕ} {x y:ℤ} (h:segment b s n=x) (k:segment b (s+n) m=y):segment b s (n+m)=x+y:=by rw [segment_split,h,k]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 120000000 in
theorem value:twist 4049=512:=by
  have h:segment 4049 1 (4049/2)=256:=combine block1 (combine block129 (combine block257 (combine block385 (combine block513 (combine block641 (combine block769 (combine block897 (combine block1025 (combine block1153 (combine block1281 (combine block1409 (combine block1537 (combine block1665 (combine block1793 (block1921)))))))))))))))
  rw [half_twist (by decide) (by decide),h] <;> decide
end Value4049
namespace Value4057
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1:segment 4057 1 128=76:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block129:segment 4057 129 128=12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block257:segment 4057 257 128=-12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block385:segment 4057 385 128=-8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block513:segment 4057 513 128=44:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block641:segment 4057 641 128=-16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block769:segment 4057 769 128=-120:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block897:segment 4057 897 128=48:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1025:segment 4057 1025 128=40:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1153:segment 4057 1153 128=-32:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1281:segment 4057 1281 128=4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1409:segment 4057 1409 128=28:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1537:segment 4057 1537 128=32:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1665:segment 4057 1665 128=-72:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1793:segment 4057 1793 128=-32:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1921:segment 4057 1921 108=24:=by decide +kernel
private theorem combine {b s n m:ℕ} {x y:ℤ} (h:segment b s n=x) (k:segment b (s+n) m=y):segment b s (n+m)=x+y:=by rw [segment_split,h,k]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 120000000 in
theorem value:twist 4057=32:=by
  have h:segment 4057 1 (4057/2)=16:=combine block1 (combine block129 (combine block257 (combine block385 (combine block513 (combine block641 (combine block769 (combine block897 (combine block1025 (combine block1153 (combine block1281 (combine block1409 (combine block1537 (combine block1665 (combine block1793 (block1921)))))))))))))))
  rw [half_twist (by decide) (by decide),h] <;> decide
end Value4057
namespace Value4073
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1:segment 4073 1 128=-48:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block129:segment 4073 129 128=36:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block257:segment 4073 257 128=12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block385:segment 4073 385 128=-8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block513:segment 4073 513 128=-8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block641:segment 4073 641 128=28:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block769:segment 4073 769 128=28:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block897:segment 4073 897 128=-20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1025:segment 4073 1025 128=28:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1153:segment 4073 1153 128=56:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1281:segment 4073 1281 128=52:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1409:segment 4073 1409 128=-60:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1537:segment 4073 1537 128=68:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1665:segment 4073 1665 128=-52:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1793:segment 4073 1793 128=-48:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1921:segment 4073 1921 116=-48:=by decide +kernel
private theorem combine {b s n m:ℕ} {x y:ℤ} (h:segment b s n=x) (k:segment b (s+n) m=y):segment b s (n+m)=x+y:=by rw [segment_split,h,k]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 120000000 in
theorem value:twist 4073=32:=by
  have h:segment 4073 1 (4073/2)=16:=combine block1 (combine block129 (combine block257 (combine block385 (combine block513 (combine block641 (combine block769 (combine block897 (combine block1025 (combine block1153 (combine block1281 (combine block1409 (combine block1537 (combine block1665 (combine block1793 (block1921)))))))))))))))
  rw [half_twist (by decide) (by decide),h] <;> decide
end Value4073
namespace Value4153
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1:segment 4153 1 128=-32:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block129:segment 4153 129 128=48:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block257:segment 4153 257 128=4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block385:segment 4153 385 128=-20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block513:segment 4153 513 128=24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block641:segment 4153 641 128=-4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block769:segment 4153 769 128=0:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block897:segment 4153 897 128=24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1025:segment 4153 1025 128=-8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1153:segment 4153 1153 128=8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1281:segment 4153 1281 128=32:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1409:segment 4153 1409 128=24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1537:segment 4153 1537 128=44:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1665:segment 4153 1665 128=0:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1793:segment 4153 1793 128=28:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1921:segment 4153 1921 128=-20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2049:segment 4153 2049 28=-8:=by decide +kernel
private theorem combine {b s n m:ℕ} {x y:ℤ} (h:segment b s n=x) (k:segment b (s+n) m=y):segment b s (n+m)=x+y:=by rw [segment_split,h,k]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 120000000 in
theorem value:twist 4153=288:=by
  have h:segment 4153 1 (4153/2)=144:=combine block1 (combine block129 (combine block257 (combine block385 (combine block513 (combine block641 (combine block769 (combine block897 (combine block1025 (combine block1153 (combine block1281 (combine block1409 (combine block1537 (combine block1665 (combine block1793 (combine block1921 (block2049))))))))))))))))
  rw [half_twist (by decide) (by decide),h] <;> decide
end Value4153
namespace Value4201
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1:segment 4201 1 128=96:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block129:segment 4201 129 128=52:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block257:segment 4201 257 128=56:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block385:segment 4201 385 128=4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block513:segment 4201 513 128=-8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block641:segment 4201 641 128=12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block769:segment 4201 769 128=0:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block897:segment 4201 897 128=20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1025:segment 4201 1025 128=20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1153:segment 4201 1153 128=72:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1281:segment 4201 1281 128=-24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1409:segment 4201 1409 128=8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1537:segment 4201 1537 128=64:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1665:segment 4201 1665 128=24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1793:segment 4201 1793 128=-84:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1921:segment 4201 1921 128=80:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2049:segment 4201 2049 52=8:=by decide +kernel
private theorem combine {b s n m:ℕ} {x y:ℤ} (h:segment b s n=x) (k:segment b (s+n) m=y):segment b s (n+m)=x+y:=by rw [segment_split,h,k]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 120000000 in
theorem value:twist 4201=800:=by
  have h:segment 4201 1 (4201/2)=400:=combine block1 (combine block129 (combine block257 (combine block385 (combine block513 (combine block641 (combine block769 (combine block897 (combine block1025 (combine block1153 (combine block1281 (combine block1409 (combine block1537 (combine block1665 (combine block1793 (combine block1921 (block2049))))))))))))))))
  rw [half_twist (by decide) (by decide),h] <;> decide
end Value4201
namespace Value4217
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1:segment 4217 1 128=-24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block129:segment 4217 129 128=56:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block257:segment 4217 257 128=-52:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block385:segment 4217 385 128=-44:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block513:segment 4217 513 128=56:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block641:segment 4217 641 128=-28:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block769:segment 4217 769 128=4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block897:segment 4217 897 128=12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1025:segment 4217 1025 128=-76:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1153:segment 4217 1153 128=28:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1281:segment 4217 1281 128=52:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1409:segment 4217 1409 128=60:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1537:segment 4217 1537 128=0:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1665:segment 4217 1665 128=88:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1793:segment 4217 1793 128=-16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1921:segment 4217 1921 128=-92:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2049:segment 4217 2049 60=-8:=by decide +kernel
private theorem combine {b s n m:ℕ} {x y:ℤ} (h:segment b s n=x) (k:segment b (s+n) m=y):segment b s (n+m)=x+y:=by rw [segment_split,h,k]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 120000000 in
theorem value:twist 4217=32:=by
  have h:segment 4217 1 (4217/2)=16:=combine block1 (combine block129 (combine block257 (combine block385 (combine block513 (combine block641 (combine block769 (combine block897 (combine block1025 (combine block1153 (combine block1281 (combine block1409 (combine block1537 (combine block1665 (combine block1793 (combine block1921 (block2049))))))))))))))))
  rw [half_twist (by decide) (by decide),h] <;> decide
end Value4217
namespace Value4241
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1:segment 4241 1 128=60:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block129:segment 4241 129 128=64:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block257:segment 4241 257 128=-28:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block385:segment 4241 385 128=80:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block513:segment 4241 513 128=-24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block641:segment 4241 641 128=-40:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block769:segment 4241 769 128=44:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block897:segment 4241 897 128=-44:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1025:segment 4241 1025 128=-12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1153:segment 4241 1153 128=-8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1281:segment 4241 1281 128=16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1409:segment 4241 1409 128=24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1537:segment 4241 1537 128=-40:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1665:segment 4241 1665 128=-8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1793:segment 4241 1793 128=-20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1921:segment 4241 1921 128=12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2049:segment 4241 2049 72=-12:=by decide +kernel
private theorem combine {b s n m:ℕ} {x y:ℤ} (h:segment b s n=x) (k:segment b (s+n) m=y):segment b s (n+m)=x+y:=by rw [segment_split,h,k]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 120000000 in
theorem value:twist 4241=128:=by
  have h:segment 4241 1 (4241/2)=64:=combine block1 (combine block129 (combine block257 (combine block385 (combine block513 (combine block641 (combine block769 (combine block897 (combine block1025 (combine block1153 (combine block1281 (combine block1409 (combine block1537 (combine block1665 (combine block1793 (combine block1921 (block2049))))))))))))))))
  rw [half_twist (by decide) (by decide),h] <;> decide
end Value4241
namespace Value4273
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1:segment 4273 1 128=112:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block129:segment 4273 129 128=52:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block257:segment 4273 257 128=-60:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block385:segment 4273 385 128=40:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block513:segment 4273 513 128=-80:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block641:segment 4273 641 128=-40:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block769:segment 4273 769 128=-76:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block897:segment 4273 897 128=8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1025:segment 4273 1025 128=44:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1153:segment 4273 1153 128=52:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1281:segment 4273 1281 128=-4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1409:segment 4273 1409 128=44:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1537:segment 4273 1537 128=4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1665:segment 4273 1665 128=-4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1793:segment 4273 1793 128=-4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1921:segment 4273 1921 128=-16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2049:segment 4273 2049 88=-8:=by decide +kernel
private theorem combine {b s n m:ℕ} {x y:ℤ} (h:segment b s n=x) (k:segment b (s+n) m=y):segment b s (n+m)=x+y:=by rw [segment_split,h,k]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 120000000 in
theorem value:twist 4273=128:=by
  have h:segment 4273 1 (4273/2)=64:=combine block1 (combine block129 (combine block257 (combine block385 (combine block513 (combine block641 (combine block769 (combine block897 (combine block1025 (combine block1153 (combine block1281 (combine block1409 (combine block1537 (combine block1665 (combine block1793 (combine block1921 (block2049))))))))))))))))
  rw [half_twist (by decide) (by decide),h] <;> decide
end Value4273
namespace Value4297
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1:segment 4297 1 128=-32:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block129:segment 4297 129 128=64:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block257:segment 4297 257 128=36:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block385:segment 4297 385 128=12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block513:segment 4297 513 128=-8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block641:segment 4297 641 128=0:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block769:segment 4297 769 128=-60:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block897:segment 4297 897 128=20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1025:segment 4297 1025 128=28:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1153:segment 4297 1153 128=-24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1281:segment 4297 1281 128=-20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1409:segment 4297 1409 128=-32:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1537:segment 4297 1537 128=44:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1665:segment 4297 1665 128=44:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1793:segment 4297 1793 128=-8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1921:segment 4297 1921 128=-16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2049:segment 4297 2049 100=-32:=by decide +kernel
private theorem combine {b s n m:ℕ} {x y:ℤ} (h:segment b s n=x) (k:segment b (s+n) m=y):segment b s (n+m)=x+y:=by rw [segment_split,h,k]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 120000000 in
theorem value:twist 4297=32:=by
  have h:segment 4297 1 (4297/2)=16:=combine block1 (combine block129 (combine block257 (combine block385 (combine block513 (combine block641 (combine block769 (combine block897 (combine block1025 (combine block1153 (combine block1281 (combine block1409 (combine block1537 (combine block1665 (combine block1793 (combine block1921 (block2049))))))))))))))))
  rw [half_twist (by decide) (by decide),h] <;> decide
end Value4297
namespace Value4337
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1:segment 4337 1 128=32:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block129:segment 4337 129 128=20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block257:segment 4337 257 128=-16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block385:segment 4337 385 128=-8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block513:segment 4337 513 128=8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block641:segment 4337 641 128=-8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block769:segment 4337 769 128=0:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block897:segment 4337 897 128=4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1025:segment 4337 1025 128=20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1153:segment 4337 1153 128=-28:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1281:segment 4337 1281 128=4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1409:segment 4337 1409 128=36:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1537:segment 4337 1537 128=-12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1665:segment 4337 1665 128=24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1793:segment 4337 1793 128=-20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1921:segment 4337 1921 128=20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2049:segment 4337 2049 120=-12:=by decide +kernel
private theorem combine {b s n m:ℕ} {x y:ℤ} (h:segment b s n=x) (k:segment b (s+n) m=y):segment b s (n+m)=x+y:=by rw [segment_split,h,k]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 120000000 in
theorem value:twist 4337=128:=by
  have h:segment 4337 1 (4337/2)=64:=combine block1 (combine block129 (combine block257 (combine block385 (combine block513 (combine block641 (combine block769 (combine block897 (combine block1025 (combine block1153 (combine block1281 (combine block1409 (combine block1537 (combine block1665 (combine block1793 (combine block1921 (block2049))))))))))))))))
  rw [half_twist (by decide) (by decide),h] <;> decide
end Value4337
namespace Value4409
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1:segment 4409 1 128=52:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block129:segment 4409 129 128=16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block257:segment 4409 257 128=-60:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block385:segment 4409 385 128=32:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block513:segment 4409 513 128=-32:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block641:segment 4409 641 128=28:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block769:segment 4409 769 128=92:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block897:segment 4409 897 128=-12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1025:segment 4409 1025 128=24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1153:segment 4409 1153 128=-24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1281:segment 4409 1281 128=16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1409:segment 4409 1409 128=-4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1537:segment 4409 1537 128=0:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1665:segment 4409 1665 128=-32:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1793:segment 4409 1793 128=12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1921:segment 4409 1921 128=-20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2049:segment 4409 2049 128=-24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2177:segment 4409 2177 28=-48:=by decide +kernel
private theorem combine {b s n m:ℕ} {x y:ℤ} (h:segment b s n=x) (k:segment b (s+n) m=y):segment b s (n+m)=x+y:=by rw [segment_split,h,k]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 120000000 in
theorem value:twist 4409=32:=by
  have h:segment 4409 1 (4409/2)=16:=combine block1 (combine block129 (combine block257 (combine block385 (combine block513 (combine block641 (combine block769 (combine block897 (combine block1025 (combine block1153 (combine block1281 (combine block1409 (combine block1537 (combine block1665 (combine block1793 (combine block1921 (combine block2049 (block2177)))))))))))))))))
  rw [half_twist (by decide) (by decide),h] <;> decide
end Value4409
namespace Value4441
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1:segment 4441 1 128=12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block129:segment 4441 129 128=8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block257:segment 4441 257 128=-24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block385:segment 4441 385 128=12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block513:segment 4441 513 128=20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block641:segment 4441 641 128=-12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block769:segment 4441 769 128=-28:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block897:segment 4441 897 128=92:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1025:segment 4441 1025 128=-16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1153:segment 4441 1153 128=-44:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1281:segment 4441 1281 128=72:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1409:segment 4441 1409 128=-36:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1537:segment 4441 1537 128=28:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1665:segment 4441 1665 128=-64:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1793:segment 4441 1793 128=12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1921:segment 4441 1921 128=44:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2049:segment 4441 2049 128=84:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2177:segment 4441 2177 44=-16:=by decide +kernel
private theorem combine {b s n m:ℕ} {x y:ℤ} (h:segment b s n=x) (k:segment b (s+n) m=y):segment b s (n+m)=x+y:=by rw [segment_split,h,k]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 120000000 in
theorem value:twist 4441=288:=by
  have h:segment 4441 1 (4441/2)=144:=combine block1 (combine block129 (combine block257 (combine block385 (combine block513 (combine block641 (combine block769 (combine block897 (combine block1025 (combine block1153 (combine block1281 (combine block1409 (combine block1537 (combine block1665 (combine block1793 (combine block1921 (combine block2049 (block2177)))))))))))))))))
  rw [half_twist (by decide) (by decide),h] <;> decide
end Value4441
namespace Value4457
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1:segment 4457 1 128=-28:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block129:segment 4457 129 128=24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block257:segment 4457 257 128=32:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block385:segment 4457 385 128=8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block513:segment 4457 513 128=-8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block641:segment 4457 641 128=0:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block769:segment 4457 769 128=-36:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block897:segment 4457 897 128=72:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1025:segment 4457 1025 128=0:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1153:segment 4457 1153 128=64:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1281:segment 4457 1281 128=-24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1409:segment 4457 1409 128=-20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1537:segment 4457 1537 128=44:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1665:segment 4457 1665 128=8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1793:segment 4457 1793 128=-40:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1921:segment 4457 1921 128=-48:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2049:segment 4457 2049 128=-36:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2177:segment 4457 2177 52=4:=by decide +kernel
private theorem combine {b s n m:ℕ} {x y:ℤ} (h:segment b s n=x) (k:segment b (s+n) m=y):segment b s (n+m)=x+y:=by rw [segment_split,h,k]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 120000000 in
theorem value:twist 4457=32:=by
  have h:segment 4457 1 (4457/2)=16:=combine block1 (combine block129 (combine block257 (combine block385 (combine block513 (combine block641 (combine block769 (combine block897 (combine block1025 (combine block1153 (combine block1281 (combine block1409 (combine block1537 (combine block1665 (combine block1793 (combine block1921 (combine block2049 (block2177)))))))))))))))))
  rw [half_twist (by decide) (by decide),h] <;> decide
end Value4457
namespace Value4513
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1:segment 4513 1 128=-28:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block129:segment 4513 129 128=0:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block257:segment 4513 257 128=16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block385:segment 4513 385 128=-40:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block513:segment 4513 513 128=16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block641:segment 4513 641 128=-36:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block769:segment 4513 769 128=-16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block897:segment 4513 897 128=36:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1025:segment 4513 1025 128=-16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1153:segment 4513 1153 128=56:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1281:segment 4513 1281 128=48:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1409:segment 4513 1409 128=-16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1537:segment 4513 1537 128=12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1665:segment 4513 1665 128=12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1793:segment 4513 1793 128=20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1921:segment 4513 1921 128=12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2049:segment 4513 2049 128=4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2177:segment 4513 2177 80=-16:=by decide +kernel
private theorem combine {b s n m:ℕ} {x y:ℤ} (h:segment b s n=x) (k:segment b (s+n) m=y):segment b s (n+m)=x+y:=by rw [segment_split,h,k]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 120000000 in
theorem value:twist 4513=128:=by
  have h:segment 4513 1 (4513/2)=64:=combine block1 (combine block129 (combine block257 (combine block385 (combine block513 (combine block641 (combine block769 (combine block897 (combine block1025 (combine block1153 (combine block1281 (combine block1409 (combine block1537 (combine block1665 (combine block1793 (combine block1921 (combine block2049 (block2177)))))))))))))))))
  rw [half_twist (by decide) (by decide),h] <;> decide
end Value4513
namespace Value4649
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1:segment 4649 1 128=32:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block129:segment 4649 129 128=-12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block257:segment 4649 257 128=-8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block385:segment 4649 385 128=16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block513:segment 4649 513 128=44:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block641:segment 4649 641 128=-4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block769:segment 4649 769 128=36:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block897:segment 4649 897 128=40:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1025:segment 4649 1025 128=68:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1153:segment 4649 1153 128=20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1281:segment 4649 1281 128=28:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1409:segment 4649 1409 128=0:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1537:segment 4649 1537 128=-28:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1665:segment 4649 1665 128=92:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1793:segment 4649 1793 128=-20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1921:segment 4649 1921 128=-20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2049:segment 4649 2049 128=104:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2177:segment 4649 2177 128=12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2305:segment 4649 2305 20=0:=by decide +kernel
private theorem combine {b s n m:ℕ} {x y:ℤ} (h:segment b s n=x) (k:segment b (s+n) m=y):segment b s (n+m)=x+y:=by rw [segment_split,h,k]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 120000000 in
theorem value:twist 4649=800:=by
  have h:segment 4649 1 (4649/2)=400:=combine block1 (combine block129 (combine block257 (combine block385 (combine block513 (combine block641 (combine block769 (combine block897 (combine block1025 (combine block1153 (combine block1281 (combine block1409 (combine block1537 (combine block1665 (combine block1793 (combine block1921 (combine block2049 (combine block2177 (block2305))))))))))))))))))
  rw [half_twist (by decide) (by decide),h] <;> decide
end Value4649
namespace Value4657
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1:segment 4657 1 128=20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block129:segment 4657 129 128=-28:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block257:segment 4657 257 128=44:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block385:segment 4657 385 128=32:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block513:segment 4657 513 128=84:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block641:segment 4657 641 128=0:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block769:segment 4657 769 128=72:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block897:segment 4657 897 128=-44:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1025:segment 4657 1025 128=28:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1153:segment 4657 1153 128=-48:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1281:segment 4657 1281 128=-4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1409:segment 4657 1409 128=-36:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1537:segment 4657 1537 128=-20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1665:segment 4657 1665 128=-64:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1793:segment 4657 1793 128=56:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1921:segment 4657 1921 128=-16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2049:segment 4657 2049 128=32:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2177:segment 4657 2177 128=-28:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2305:segment 4657 2305 24=-16:=by decide +kernel
private theorem combine {b s n m:ℕ} {x y:ℤ} (h:segment b s n=x) (k:segment b (s+n) m=y):segment b s (n+m)=x+y:=by rw [segment_split,h,k]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 120000000 in
theorem value:twist 4657=128:=by
  have h:segment 4657 1 (4657/2)=64:=combine block1 (combine block129 (combine block257 (combine block385 (combine block513 (combine block641 (combine block769 (combine block897 (combine block1025 (combine block1153 (combine block1281 (combine block1409 (combine block1537 (combine block1665 (combine block1793 (combine block1921 (combine block2049 (combine block2177 (block2305))))))))))))))))))
  rw [half_twist (by decide) (by decide),h] <;> decide
end Value4657
namespace Value4673
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1:segment 4673 1 128=-16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block129:segment 4673 129 128=88:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block257:segment 4673 257 128=24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block385:segment 4673 385 128=36:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block513:segment 4673 513 128=-28:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block641:segment 4673 641 128=8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block769:segment 4673 769 128=20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block897:segment 4673 897 128=20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1025:segment 4673 1025 128=-48:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1153:segment 4673 1153 128=20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1281:segment 4673 1281 128=-24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1409:segment 4673 1409 128=28:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1537:segment 4673 1537 128=24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1665:segment 4673 1665 128=0:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1793:segment 4673 1793 128=36:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1921:segment 4673 1921 128=-92:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2049:segment 4673 2049 128=4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2177:segment 4673 2177 128=-20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2305:segment 4673 2305 32=-16:=by decide +kernel
private theorem combine {b s n m:ℕ} {x y:ℤ} (h:segment b s n=x) (k:segment b (s+n) m=y):segment b s (n+m)=x+y:=by rw [segment_split,h,k]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 120000000 in
theorem value:twist 4673=128:=by
  have h:segment 4673 1 (4673/2)=64:=combine block1 (combine block129 (combine block257 (combine block385 (combine block513 (combine block641 (combine block769 (combine block897 (combine block1025 (combine block1153 (combine block1281 (combine block1409 (combine block1537 (combine block1665 (combine block1793 (combine block1921 (combine block2049 (combine block2177 (block2305))))))))))))))))))
  rw [half_twist (by decide) (by decide),h] <;> decide
end Value4673
namespace Value4729
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1:segment 4729 1 128=68:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block129:segment 4729 129 128=32:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block257:segment 4729 257 128=-16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block385:segment 4729 385 128=64:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block513:segment 4729 513 128=28:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block641:segment 4729 641 128=-28:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block769:segment 4729 769 128=-48:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block897:segment 4729 897 128=4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1025:segment 4729 1025 128=24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1153:segment 4729 1153 128=-32:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1281:segment 4729 1281 128=-16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1409:segment 4729 1409 128=-52:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1537:segment 4729 1537 128=-72:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1665:segment 4729 1665 128=20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1793:segment 4729 1793 128=-36:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1921:segment 4729 1921 128=28:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2049:segment 4729 2049 128=40:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2177:segment 4729 2177 128=-16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2305:segment 4729 2305 60=24:=by decide +kernel
private theorem combine {b s n m:ℕ} {x y:ℤ} (h:segment b s n=x) (k:segment b (s+n) m=y):segment b s (n+m)=x+y:=by rw [segment_split,h,k]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 120000000 in
theorem value:twist 4729=32:=by
  have h:segment 4729 1 (4729/2)=16:=combine block1 (combine block129 (combine block257 (combine block385 (combine block513 (combine block641 (combine block769 (combine block897 (combine block1025 (combine block1153 (combine block1281 (combine block1409 (combine block1537 (combine block1665 (combine block1793 (combine block1921 (combine block2049 (combine block2177 (block2305))))))))))))))))))
  rw [half_twist (by decide) (by decide),h] <;> decide
end Value4729
namespace Value4793
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1:segment 4793 1 128=-44:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block129:segment 4793 129 128=20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block257:segment 4793 257 128=52:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block385:segment 4793 385 128=24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block513:segment 4793 513 128=12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block641:segment 4793 641 128=-16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block769:segment 4793 769 128=0:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block897:segment 4793 897 128=56:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1025:segment 4793 1025 128=40:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1153:segment 4793 1153 128=24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1281:segment 4793 1281 128=-36:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1409:segment 4793 1409 128=56:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1537:segment 4793 1537 128=-44:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1665:segment 4793 1665 128=-60:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1793:segment 4793 1793 128=16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1921:segment 4793 1921 128=-8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2049:segment 4793 2049 128=-28:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2177:segment 4793 2177 128=-56:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2305:segment 4793 2305 92=8:=by decide +kernel
private theorem combine {b s n m:ℕ} {x y:ℤ} (h:segment b s n=x) (k:segment b (s+n) m=y):segment b s (n+m)=x+y:=by rw [segment_split,h,k]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 120000000 in
theorem value:twist 4793=32:=by
  have h:segment 4793 1 (4793/2)=16:=combine block1 (combine block129 (combine block257 (combine block385 (combine block513 (combine block641 (combine block769 (combine block897 (combine block1025 (combine block1153 (combine block1281 (combine block1409 (combine block1537 (combine block1665 (combine block1793 (combine block1921 (combine block2049 (combine block2177 (block2305))))))))))))))))))
  rw [half_twist (by decide) (by decide),h] <;> decide
end Value4793
namespace Value4801
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1:segment 4801 1 128=20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block129:segment 4801 129 128=-44:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block257:segment 4801 257 128=-24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block385:segment 4801 385 128=20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block513:segment 4801 513 128=24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block641:segment 4801 641 128=-32:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block769:segment 4801 769 128=-24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block897:segment 4801 897 128=4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1025:segment 4801 1025 128=20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1153:segment 4801 1153 128=-8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1281:segment 4801 1281 128=68:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1409:segment 4801 1409 128=36:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1537:segment 4801 1537 128=88:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1665:segment 4801 1665 128=68:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1793:segment 4801 1793 128=12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1921:segment 4801 1921 128=-4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2049:segment 4801 2049 128=12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2177:segment 4801 2177 128=44:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2305:segment 4801 2305 96=-24:=by decide +kernel
private theorem combine {b s n m:ℕ} {x y:ℤ} (h:segment b s n=x) (k:segment b (s+n) m=y):segment b s (n+m)=x+y:=by rw [segment_split,h,k]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 120000000 in
theorem value:twist 4801=512:=by
  have h:segment 4801 1 (4801/2)=256:=combine block1 (combine block129 (combine block257 (combine block385 (combine block513 (combine block641 (combine block769 (combine block897 (combine block1025 (combine block1153 (combine block1281 (combine block1409 (combine block1537 (combine block1665 (combine block1793 (combine block1921 (combine block2049 (combine block2177 (block2305))))))))))))))))))
  rw [half_twist (by decide) (by decide),h] <;> decide
end Value4801
namespace Value4889
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1:segment 4889 1 128=12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block129:segment 4889 129 128=68:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block257:segment 4889 257 128=-20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block385:segment 4889 385 128=-28:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block513:segment 4889 513 128=28:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block641:segment 4889 641 128=-16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block769:segment 4889 769 128=4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block897:segment 4889 897 128=80:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1025:segment 4889 1025 128=-16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1153:segment 4889 1153 128=-4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1281:segment 4889 1281 128=-16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1409:segment 4889 1409 128=4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1537:segment 4889 1537 128=24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1665:segment 4889 1665 128=8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1793:segment 4889 1793 128=16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1921:segment 4889 1921 128=4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2049:segment 4889 2049 128=20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2177:segment 4889 2177 128=-80:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2305:segment 4889 2305 128=-68:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2433:segment 4889 2433 12=-4:=by decide +kernel
private theorem combine {b s n m:ℕ} {x y:ℤ} (h:segment b s n=x) (k:segment b (s+n) m=y):segment b s (n+m)=x+y:=by rw [segment_split,h,k]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 120000000 in
theorem value:twist 4889=32:=by
  have h:segment 4889 1 (4889/2)=16:=combine block1 (combine block129 (combine block257 (combine block385 (combine block513 (combine block641 (combine block769 (combine block897 (combine block1025 (combine block1153 (combine block1281 (combine block1409 (combine block1537 (combine block1665 (combine block1793 (combine block1921 (combine block2049 (combine block2177 (combine block2305 (block2433)))))))))))))))))))
  rw [half_twist (by decide) (by decide),h] <;> decide
end Value4889
namespace Value4937
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1:segment 4937 1 128=-8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block129:segment 4937 129 128=-16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block257:segment 4937 257 128=8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block385:segment 4937 385 128=8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block513:segment 4937 513 128=76:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block641:segment 4937 641 128=-16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block769:segment 4937 769 128=-32:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block897:segment 4937 897 128=-16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1025:segment 4937 1025 128=-8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1153:segment 4937 1153 128=-16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1281:segment 4937 1281 128=48:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1409:segment 4937 1409 128=20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1537:segment 4937 1537 128=4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1665:segment 4937 1665 128=44:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1793:segment 4937 1793 128=12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1921:segment 4937 1921 128=80:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2049:segment 4937 2049 128=-44:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2177:segment 4937 2177 128=-64:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2305:segment 4937 2305 128=-88:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2433:segment 4937 2433 36=24:=by decide +kernel
private theorem combine {b s n m:ℕ} {x y:ℤ} (h:segment b s n=x) (k:segment b (s+n) m=y):segment b s (n+m)=x+y:=by rw [segment_split,h,k]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 120000000 in
theorem value:twist 4937=32:=by
  have h:segment 4937 1 (4937/2)=16:=combine block1 (combine block129 (combine block257 (combine block385 (combine block513 (combine block641 (combine block769 (combine block897 (combine block1025 (combine block1153 (combine block1281 (combine block1409 (combine block1537 (combine block1665 (combine block1793 (combine block1921 (combine block2049 (combine block2177 (combine block2305 (block2433)))))))))))))))))))
  rw [half_twist (by decide) (by decide),h] <;> decide
end Value4937
namespace Value4969
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1:segment 4969 1 128=60:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block129:segment 4969 129 128=20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block257:segment 4969 257 128=-4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block385:segment 4969 385 128=-20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block513:segment 4969 513 128=0:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block641:segment 4969 641 128=-4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block769:segment 4969 769 128=-28:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block897:segment 4969 897 128=4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1025:segment 4969 1025 128=8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1153:segment 4969 1153 128=-32:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1281:segment 4969 1281 128=28:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1409:segment 4969 1409 128=-40:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1537:segment 4969 1537 128=60:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1665:segment 4969 1665 128=-28:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1793:segment 4969 1793 128=76:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1921:segment 4969 1921 128=-72:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2049:segment 4969 2049 128=28:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2177:segment 4969 2177 128=-32:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2305:segment 4969 2305 128=-4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2433:segment 4969 2433 52=-4:=by decide +kernel
private theorem combine {b s n m:ℕ} {x y:ℤ} (h:segment b s n=x) (k:segment b (s+n) m=y):segment b s (n+m)=x+y:=by rw [segment_split,h,k]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 120000000 in
theorem value:twist 4969=32:=by
  have h:segment 4969 1 (4969/2)=16:=combine block1 (combine block129 (combine block257 (combine block385 (combine block513 (combine block641 (combine block769 (combine block897 (combine block1025 (combine block1153 (combine block1281 (combine block1409 (combine block1537 (combine block1665 (combine block1793 (combine block1921 (combine block2049 (combine block2177 (combine block2305 (block2433)))))))))))))))))))
  rw [half_twist (by decide) (by decide),h] <;> decide
end Value4969
private theorem values0 {b:ℕ} (h:b∈([41,73,89,137,233,241,281,313,353,401,409,449]:List ℕ)):twist b≠0:=by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · rw [Value41.value];decide
  · rw [Value73.value];decide
  · rw [Value89.value];decide
  · rw [Value137.value];decide
  · rw [Value233.value];decide
  · rw [Value241.value];decide
  · rw [Value281.value];decide
  · rw [Value313.value];decide
  · rw [Value353.value];decide
  · rw [Value401.value];decide
  · rw [Value409.value];decide
  · rw [Value449.value];decide
private theorem values1 {b:ℕ} (h:b∈([457,521,569,601,617,761,769,809,857,937,953,977]:List ℕ)):twist b≠0:=by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · rw [Value457.value];decide
  · rw [Value521.value];decide
  · rw [Value569.value];decide
  · rw [Value601.value];decide
  · rw [Value617.value];decide
  · rw [Value761.value];decide
  · rw [Value769.value];decide
  · rw [Value809.value];decide
  · rw [Value857.value];decide
  · rw [Value937.value];decide
  · rw [Value953.value];decide
  · rw [Value977.value];decide
private theorem values2 {b:ℕ} (h:b∈([1009,1033,1049,1097,1129,1193,1201,1249,1289,1321,1361,1433]:List ℕ)):twist b≠0:=by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · rw [Value1009.value];decide
  · rw [Value1033.value];decide
  · rw [Value1049.value];decide
  · rw [Value1097.value];decide
  · rw [Value1129.value];decide
  · rw [Value1193.value];decide
  · rw [Value1201.value];decide
  · rw [Value1249.value];decide
  · rw [Value1289.value];decide
  · rw [Value1321.value];decide
  · rw [Value1361.value];decide
  · rw [Value1433.value];decide
private theorem values3 {b:ℕ} (h:b∈([1481,1489,1553,1601,1609,1657,1697,1721,1753,1801,1913,1993]:List ℕ)):twist b≠0:=by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · rw [Value1481.value];decide
  · rw [Value1489.value];decide
  · rw [Value1553.value];decide
  · rw [Value1601.value];decide
  · rw [Value1609.value];decide
  · rw [Value1657.value];decide
  · rw [Value1697.value];decide
  · rw [Value1721.value];decide
  · rw [Value1753.value];decide
  · rw [Value1801.value];decide
  · rw [Value1913.value];decide
  · rw [Value1993.value];decide
private theorem values4 {b:ℕ} (h:b∈([2017,2081,2089,2113,2137,2153,2161,2273,2281,2297,2377,2393]:List ℕ)):twist b≠0:=by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · rw [Value2017.value];decide
  · rw [Value2081.value];decide
  · rw [Value2089.value];decide
  · rw [Value2113.value];decide
  · rw [Value2137.value];decide
  · rw [Value2153.value];decide
  · rw [Value2161.value];decide
  · rw [Value2273.value];decide
  · rw [Value2281.value];decide
  · rw [Value2297.value];decide
  · rw [Value2377.value];decide
  · rw [Value2393.value];decide
private theorem values5 {b:ℕ} (h:b∈([2441,2473,2521,2593,2609,2617,2633,2689,2713,2729,2777,2857]:List ℕ)):twist b≠0:=by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · rw [Value2441.value];decide
  · rw [Value2473.value];decide
  · rw [Value2521.value];decide
  · rw [Value2593.value];decide
  · rw [Value2609.value];decide
  · rw [Value2617.value];decide
  · rw [Value2633.value];decide
  · rw [Value2689.value];decide
  · rw [Value2713.value];decide
  · rw [Value2729.value];decide
  · rw [Value2777.value];decide
  · rw [Value2857.value];decide
private theorem values6 {b:ℕ} (h:b∈([2953,2969,3001,3041,3049,3089,3169,3209,3217,3257,3313,3361]:List ℕ)):twist b≠0:=by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · rw [Value2953.value];decide
  · rw [Value2969.value];decide
  · rw [Value3001.value];decide
  · rw [Value3041.value];decide
  · rw [Value3049.value];decide
  · rw [Value3089.value];decide
  · rw [Value3169.value];decide
  · rw [Value3209.value];decide
  · rw [Value3217.value];decide
  · rw [Value3257.value];decide
  · rw [Value3313.value];decide
  · rw [Value3361.value];decide
private theorem values7 {b:ℕ} (h:b∈([3433,3449,3529,3593,3617,3673,3761,3769,3793,3833,3881,3889]:List ℕ)):twist b≠0:=by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · rw [Value3433.value];decide
  · rw [Value3449.value];decide
  · rw [Value3529.value];decide
  · rw [Value3593.value];decide
  · rw [Value3617.value];decide
  · rw [Value3673.value];decide
  · rw [Value3761.value];decide
  · rw [Value3769.value];decide
  · rw [Value3793.value];decide
  · rw [Value3833.value];decide
  · rw [Value3881.value];decide
  · rw [Value3889.value];decide
private theorem values8 {b:ℕ} (h:b∈([3929,4049,4057,4073,4153,4201,4217,4241,4273,4297,4337,4409]:List ℕ)):twist b≠0:=by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · rw [Value3929.value];decide
  · rw [Value4049.value];decide
  · rw [Value4057.value];decide
  · rw [Value4073.value];decide
  · rw [Value4153.value];decide
  · rw [Value4201.value];decide
  · rw [Value4217.value];decide
  · rw [Value4241.value];decide
  · rw [Value4273.value];decide
  · rw [Value4297.value];decide
  · rw [Value4337.value];decide
  · rw [Value4409.value];decide
private theorem values9 {b:ℕ} (h:b∈([4441,4457,4513,4649,4657,4673,4729,4793,4801,4889,4937,4969]:List ℕ)):twist b≠0:=by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · rw [Value4441.value];decide
  · rw [Value4457.value];decide
  · rw [Value4513.value];decide
  · rw [Value4649.value];decide
  · rw [Value4657.value];decide
  · rw [Value4673.value];decide
  · rw [Value4729.value];decide
  · rw [Value4793.value];decide
  · rw [Value4801.value];decide
  · rw [Value4889.value];decide
  · rw [Value4937.value];decide
  · rw [Value4969.value];decide
set_option maxRecDepth 32000 in
set_option maxHeartbeats 80000000 in
private theorem census {b:ℕ} (h:b∈([41,73,89,137,233,241,281,313,353,401,409,449,457,521,569,601,617,761,769,809,857,937,953,977,1009,1033,1049,1097,1129,1193,1201,1249,1289,1321,1361,1433,1481,1489,1553,1601,1609,1657,1697,1721,1753,1801,1913,1993,2017,2081,2089,2113,2137,2153,2161,2273,2281,2297,2377,2393,2441,2473,2521,2593,2609,2617,2633,2689,2713,2729,2777,2857,2953,2969,3001,3041,3049,3089,3169,3209,3217,3257,3313,3361,3433,3449,3529,3593,3617,3673,3761,3769,3793,3833,3881,3889,3929,4049,4057,4073,4153,4201,4217,4241,4273,4297,4337,4409,4441,4457,4513,4649,4657,4673,4729,4793,4801,4889,4937,4969]:List ℕ)):b%2=1 ∧ twist b≠0:=by
  have odd:([41,73,89,137,233,241,281,313,353,401,409,449,457,521,569,601,617,761,769,809,857,937,953,977,1009,1033,1049,1097,1129,1193,1201,1249,1289,1321,1361,1433,1481,1489,1553,1601,1609,1657,1697,1721,1753,1801,1913,1993,2017,2081,2089,2113,2137,2153,2161,2273,2281,2297,2377,2393,2441,2473,2521,2593,2609,2617,2633,2689,2713,2729,2777,2857,2953,2969,3001,3041,3049,3089,3169,3209,3217,3257,3313,3361,3433,3449,3529,3593,3617,3673,3761,3769,3793,3833,3881,3889,3929,4049,4057,4073,4153,4201,4217,4241,4273,4297,4337,4409,4441,4457,4513,4649,4657,4673,4729,4793,4801,4889,4937,4969]:List ℕ).all (fun t=>decide (t%2=1))=true:=by decide +kernel
  refine ⟨of_decide_eq_true (List.all_eq_true.mp odd b h),?_⟩
  have eq:([41,73,89,137,233,241,281,313,353,401,409,449,457,521,569,601,617,761,769,809,857,937,953,977,1009,1033,1049,1097,1129,1193,1201,1249,1289,1321,1361,1433,1481,1489,1553,1601,1609,1657,1697,1721,1753,1801,1913,1993,2017,2081,2089,2113,2137,2153,2161,2273,2281,2297,2377,2393,2441,2473,2521,2593,2609,2617,2633,2689,2713,2729,2777,2857,2953,2969,3001,3041,3049,3089,3169,3209,3217,3257,3313,3361,3433,3449,3529,3593,3617,3673,3761,3769,3793,3833,3881,3889,3929,4049,4057,4073,4153,4201,4217,4241,4273,4297,4337,4409,4441,4457,4513,4649,4657,4673,4729,4793,4801,4889,4937,4969]:List ℕ)=([[41,73,89,137,233,241,281,313,353,401,409,449],[457,521,569,601,617,761,769,809,857,937,953,977],[1009,1033,1049,1097,1129,1193,1201,1249,1289,1321,1361,1433],[1481,1489,1553,1601,1609,1657,1697,1721,1753,1801,1913,1993],[2017,2081,2089,2113,2137,2153,2161,2273,2281,2297,2377,2393],[2441,2473,2521,2593,2609,2617,2633,2689,2713,2729,2777,2857],[2953,2969,3001,3041,3049,3089,3169,3209,3217,3257,3313,3361],[3433,3449,3529,3593,3617,3673,3761,3769,3793,3833,3881,3889],[3929,4049,4057,4073,4153,4201,4217,4241,4273,4297,4337,4409],[4441,4457,4513,4649,4657,4673,4729,4793,4801,4889,4937,4969]]:List (List ℕ)).flatten:=by decide +kernel
  rw [eq,List.mem_flatten] at h
  obtain ⟨t,ht,hb⟩:=h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact values0 hb
  · exact values1 hb
  · exact values2 hb
  · exact values3 hb
  · exact values4 hb
  · exact values5 hb
  · exact values6 hb
  · exact values7 hb
  · exact values8 hb
  · exact values9 hb
end PowerfulEuclid.LinkedTwistPrimeOne
open PowerfulEuclid.LinkedTwistPrimeOne
theorem PowerfulEuclid.VerifiedTwists.PrimeOne : OMA.R_mo_191889_R1_H1_R1_H1_R2_H2_R1_H2_R1.H1 :=by
  intro w law b mem
  have same:w=canonical:=canonical_unique law
  subst w
  obtain ⟨odd,z⟩:=census mem
  intro vanishes
  exact z ((canonical_value b odd).symm.trans vanishes)
