import OMAReductions.R_mo_191889_R1_H1_R1_H1_R2_H2_R1_H2_R1
import Mathlib
/-! The normalized level-64 character sums on the listed parameters are nonzero. The Euclidean paths and the quadratic characters are evaluated in bounded blocks. Credit: @Oceanswave. -/
namespace PowerfulEuclid.LinkedTwistPrimeTwo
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
namespace Value5009
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1:segment 5009 1 128=36:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block129:segment 5009 129 128=-56:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block257:segment 5009 257 128=-40:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block385:segment 5009 385 128=0:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block513:segment 5009 513 128=48:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block641:segment 5009 641 128=56:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block769:segment 5009 769 128=8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block897:segment 5009 897 128=-12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1025:segment 5009 1025 128=-4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1153:segment 5009 1153 128=-28:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1281:segment 5009 1281 128=60:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1409:segment 5009 1409 128=12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1537:segment 5009 1537 128=32:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1665:segment 5009 1665 128=36:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1793:segment 5009 1793 128=48:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1921:segment 5009 1921 128=-40:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2049:segment 5009 2049 128=20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2177:segment 5009 2177 128=-68:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2305:segment 5009 2305 128=-28:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2433:segment 5009 2433 72=-16:=by decide +kernel
private theorem combine {b s n m:ℕ} {x y:ℤ} (h:segment b s n=x) (k:segment b (s+n) m=y):segment b s (n+m)=x+y:=by rw [segment_split,h,k]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 120000000 in
theorem value:twist 5009=128:=by
  have h:segment 5009 1 (5009/2)=64:=combine block1 (combine block129 (combine block257 (combine block385 (combine block513 (combine block641 (combine block769 (combine block897 (combine block1025 (combine block1153 (combine block1281 (combine block1409 (combine block1537 (combine block1665 (combine block1793 (combine block1921 (combine block2049 (combine block2177 (combine block2305 (block2433)))))))))))))))))))
  rw [half_twist (by decide) (by decide),h] <;> decide
end Value5009
namespace Value5081
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1:segment 5081 1 128=0:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block129:segment 5081 129 128=52:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block257:segment 5081 257 128=16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block385:segment 5081 385 128=4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block513:segment 5081 513 128=40:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block641:segment 5081 641 128=-56:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block769:segment 5081 769 128=-44:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block897:segment 5081 897 128=104:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1025:segment 5081 1025 128=-24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1153:segment 5081 1153 128=0:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1281:segment 5081 1281 128=0:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1409:segment 5081 1409 128=-12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1537:segment 5081 1537 128=40:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1665:segment 5081 1665 128=72:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1793:segment 5081 1793 128=32:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1921:segment 5081 1921 128=-24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2049:segment 5081 2049 128=-20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2177:segment 5081 2177 128=-56:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2305:segment 5081 2305 128=-12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2433:segment 5081 2433 108=32:=by decide +kernel
private theorem combine {b s n m:ℕ} {x y:ℤ} (h:segment b s n=x) (k:segment b (s+n) m=y):segment b s (n+m)=x+y:=by rw [segment_split,h,k]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 120000000 in
theorem value:twist 5081=288:=by
  have h:segment 5081 1 (5081/2)=144:=combine block1 (combine block129 (combine block257 (combine block385 (combine block513 (combine block641 (combine block769 (combine block897 (combine block1025 (combine block1153 (combine block1281 (combine block1409 (combine block1537 (combine block1665 (combine block1793 (combine block1921 (combine block2049 (combine block2177 (combine block2305 (block2433)))))))))))))))))))
  rw [half_twist (by decide) (by decide),h] <;> decide
end Value5081
namespace Value5113
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1:segment 5113 1 128=-40:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block129:segment 5113 129 128=12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block257:segment 5113 257 128=0:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block385:segment 5113 385 128=12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block513:segment 5113 513 128=84:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block641:segment 5113 641 128=-48:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block769:segment 5113 769 128=68:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block897:segment 5113 897 128=-48:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1025:segment 5113 1025 128=-56:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1153:segment 5113 1153 128=12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1281:segment 5113 1281 128=0:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1409:segment 5113 1409 128=56:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1537:segment 5113 1537 128=-28:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1665:segment 5113 1665 128=-56:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1793:segment 5113 1793 128=28:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1921:segment 5113 1921 128=16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2049:segment 5113 2049 128=32:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2177:segment 5113 2177 128=12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2305:segment 5113 2305 128=-40:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2433:segment 5113 2433 124=0:=by decide +kernel
private theorem combine {b s n m:ℕ} {x y:ℤ} (h:segment b s n=x) (k:segment b (s+n) m=y):segment b s (n+m)=x+y:=by rw [segment_split,h,k]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 120000000 in
theorem value:twist 5113=32:=by
  have h:segment 5113 1 (5113/2)=16:=combine block1 (combine block129 (combine block257 (combine block385 (combine block513 (combine block641 (combine block769 (combine block897 (combine block1025 (combine block1153 (combine block1281 (combine block1409 (combine block1537 (combine block1665 (combine block1793 (combine block1921 (combine block2049 (combine block2177 (combine block2305 (block2433)))))))))))))))))))
  rw [half_twist (by decide) (by decide),h] <;> decide
end Value5113
namespace Value5153
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1:segment 5153 1 128=16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block129:segment 5153 129 128=12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block257:segment 5153 257 128=52:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block385:segment 5153 385 128=-40:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block513:segment 5153 513 128=16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block641:segment 5153 641 128=-16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block769:segment 5153 769 128=8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block897:segment 5153 897 128=-80:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1025:segment 5153 1025 128=4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1153:segment 5153 1153 128=28:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1281:segment 5153 1281 128=20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1409:segment 5153 1409 128=12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1537:segment 5153 1537 128=12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1665:segment 5153 1665 128=84:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1793:segment 5153 1793 128=-16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1921:segment 5153 1921 128=96:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2049:segment 5153 2049 128=44:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2177:segment 5153 2177 128=16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2305:segment 5153 2305 128=-16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2433:segment 5153 2433 128=12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2561:segment 5153 2561 16=-8:=by decide +kernel
private theorem combine {b s n m:ℕ} {x y:ℤ} (h:segment b s n=x) (k:segment b (s+n) m=y):segment b s (n+m)=x+y:=by rw [segment_split,h,k]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 120000000 in
theorem value:twist 5153=512:=by
  have h:segment 5153 1 (5153/2)=256:=combine block1 (combine block129 (combine block257 (combine block385 (combine block513 (combine block641 (combine block769 (combine block897 (combine block1025 (combine block1153 (combine block1281 (combine block1409 (combine block1537 (combine block1665 (combine block1793 (combine block1921 (combine block2049 (combine block2177 (combine block2305 (combine block2433 (block2561))))))))))))))))))))
  rw [half_twist (by decide) (by decide),h] <;> decide
end Value5153
namespace Value5209
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1:segment 5209 1 128=136:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block129:segment 5209 129 128=84:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block257:segment 5209 257 128=-36:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block385:segment 5209 385 128=28:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block513:segment 5209 513 128=-44:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block641:segment 5209 641 128=-32:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block769:segment 5209 769 128=-48:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block897:segment 5209 897 128=-52:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1025:segment 5209 1025 128=64:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1153:segment 5209 1153 128=-60:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1281:segment 5209 1281 128=12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1409:segment 5209 1409 128=-40:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1537:segment 5209 1537 128=-60:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1665:segment 5209 1665 128=-40:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1793:segment 5209 1793 128=-4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1921:segment 5209 1921 128=16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2049:segment 5209 2049 128=-36:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2177:segment 5209 2177 128=16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2305:segment 5209 2305 128=8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2433:segment 5209 2433 128=96:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2561:segment 5209 2561 44=8:=by decide +kernel
private theorem combine {b s n m:ℕ} {x y:ℤ} (h:segment b s n=x) (k:segment b (s+n) m=y):segment b s (n+m)=x+y:=by rw [segment_split,h,k]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 120000000 in
theorem value:twist 5209=32:=by
  have h:segment 5209 1 (5209/2)=16:=combine block1 (combine block129 (combine block257 (combine block385 (combine block513 (combine block641 (combine block769 (combine block897 (combine block1025 (combine block1153 (combine block1281 (combine block1409 (combine block1537 (combine block1665 (combine block1793 (combine block1921 (combine block2049 (combine block2177 (combine block2305 (combine block2433 (block2561))))))))))))))))))))
  rw [half_twist (by decide) (by decide),h] <;> decide
end Value5209
namespace Value5233
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1:segment 5233 1 128=40:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block129:segment 5233 129 128=92:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block257:segment 5233 257 128=12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block385:segment 5233 385 128=52:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block513:segment 5233 513 128=-24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block641:segment 5233 641 128=44:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block769:segment 5233 769 128=20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block897:segment 5233 897 128=16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1025:segment 5233 1025 128=-28:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1153:segment 5233 1153 128=16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1281:segment 5233 1281 128=8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1409:segment 5233 1409 128=-52:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1537:segment 5233 1537 128=-24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1665:segment 5233 1665 128=-80:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1793:segment 5233 1793 128=52:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1921:segment 5233 1921 128=20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2049:segment 5233 2049 128=72:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2177:segment 5233 2177 128=-60:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2305:segment 5233 2305 128=64:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2433:segment 5233 2433 128=40:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2561:segment 5233 2561 56=-24:=by decide +kernel
private theorem combine {b s n m:ℕ} {x y:ℤ} (h:segment b s n=x) (k:segment b (s+n) m=y):segment b s (n+m)=x+y:=by rw [segment_split,h,k]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 120000000 in
theorem value:twist 5233=512:=by
  have h:segment 5233 1 (5233/2)=256:=combine block1 (combine block129 (combine block257 (combine block385 (combine block513 (combine block641 (combine block769 (combine block897 (combine block1025 (combine block1153 (combine block1281 (combine block1409 (combine block1537 (combine block1665 (combine block1793 (combine block1921 (combine block2049 (combine block2177 (combine block2305 (combine block2433 (block2561))))))))))))))))))))
  rw [half_twist (by decide) (by decide),h] <;> decide
end Value5233
namespace Value5273
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1:segment 5273 1 128=84:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block129:segment 5273 129 128=-44:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block257:segment 5273 257 128=8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block385:segment 5273 385 128=24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block513:segment 5273 513 128=40:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block641:segment 5273 641 128=80:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block769:segment 5273 769 128=4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block897:segment 5273 897 128=32:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1025:segment 5273 1025 128=32:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1153:segment 5273 1153 128=20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1281:segment 5273 1281 128=24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1409:segment 5273 1409 128=64:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1537:segment 5273 1537 128=24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1665:segment 5273 1665 128=68:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1793:segment 5273 1793 128=24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1921:segment 5273 1921 128=28:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2049:segment 5273 2049 128=32:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2177:segment 5273 2177 128=-24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2305:segment 5273 2305 128=-84:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2433:segment 5273 2433 128=4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2561:segment 5273 2561 76=-40:=by decide +kernel
private theorem combine {b s n m:ℕ} {x y:ℤ} (h:segment b s n=x) (k:segment b (s+n) m=y):segment b s (n+m)=x+y:=by rw [segment_split,h,k]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 120000000 in
theorem value:twist 5273=800:=by
  have h:segment 5273 1 (5273/2)=400:=combine block1 (combine block129 (combine block257 (combine block385 (combine block513 (combine block641 (combine block769 (combine block897 (combine block1025 (combine block1153 (combine block1281 (combine block1409 (combine block1537 (combine block1665 (combine block1793 (combine block1921 (combine block2049 (combine block2177 (combine block2305 (combine block2433 (block2561))))))))))))))))))))
  rw [half_twist (by decide) (by decide),h] <;> decide
end Value5273
namespace Value5297
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1:segment 5297 1 128=-28:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block129:segment 5297 129 128=4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block257:segment 5297 257 128=76:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block385:segment 5297 385 128=20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block513:segment 5297 513 128=32:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block641:segment 5297 641 128=40:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block769:segment 5297 769 128=32:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block897:segment 5297 897 128=-56:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1025:segment 5297 1025 128=-20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1153:segment 5297 1153 128=16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1281:segment 5297 1281 128=16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1409:segment 5297 1409 128=-36:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1537:segment 5297 1537 128=56:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1665:segment 5297 1665 128=-72:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1793:segment 5297 1793 128=24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1921:segment 5297 1921 128=32:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2049:segment 5297 2049 128=16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2177:segment 5297 2177 128=-36:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2305:segment 5297 2305 128=-16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2433:segment 5297 2433 128=-60:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2561:segment 5297 2561 88=24:=by decide +kernel
private theorem combine {b s n m:ℕ} {x y:ℤ} (h:segment b s n=x) (k:segment b (s+n) m=y):segment b s (n+m)=x+y:=by rw [segment_split,h,k]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 120000000 in
theorem value:twist 5297=128:=by
  have h:segment 5297 1 (5297/2)=64:=combine block1 (combine block129 (combine block257 (combine block385 (combine block513 (combine block641 (combine block769 (combine block897 (combine block1025 (combine block1153 (combine block1281 (combine block1409 (combine block1537 (combine block1665 (combine block1793 (combine block1921 (combine block2049 (combine block2177 (combine block2305 (combine block2433 (block2561))))))))))))))))))))
  rw [half_twist (by decide) (by decide),h] <;> decide
end Value5297
namespace Value5393
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1:segment 5393 1 128=8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block129:segment 5393 129 128=76:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block257:segment 5393 257 128=8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block385:segment 5393 385 128=12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block513:segment 5393 513 128=84:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block641:segment 5393 641 128=20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block769:segment 5393 769 128=-12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block897:segment 5393 897 128=-24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1025:segment 5393 1025 128=-80:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1153:segment 5393 1153 128=-76:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1281:segment 5393 1281 128=36:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1409:segment 5393 1409 128=-32:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1537:segment 5393 1537 128=24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1665:segment 5393 1665 128=-16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1793:segment 5393 1793 128=44:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1921:segment 5393 1921 128=-8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2049:segment 5393 2049 128=72:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2177:segment 5393 2177 128=-20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2305:segment 5393 2305 128=-16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2433:segment 5393 2433 128=-76:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2561:segment 5393 2561 128=52:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2689:segment 5393 2689 8=-12:=by decide +kernel
private theorem combine {b s n m:ℕ} {x y:ℤ} (h:segment b s n=x) (k:segment b (s+n) m=y):segment b s (n+m)=x+y:=by rw [segment_split,h,k]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 120000000 in
theorem value:twist 5393=128:=by
  have h:segment 5393 1 (5393/2)=64:=combine block1 (combine block129 (combine block257 (combine block385 (combine block513 (combine block641 (combine block769 (combine block897 (combine block1025 (combine block1153 (combine block1281 (combine block1409 (combine block1537 (combine block1665 (combine block1793 (combine block1921 (combine block2049 (combine block2177 (combine block2305 (combine block2433 (combine block2561 (block2689)))))))))))))))))))))
  rw [half_twist (by decide) (by decide),h] <;> decide
end Value5393
namespace Value5417
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1:segment 5417 1 128=60:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block129:segment 5417 129 128=-24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block257:segment 5417 257 128=48:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block385:segment 5417 385 128=40:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block513:segment 5417 513 128=20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block641:segment 5417 641 128=-36:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block769:segment 5417 769 128=-20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block897:segment 5417 897 128=4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1025:segment 5417 1025 128=8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1153:segment 5417 1153 128=-8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1281:segment 5417 1281 128=-28:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1409:segment 5417 1409 128=80:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1537:segment 5417 1537 128=60:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1665:segment 5417 1665 128=48:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1793:segment 5417 1793 128=-40:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1921:segment 5417 1921 128=20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2049:segment 5417 2049 128=0:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2177:segment 5417 2177 128=-48:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2305:segment 5417 2305 128=32:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2433:segment 5417 2433 128=-36:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2561:segment 5417 2561 128=-32:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2689:segment 5417 2689 20=-4:=by decide +kernel
private theorem combine {b s n m:ℕ} {x y:ℤ} (h:segment b s n=x) (k:segment b (s+n) m=y):segment b s (n+m)=x+y:=by rw [segment_split,h,k]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 120000000 in
theorem value:twist 5417=288:=by
  have h:segment 5417 1 (5417/2)=144:=combine block1 (combine block129 (combine block257 (combine block385 (combine block513 (combine block641 (combine block769 (combine block897 (combine block1025 (combine block1153 (combine block1281 (combine block1409 (combine block1537 (combine block1665 (combine block1793 (combine block1921 (combine block2049 (combine block2177 (combine block2305 (combine block2433 (combine block2561 (block2689)))))))))))))))))))))
  rw [half_twist (by decide) (by decide),h] <;> decide
end Value5417
namespace Value5441
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1:segment 5441 1 128=56:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block129:segment 5441 129 128=-4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block257:segment 5441 257 128=8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block385:segment 5441 385 128=-28:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block513:segment 5441 513 128=72:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block641:segment 5441 641 128=12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block769:segment 5441 769 128=24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block897:segment 5441 897 128=-40:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1025:segment 5441 1025 128=48:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1153:segment 5441 1153 128=-24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1281:segment 5441 1281 128=-8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1409:segment 5441 1409 128=0:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1537:segment 5441 1537 128=16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1665:segment 5441 1665 128=-32:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1793:segment 5441 1793 128=16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1921:segment 5441 1921 128=36:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2049:segment 5441 2049 128=8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2177:segment 5441 2177 128=12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2305:segment 5441 2305 128=-44:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2433:segment 5441 2433 128=72:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2561:segment 5441 2561 128=52:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2689:segment 5441 2689 32=4:=by decide +kernel
private theorem combine {b s n m:ℕ} {x y:ℤ} (h:segment b s n=x) (k:segment b (s+n) m=y):segment b s (n+m)=x+y:=by rw [segment_split,h,k]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 120000000 in
theorem value:twist 5441=512:=by
  have h:segment 5441 1 (5441/2)=256:=combine block1 (combine block129 (combine block257 (combine block385 (combine block513 (combine block641 (combine block769 (combine block897 (combine block1025 (combine block1153 (combine block1281 (combine block1409 (combine block1537 (combine block1665 (combine block1793 (combine block1921 (combine block2049 (combine block2177 (combine block2305 (combine block2433 (combine block2561 (block2689)))))))))))))))))))))
  rw [half_twist (by decide) (by decide),h] <;> decide
end Value5441
namespace Value5449
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1:segment 5449 1 128=84:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block129:segment 5449 129 128=-92:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block257:segment 5449 257 128=68:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block385:segment 5449 385 128=-44:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block513:segment 5449 513 128=-16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block641:segment 5449 641 128=48:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block769:segment 5449 769 128=-24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block897:segment 5449 897 128=44:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1025:segment 5449 1025 128=-4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1153:segment 5449 1153 128=-4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1281:segment 5449 1281 128=-32:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1409:segment 5449 1409 128=-20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1537:segment 5449 1537 128=64:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1665:segment 5449 1665 128=80:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1793:segment 5449 1793 128=24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1921:segment 5449 1921 128=52:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2049:segment 5449 2049 128=-8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2177:segment 5449 2177 128=-60:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2305:segment 5449 2305 128=44:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2433:segment 5449 2433 128=16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2561:segment 5449 2561 128=-64:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2689:segment 5449 2689 36=-12:=by decide +kernel
private theorem combine {b s n m:ℕ} {x y:ℤ} (h:segment b s n=x) (k:segment b (s+n) m=y):segment b s (n+m)=x+y:=by rw [segment_split,h,k]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 120000000 in
theorem value:twist 5449=288:=by
  have h:segment 5449 1 (5449/2)=144:=combine block1 (combine block129 (combine block257 (combine block385 (combine block513 (combine block641 (combine block769 (combine block897 (combine block1025 (combine block1153 (combine block1281 (combine block1409 (combine block1537 (combine block1665 (combine block1793 (combine block1921 (combine block2049 (combine block2177 (combine block2305 (combine block2433 (combine block2561 (block2689)))))))))))))))))))))
  rw [half_twist (by decide) (by decide),h] <;> decide
end Value5449
namespace Value5521
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1:segment 5521 1 128=4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block129:segment 5521 129 128=100:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block257:segment 5521 257 128=-32:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block385:segment 5521 385 128=68:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block513:segment 5521 513 128=-32:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block641:segment 5521 641 128=104:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block769:segment 5521 769 128=-56:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block897:segment 5521 897 128=-4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1025:segment 5521 1025 128=-12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1153:segment 5521 1153 128=-40:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1281:segment 5521 1281 128=-16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1409:segment 5521 1409 128=-68:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1537:segment 5521 1537 128=16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1665:segment 5521 1665 128=-20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1793:segment 5521 1793 128=44:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1921:segment 5521 1921 128=12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2049:segment 5521 2049 128=60:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2177:segment 5521 2177 128=-48:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2305:segment 5521 2305 128=16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2433:segment 5521 2433 128=48:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2561:segment 5521 2561 128=-48:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2689:segment 5521 2689 72=-32:=by decide +kernel
private theorem combine {b s n m:ℕ} {x y:ℤ} (h:segment b s n=x) (k:segment b (s+n) m=y):segment b s (n+m)=x+y:=by rw [segment_split,h,k]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 120000000 in
theorem value:twist 5521=128:=by
  have h:segment 5521 1 (5521/2)=64:=combine block1 (combine block129 (combine block257 (combine block385 (combine block513 (combine block641 (combine block769 (combine block897 (combine block1025 (combine block1153 (combine block1281 (combine block1409 (combine block1537 (combine block1665 (combine block1793 (combine block1921 (combine block2049 (combine block2177 (combine block2305 (combine block2433 (combine block2561 (block2689)))))))))))))))))))))
  rw [half_twist (by decide) (by decide),h] <;> decide
end Value5521
namespace Value5569
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1:segment 5569 1 128=80:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block129:segment 5569 129 128=8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block257:segment 5569 257 128=-56:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block385:segment 5569 385 128=-8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block513:segment 5569 513 128=64:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block641:segment 5569 641 128=20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block769:segment 5569 769 128=64:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block897:segment 5569 897 128=20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1025:segment 5569 1025 128=44:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1153:segment 5569 1153 128=-140:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1281:segment 5569 1281 128=0:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1409:segment 5569 1409 128=84:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1537:segment 5569 1537 128=-24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1665:segment 5569 1665 128=72:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1793:segment 5569 1793 128=-24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1921:segment 5569 1921 128=-24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2049:segment 5569 2049 128=-12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2177:segment 5569 2177 128=-32:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2305:segment 5569 2305 128=56:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2433:segment 5569 2433 128=-28:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2561:segment 5569 2561 128=60:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2689:segment 5569 2689 96=32:=by decide +kernel
private theorem combine {b s n m:ℕ} {x y:ℤ} (h:segment b s n=x) (k:segment b (s+n) m=y):segment b s (n+m)=x+y:=by rw [segment_split,h,k]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 120000000 in
theorem value:twist 5569=512:=by
  have h:segment 5569 1 (5569/2)=256:=combine block1 (combine block129 (combine block257 (combine block385 (combine block513 (combine block641 (combine block769 (combine block897 (combine block1025 (combine block1153 (combine block1281 (combine block1409 (combine block1537 (combine block1665 (combine block1793 (combine block1921 (combine block2049 (combine block2177 (combine block2305 (combine block2433 (combine block2561 (block2689)))))))))))))))))))))
  rw [half_twist (by decide) (by decide),h] <;> decide
end Value5569
namespace Value5641
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1:segment 5641 1 128=84:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block129:segment 5641 129 128=40:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block257:segment 5641 257 128=-36:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block385:segment 5641 385 128=-44:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block513:segment 5641 513 128=12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block641:segment 5641 641 128=24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block769:segment 5641 769 128=-32:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block897:segment 5641 897 128=-56:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1025:segment 5641 1025 128=-36:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1153:segment 5641 1153 128=-56:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1281:segment 5641 1281 128=68:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1409:segment 5641 1409 128=-20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1537:segment 5641 1537 128=16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1665:segment 5641 1665 128=16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1793:segment 5641 1793 128=-12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1921:segment 5641 1921 128=20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2049:segment 5641 2049 128=24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2177:segment 5641 2177 128=56:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2305:segment 5641 2305 128=-4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2433:segment 5641 2433 128=-16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2561:segment 5641 2561 128=-32:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2689:segment 5641 2689 128=4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2817:segment 5641 2817 4=-4:=by decide +kernel
private theorem combine {b s n m:ℕ} {x y:ℤ} (h:segment b s n=x) (k:segment b (s+n) m=y):segment b s (n+m)=x+y:=by rw [segment_split,h,k]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 120000000 in
theorem value:twist 5641=32:=by
  have h:segment 5641 1 (5641/2)=16:=combine block1 (combine block129 (combine block257 (combine block385 (combine block513 (combine block641 (combine block769 (combine block897 (combine block1025 (combine block1153 (combine block1281 (combine block1409 (combine block1537 (combine block1665 (combine block1793 (combine block1921 (combine block2049 (combine block2177 (combine block2305 (combine block2433 (combine block2561 (combine block2689 (block2817))))))))))))))))))))))
  rw [half_twist (by decide) (by decide),h] <;> decide
end Value5641
namespace Value5657
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1:segment 5657 1 128=4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block129:segment 5657 129 128=0:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block257:segment 5657 257 128=20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block385:segment 5657 385 128=4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block513:segment 5657 513 128=4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block641:segment 5657 641 128=-24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block769:segment 5657 769 128=-32:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block897:segment 5657 897 128=-32:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1025:segment 5657 1025 128=-8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1153:segment 5657 1153 128=-8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1281:segment 5657 1281 128=4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1409:segment 5657 1409 128=24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1537:segment 5657 1537 128=-4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1665:segment 5657 1665 128=80:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1793:segment 5657 1793 128=8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1921:segment 5657 1921 128=40:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2049:segment 5657 2049 128=44:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2177:segment 5657 2177 128=28:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2305:segment 5657 2305 128=-16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2433:segment 5657 2433 128=-8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2561:segment 5657 2561 128=-36:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2689:segment 5657 2689 128=52:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2817:segment 5657 2817 12=0:=by decide +kernel
private theorem combine {b s n m:ℕ} {x y:ℤ} (h:segment b s n=x) (k:segment b (s+n) m=y):segment b s (n+m)=x+y:=by rw [segment_split,h,k]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 120000000 in
theorem value:twist 5657=288:=by
  have h:segment 5657 1 (5657/2)=144:=combine block1 (combine block129 (combine block257 (combine block385 (combine block513 (combine block641 (combine block769 (combine block897 (combine block1025 (combine block1153 (combine block1281 (combine block1409 (combine block1537 (combine block1665 (combine block1793 (combine block1921 (combine block2049 (combine block2177 (combine block2305 (combine block2433 (combine block2561 (combine block2689 (block2817))))))))))))))))))))))
  rw [half_twist (by decide) (by decide),h] <;> decide
end Value5657
namespace Value5689
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1:segment 5689 1 128=12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block129:segment 5689 129 128=96:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block257:segment 5689 257 128=-40:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block385:segment 5689 385 128=-8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block513:segment 5689 513 128=-12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block641:segment 5689 641 128=8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block769:segment 5689 769 128=-16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block897:segment 5689 897 128=12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1025:segment 5689 1025 128=56:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1153:segment 5689 1153 128=-24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1281:segment 5689 1281 128=-76:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1409:segment 5689 1409 128=80:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1537:segment 5689 1537 128=-16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1665:segment 5689 1665 128=-32:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1793:segment 5689 1793 128=20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1921:segment 5689 1921 128=20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2049:segment 5689 2049 128=-20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2177:segment 5689 2177 128=-36:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2305:segment 5689 2305 128=-20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2433:segment 5689 2433 128=-4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2561:segment 5689 2561 128=128:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2689:segment 5689 2689 128=-20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2817:segment 5689 2817 28=36:=by decide +kernel
private theorem combine {b s n m:ℕ} {x y:ℤ} (h:segment b s n=x) (k:segment b (s+n) m=y):segment b s (n+m)=x+y:=by rw [segment_split,h,k]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 120000000 in
theorem value:twist 5689=288:=by
  have h:segment 5689 1 (5689/2)=144:=combine block1 (combine block129 (combine block257 (combine block385 (combine block513 (combine block641 (combine block769 (combine block897 (combine block1025 (combine block1153 (combine block1281 (combine block1409 (combine block1537 (combine block1665 (combine block1793 (combine block1921 (combine block2049 (combine block2177 (combine block2305 (combine block2433 (combine block2561 (combine block2689 (block2817))))))))))))))))))))))
  rw [half_twist (by decide) (by decide),h] <;> decide
end Value5689
namespace Value5737
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1:segment 5737 1 128=84:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block129:segment 5737 129 128=12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block257:segment 5737 257 128=-24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block385:segment 5737 385 128=-36:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block513:segment 5737 513 128=-8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block641:segment 5737 641 128=-36:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block769:segment 5737 769 128=56:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block897:segment 5737 897 128=8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1025:segment 5737 1025 128=-24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1153:segment 5737 1153 128=-24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1281:segment 5737 1281 128=-52:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1409:segment 5737 1409 128=8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1537:segment 5737 1537 128=-32:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1665:segment 5737 1665 128=-48:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1793:segment 5737 1793 128=36:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1921:segment 5737 1921 128=-84:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2049:segment 5737 2049 128=56:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2177:segment 5737 2177 128=76:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2305:segment 5737 2305 128=8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2433:segment 5737 2433 128=0:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2561:segment 5737 2561 128=8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2689:segment 5737 2689 128=12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2817:segment 5737 2817 52=20:=by decide +kernel
private theorem combine {b s n m:ℕ} {x y:ℤ} (h:segment b s n=x) (k:segment b (s+n) m=y):segment b s (n+m)=x+y:=by rw [segment_split,h,k]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 120000000 in
theorem value:twist 5737=32:=by
  have h:segment 5737 1 (5737/2)=16:=combine block1 (combine block129 (combine block257 (combine block385 (combine block513 (combine block641 (combine block769 (combine block897 (combine block1025 (combine block1153 (combine block1281 (combine block1409 (combine block1537 (combine block1665 (combine block1793 (combine block1921 (combine block2049 (combine block2177 (combine block2305 (combine block2433 (combine block2561 (combine block2689 (block2817))))))))))))))))))))))
  rw [half_twist (by decide) (by decide),h] <;> decide
end Value5737
namespace Value5801
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1:segment 5801 1 128=52:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block129:segment 5801 129 128=-48:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block257:segment 5801 257 128=8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block385:segment 5801 385 128=40:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block513:segment 5801 513 128=24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block641:segment 5801 641 128=36:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block769:segment 5801 769 128=-40:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block897:segment 5801 897 128=20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1025:segment 5801 1025 128=32:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1153:segment 5801 1153 128=-4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1281:segment 5801 1281 128=-8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1409:segment 5801 1409 128=-52:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1537:segment 5801 1537 128=16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1665:segment 5801 1665 128=-8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1793:segment 5801 1793 128=-60:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1921:segment 5801 1921 128=60:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2049:segment 5801 2049 128=20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2177:segment 5801 2177 128=-24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2305:segment 5801 2305 128=-4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2433:segment 5801 2433 128=40:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2561:segment 5801 2561 128=-24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2689:segment 5801 2689 128=-60:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2817:segment 5801 2817 84=0:=by decide +kernel
private theorem combine {b s n m:ℕ} {x y:ℤ} (h:segment b s n=x) (k:segment b (s+n) m=y):segment b s (n+m)=x+y:=by rw [segment_split,h,k]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 120000000 in
theorem value:twist 5801=32:=by
  have h:segment 5801 1 (5801/2)=16:=combine block1 (combine block129 (combine block257 (combine block385 (combine block513 (combine block641 (combine block769 (combine block897 (combine block1025 (combine block1153 (combine block1281 (combine block1409 (combine block1537 (combine block1665 (combine block1793 (combine block1921 (combine block2049 (combine block2177 (combine block2305 (combine block2433 (combine block2561 (combine block2689 (block2817))))))))))))))))))))))
  rw [half_twist (by decide) (by decide),h] <;> decide
end Value5801
namespace Value5849
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1:segment 5849 1 128=16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block129:segment 5849 129 128=8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block257:segment 5849 257 128=-60:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block385:segment 5849 385 128=16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block513:segment 5849 513 128=-48:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block641:segment 5849 641 128=-16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block769:segment 5849 769 128=20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block897:segment 5849 897 128=-24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1025:segment 5849 1025 128=-108:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1153:segment 5849 1153 128=68:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1281:segment 5849 1281 128=-12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1409:segment 5849 1409 128=36:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1537:segment 5849 1537 128=0:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1665:segment 5849 1665 128=-8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1793:segment 5849 1793 128=36:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1921:segment 5849 1921 128=48:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2049:segment 5849 2049 128=48:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2177:segment 5849 2177 128=4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2305:segment 5849 2305 128=-24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2433:segment 5849 2433 128=52:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2561:segment 5849 2561 128=-44:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2689:segment 5849 2689 128=4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2817:segment 5849 2817 108=4:=by decide +kernel
private theorem combine {b s n m:ℕ} {x y:ℤ} (h:segment b s n=x) (k:segment b (s+n) m=y):segment b s (n+m)=x+y:=by rw [segment_split,h,k]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 120000000 in
theorem value:twist 5849=32:=by
  have h:segment 5849 1 (5849/2)=16:=combine block1 (combine block129 (combine block257 (combine block385 (combine block513 (combine block641 (combine block769 (combine block897 (combine block1025 (combine block1153 (combine block1281 (combine block1409 (combine block1537 (combine block1665 (combine block1793 (combine block1921 (combine block2049 (combine block2177 (combine block2305 (combine block2433 (combine block2561 (combine block2689 (block2817))))))))))))))))))))))
  rw [half_twist (by decide) (by decide),h] <;> decide
end Value5849
namespace Value5857
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1:segment 5857 1 128=36:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block129:segment 5857 129 128=120:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block257:segment 5857 257 128=64:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block385:segment 5857 385 128=64:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block513:segment 5857 513 128=8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block641:segment 5857 641 128=0:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block769:segment 5857 769 128=-52:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block897:segment 5857 897 128=32:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1025:segment 5857 1025 128=-100:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1153:segment 5857 1153 128=-20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1281:segment 5857 1281 128=-68:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1409:segment 5857 1409 128=-12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1537:segment 5857 1537 128=20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1665:segment 5857 1665 128=92:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1793:segment 5857 1793 128=-28:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1921:segment 5857 1921 128=-36:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2049:segment 5857 2049 128=-12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2177:segment 5857 2177 128=24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2305:segment 5857 2305 128=8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2433:segment 5857 2433 128=124:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2561:segment 5857 2561 128=-4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2689:segment 5857 2689 128=-12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2817:segment 5857 2817 112=8:=by decide +kernel
private theorem combine {b s n m:ℕ} {x y:ℤ} (h:segment b s n=x) (k:segment b (s+n) m=y):segment b s (n+m)=x+y:=by rw [segment_split,h,k]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 120000000 in
theorem value:twist 5857=512:=by
  have h:segment 5857 1 (5857/2)=256:=combine block1 (combine block129 (combine block257 (combine block385 (combine block513 (combine block641 (combine block769 (combine block897 (combine block1025 (combine block1153 (combine block1281 (combine block1409 (combine block1537 (combine block1665 (combine block1793 (combine block1921 (combine block2049 (combine block2177 (combine block2305 (combine block2433 (combine block2561 (combine block2689 (block2817))))))))))))))))))))))
  rw [half_twist (by decide) (by decide),h] <;> decide
end Value5857
namespace Value5881
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1:segment 5881 1 128=72:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block129:segment 5881 129 128=0:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block257:segment 5881 257 128=44:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block385:segment 5881 385 128=48:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block513:segment 5881 513 128=32:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block641:segment 5881 641 128=-8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block769:segment 5881 769 128=64:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block897:segment 5881 897 128=52:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1025:segment 5881 1025 128=-44:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1153:segment 5881 1153 128=40:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1281:segment 5881 1281 128=68:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1409:segment 5881 1409 128=-12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1537:segment 5881 1537 128=32:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1665:segment 5881 1665 128=32:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1793:segment 5881 1793 128=92:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1921:segment 5881 1921 128=24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2049:segment 5881 2049 128=52:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2177:segment 5881 2177 128=32:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2305:segment 5881 2305 128=32:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2433:segment 5881 2433 128=8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2561:segment 5881 2561 128=44:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2689:segment 5881 2689 128=76:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2817:segment 5881 2817 124=4:=by decide +kernel
private theorem combine {b s n m:ℕ} {x y:ℤ} (h:segment b s n=x) (k:segment b (s+n) m=y):segment b s (n+m)=x+y:=by rw [segment_split,h,k]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 120000000 in
theorem value:twist 5881=1568:=by
  have h:segment 5881 1 (5881/2)=784:=combine block1 (combine block129 (combine block257 (combine block385 (combine block513 (combine block641 (combine block769 (combine block897 (combine block1025 (combine block1153 (combine block1281 (combine block1409 (combine block1537 (combine block1665 (combine block1793 (combine block1921 (combine block2049 (combine block2177 (combine block2305 (combine block2433 (combine block2561 (combine block2689 (block2817))))))))))))))))))))))
  rw [half_twist (by decide) (by decide),h] <;> decide
end Value5881
namespace Value5897
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1:segment 5897 1 128=-28:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block129:segment 5897 129 128=-20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block257:segment 5897 257 128=16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block385:segment 5897 385 128=-24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block513:segment 5897 513 128=20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block641:segment 5897 641 128=48:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block769:segment 5897 769 128=-60:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block897:segment 5897 897 128=-16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1025:segment 5897 1025 128=-12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1153:segment 5897 1153 128=20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1281:segment 5897 1281 128=-32:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1409:segment 5897 1409 128=-20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1537:segment 5897 1537 128=-4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1665:segment 5897 1665 128=32:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1793:segment 5897 1793 128=52:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1921:segment 5897 1921 128=16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2049:segment 5897 2049 128=-48:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2177:segment 5897 2177 128=-16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2305:segment 5897 2305 128=16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2433:segment 5897 2433 128=72:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2561:segment 5897 2561 128=88:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2689:segment 5897 2689 128=-88:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2817:segment 5897 2817 128=0:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2945:segment 5897 2945 4=4:=by decide +kernel
private theorem combine {b s n m:ℕ} {x y:ℤ} (h:segment b s n=x) (k:segment b (s+n) m=y):segment b s (n+m)=x+y:=by rw [segment_split,h,k]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 120000000 in
theorem value:twist 5897=32:=by
  have h:segment 5897 1 (5897/2)=16:=combine block1 (combine block129 (combine block257 (combine block385 (combine block513 (combine block641 (combine block769 (combine block897 (combine block1025 (combine block1153 (combine block1281 (combine block1409 (combine block1537 (combine block1665 (combine block1793 (combine block1921 (combine block2049 (combine block2177 (combine block2305 (combine block2433 (combine block2561 (combine block2689 (combine block2817 (block2945)))))))))))))))))))))))
  rw [half_twist (by decide) (by decide),h] <;> decide
end Value5897
namespace Value5953
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1:segment 5953 1 128=12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block129:segment 5953 129 128=16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block257:segment 5953 257 128=0:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block385:segment 5953 385 128=-60:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block513:segment 5953 513 128=-12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block641:segment 5953 641 128=72:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block769:segment 5953 769 128=-60:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block897:segment 5953 897 128=-12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1025:segment 5953 1025 128=-48:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1153:segment 5953 1153 128=-12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1281:segment 5953 1281 128=-4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1409:segment 5953 1409 128=20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1537:segment 5953 1537 128=-24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1665:segment 5953 1665 128=72:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1793:segment 5953 1793 128=-20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1921:segment 5953 1921 128=-28:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2049:segment 5953 2049 128=48:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2177:segment 5953 2177 128=16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2305:segment 5953 2305 128=-4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2433:segment 5953 2433 128=36:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2561:segment 5953 2561 128=32:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2689:segment 5953 2689 128=32:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2817:segment 5953 2817 128=16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2945:segment 5953 2945 32=-24:=by decide +kernel
private theorem combine {b s n m:ℕ} {x y:ℤ} (h:segment b s n=x) (k:segment b (s+n) m=y):segment b s (n+m)=x+y:=by rw [segment_split,h,k]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 120000000 in
theorem value:twist 5953=128:=by
  have h:segment 5953 1 (5953/2)=64:=combine block1 (combine block129 (combine block257 (combine block385 (combine block513 (combine block641 (combine block769 (combine block897 (combine block1025 (combine block1153 (combine block1281 (combine block1409 (combine block1537 (combine block1665 (combine block1793 (combine block1921 (combine block2049 (combine block2177 (combine block2305 (combine block2433 (combine block2561 (combine block2689 (combine block2817 (block2945)))))))))))))))))))))))
  rw [half_twist (by decide) (by decide),h] <;> decide
end Value5953
namespace Value6073
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1:segment 6073 1 128=56:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block129:segment 6073 129 128=12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block257:segment 6073 257 128=28:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block385:segment 6073 385 128=4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block513:segment 6073 513 128=-92:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block641:segment 6073 641 128=12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block769:segment 6073 769 128=4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block897:segment 6073 897 128=32:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1025:segment 6073 1025 128=-28:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1153:segment 6073 1153 128=4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1281:segment 6073 1281 128=-48:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1409:segment 6073 1409 128=8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1537:segment 6073 1537 128=36:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1665:segment 6073 1665 128=-52:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1793:segment 6073 1793 128=-16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1921:segment 6073 1921 128=-16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2049:segment 6073 2049 128=52:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2177:segment 6073 2177 128=24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2305:segment 6073 2305 128=84:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2433:segment 6073 2433 128=-24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2561:segment 6073 2561 128=16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2689:segment 6073 2689 128=40:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2817:segment 6073 2817 128=-4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2945:segment 6073 2945 92=12:=by decide +kernel
private theorem combine {b s n m:ℕ} {x y:ℤ} (h:segment b s n=x) (k:segment b (s+n) m=y):segment b s (n+m)=x+y:=by rw [segment_split,h,k]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 120000000 in
theorem value:twist 6073=288:=by
  have h:segment 6073 1 (6073/2)=144:=combine block1 (combine block129 (combine block257 (combine block385 (combine block513 (combine block641 (combine block769 (combine block897 (combine block1025 (combine block1153 (combine block1281 (combine block1409 (combine block1537 (combine block1665 (combine block1793 (combine block1921 (combine block2049 (combine block2177 (combine block2305 (combine block2433 (combine block2561 (combine block2689 (combine block2817 (block2945)))))))))))))))))))))))
  rw [half_twist (by decide) (by decide),h] <;> decide
end Value6073
namespace Value6089
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1:segment 6089 1 128=0:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block129:segment 6089 129 128=0:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block257:segment 6089 257 128=112:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block385:segment 6089 385 128=-40:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block513:segment 6089 513 128=28:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block641:segment 6089 641 128=44:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block769:segment 6089 769 128=-52:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block897:segment 6089 897 128=-32:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1025:segment 6089 1025 128=-12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1153:segment 6089 1153 128=68:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1281:segment 6089 1281 128=-64:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1409:segment 6089 1409 128=48:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1537:segment 6089 1537 128=-52:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1665:segment 6089 1665 128=8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1793:segment 6089 1793 128=36:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1921:segment 6089 1921 128=-32:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2049:segment 6089 2049 128=-16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2177:segment 6089 2177 128=-28:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2305:segment 6089 2305 128=-72:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2433:segment 6089 2433 128=40:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2561:segment 6089 2561 128=4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2689:segment 6089 2689 128=44:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2817:segment 6089 2817 128=-8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2945:segment 6089 2945 100=-8:=by decide +kernel
private theorem combine {b s n m:ℕ} {x y:ℤ} (h:segment b s n=x) (k:segment b (s+n) m=y):segment b s (n+m)=x+y:=by rw [segment_split,h,k]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 120000000 in
theorem value:twist 6089=32:=by
  have h:segment 6089 1 (6089/2)=16:=combine block1 (combine block129 (combine block257 (combine block385 (combine block513 (combine block641 (combine block769 (combine block897 (combine block1025 (combine block1153 (combine block1281 (combine block1409 (combine block1537 (combine block1665 (combine block1793 (combine block1921 (combine block2049 (combine block2177 (combine block2305 (combine block2433 (combine block2561 (combine block2689 (combine block2817 (block2945)))))))))))))))))))))))
  rw [half_twist (by decide) (by decide),h] <;> decide
end Value6089
namespace Value6113
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1:segment 6113 1 128=16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block129:segment 6113 129 128=-36:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block257:segment 6113 257 128=-16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block385:segment 6113 385 128=92:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block513:segment 6113 513 128=-40:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block641:segment 6113 641 128=60:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block769:segment 6113 769 128=56:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block897:segment 6113 897 128=32:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1025:segment 6113 1025 128=-12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1153:segment 6113 1153 128=0:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1281:segment 6113 1281 128=-60:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1409:segment 6113 1409 128=56:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1537:segment 6113 1537 128=24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1665:segment 6113 1665 128=16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1793:segment 6113 1793 128=-108:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1921:segment 6113 1921 128=44:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2049:segment 6113 2049 128=0:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2177:segment 6113 2177 128=84:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2305:segment 6113 2305 128=-16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2433:segment 6113 2433 128=-20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2561:segment 6113 2561 128=-100:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2689:segment 6113 2689 128=-20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2817:segment 6113 2817 128=-36:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2945:segment 6113 2945 112=48:=by decide +kernel
private theorem combine {b s n m:ℕ} {x y:ℤ} (h:segment b s n=x) (k:segment b (s+n) m=y):segment b s (n+m)=x+y:=by rw [segment_split,h,k]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 120000000 in
theorem value:twist 6113=128:=by
  have h:segment 6113 1 (6113/2)=64:=combine block1 (combine block129 (combine block257 (combine block385 (combine block513 (combine block641 (combine block769 (combine block897 (combine block1025 (combine block1153 (combine block1281 (combine block1409 (combine block1537 (combine block1665 (combine block1793 (combine block1921 (combine block2049 (combine block2177 (combine block2305 (combine block2433 (combine block2561 (combine block2689 (combine block2817 (block2945)))))))))))))))))))))))
  rw [half_twist (by decide) (by decide),h] <;> decide
end Value6113
namespace Value6121
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1:segment 6121 1 128=-20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block129:segment 6121 129 128=56:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block257:segment 6121 257 128=-36:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block385:segment 6121 385 128=-32:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block513:segment 6121 513 128=-36:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block641:segment 6121 641 128=8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block769:segment 6121 769 128=-72:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block897:segment 6121 897 128=36:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1025:segment 6121 1025 128=20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1153:segment 6121 1153 128=12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1281:segment 6121 1281 128=76:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1409:segment 6121 1409 128=-36:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1537:segment 6121 1537 128=48:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1665:segment 6121 1665 128=16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1793:segment 6121 1793 128=-32:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1921:segment 6121 1921 128=-16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2049:segment 6121 2049 128=4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2177:segment 6121 2177 128=20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2305:segment 6121 2305 128=24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2433:segment 6121 2433 128=40:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2561:segment 6121 2561 128=12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2689:segment 6121 2689 128=-20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2817:segment 6121 2817 128=-36:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2945:segment 6121 2945 116=-20:=by decide +kernel
private theorem combine {b s n m:ℕ} {x y:ℤ} (h:segment b s n=x) (k:segment b (s+n) m=y):segment b s (n+m)=x+y:=by rw [segment_split,h,k]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 120000000 in
theorem value:twist 6121=32:=by
  have h:segment 6121 1 (6121/2)=16:=combine block1 (combine block129 (combine block257 (combine block385 (combine block513 (combine block641 (combine block769 (combine block897 (combine block1025 (combine block1153 (combine block1281 (combine block1409 (combine block1537 (combine block1665 (combine block1793 (combine block1921 (combine block2049 (combine block2177 (combine block2305 (combine block2433 (combine block2561 (combine block2689 (combine block2817 (block2945)))))))))))))))))))))))
  rw [half_twist (by decide) (by decide),h] <;> decide
end Value6121
namespace Value6217
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1:segment 6217 1 128=68:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block129:segment 6217 129 128=40:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block257:segment 6217 257 128=24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block385:segment 6217 385 128=4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block513:segment 6217 513 128=12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block641:segment 6217 641 128=-28:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block769:segment 6217 769 128=12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block897:segment 6217 897 128=24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1025:segment 6217 1025 128=-136:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1153:segment 6217 1153 128=28:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1281:segment 6217 1281 128=-8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1409:segment 6217 1409 128=52:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1537:segment 6217 1537 128=-56:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1665:segment 6217 1665 128=-36:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1793:segment 6217 1793 128=24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1921:segment 6217 1921 128=-100:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2049:segment 6217 2049 128=-16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2177:segment 6217 2177 128=44:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2305:segment 6217 2305 128=12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2433:segment 6217 2433 128=4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2561:segment 6217 2561 128=24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2689:segment 6217 2689 128=-44:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2817:segment 6217 2817 128=72:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2945:segment 6217 2945 128=20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3073:segment 6217 3073 36=-24:=by decide +kernel
private theorem combine {b s n m:ℕ} {x y:ℤ} (h:segment b s n=x) (k:segment b (s+n) m=y):segment b s (n+m)=x+y:=by rw [segment_split,h,k]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 120000000 in
theorem value:twist 6217=32:=by
  have h:segment 6217 1 (6217/2)=16:=combine block1 (combine block129 (combine block257 (combine block385 (combine block513 (combine block641 (combine block769 (combine block897 (combine block1025 (combine block1153 (combine block1281 (combine block1409 (combine block1537 (combine block1665 (combine block1793 (combine block1921 (combine block2049 (combine block2177 (combine block2305 (combine block2433 (combine block2561 (combine block2689 (combine block2817 (combine block2945 (block3073))))))))))))))))))))))))
  rw [half_twist (by decide) (by decide),h] <;> decide
end Value6217
namespace Value6257
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1:segment 6257 1 128=44:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block129:segment 6257 129 128=-48:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block257:segment 6257 257 128=80:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block385:segment 6257 385 128=44:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block513:segment 6257 513 128=24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block641:segment 6257 641 128=28:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block769:segment 6257 769 128=-4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block897:segment 6257 897 128=8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1025:segment 6257 1025 128=-76:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1153:segment 6257 1153 128=-24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1281:segment 6257 1281 128=-52:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1409:segment 6257 1409 128=40:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1537:segment 6257 1537 128=0:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1665:segment 6257 1665 128=12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1793:segment 6257 1793 128=84:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1921:segment 6257 1921 128=-4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2049:segment 6257 2049 128=40:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2177:segment 6257 2177 128=-4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2305:segment 6257 2305 128=8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2433:segment 6257 2433 128=40:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2561:segment 6257 2561 128=-40:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2689:segment 6257 2689 128=-32:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2817:segment 6257 2817 128=-44:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2945:segment 6257 2945 128=-60:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3073:segment 6257 3073 56=0:=by decide +kernel
private theorem combine {b s n m:ℕ} {x y:ℤ} (h:segment b s n=x) (k:segment b (s+n) m=y):segment b s (n+m)=x+y:=by rw [segment_split,h,k]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 120000000 in
theorem value:twist 6257=128:=by
  have h:segment 6257 1 (6257/2)=64:=combine block1 (combine block129 (combine block257 (combine block385 (combine block513 (combine block641 (combine block769 (combine block897 (combine block1025 (combine block1153 (combine block1281 (combine block1409 (combine block1537 (combine block1665 (combine block1793 (combine block1921 (combine block2049 (combine block2177 (combine block2305 (combine block2433 (combine block2561 (combine block2689 (combine block2817 (combine block2945 (block3073))))))))))))))))))))))))
  rw [half_twist (by decide) (by decide),h] <;> decide
end Value6257
namespace Value6329
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1:segment 6329 1 128=48:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block129:segment 6329 129 128=-36:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block257:segment 6329 257 128=-40:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block385:segment 6329 385 128=44:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block513:segment 6329 513 128=80:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block641:segment 6329 641 128=-48:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block769:segment 6329 769 128=52:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block897:segment 6329 897 128=28:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1025:segment 6329 1025 128=32:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1153:segment 6329 1153 128=-36:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1281:segment 6329 1281 128=-68:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1409:segment 6329 1409 128=-60:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1537:segment 6329 1537 128=0:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1665:segment 6329 1665 128=52:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1793:segment 6329 1793 128=0:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1921:segment 6329 1921 128=0:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2049:segment 6329 2049 128=36:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2177:segment 6329 2177 128=76:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2305:segment 6329 2305 128=32:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2433:segment 6329 2433 128=12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2561:segment 6329 2561 128=0:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2689:segment 6329 2689 128=-20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2817:segment 6329 2817 128=-48:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2945:segment 6329 2945 128=72:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3073:segment 6329 3073 92=-64:=by decide +kernel
private theorem combine {b s n m:ℕ} {x y:ℤ} (h:segment b s n=x) (k:segment b (s+n) m=y):segment b s (n+m)=x+y:=by rw [segment_split,h,k]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 120000000 in
theorem value:twist 6329=288:=by
  have h:segment 6329 1 (6329/2)=144:=combine block1 (combine block129 (combine block257 (combine block385 (combine block513 (combine block641 (combine block769 (combine block897 (combine block1025 (combine block1153 (combine block1281 (combine block1409 (combine block1537 (combine block1665 (combine block1793 (combine block1921 (combine block2049 (combine block2177 (combine block2305 (combine block2433 (combine block2561 (combine block2689 (combine block2817 (combine block2945 (block3073))))))))))))))))))))))))
  rw [half_twist (by decide) (by decide),h] <;> decide
end Value6329
namespace Value6337
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1:segment 6337 1 128=84:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block129:segment 6337 129 128=16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block257:segment 6337 257 128=-8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block385:segment 6337 385 128=8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block513:segment 6337 513 128=28:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block641:segment 6337 641 128=-52:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block769:segment 6337 769 128=8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block897:segment 6337 897 128=16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1025:segment 6337 1025 128=-24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1153:segment 6337 1153 128=8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1281:segment 6337 1281 128=-40:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1409:segment 6337 1409 128=-56:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1537:segment 6337 1537 128=-4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1665:segment 6337 1665 128=20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1793:segment 6337 1793 128=-28:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1921:segment 6337 1921 128=36:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2049:segment 6337 2049 128=-44:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2177:segment 6337 2177 128=64:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2305:segment 6337 2305 128=16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2433:segment 6337 2433 128=96:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2561:segment 6337 2561 128=0:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2689:segment 6337 2689 128=-52:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2817:segment 6337 2817 128=96:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2945:segment 6337 2945 128=-4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3073:segment 6337 3073 96=72:=by decide +kernel
private theorem combine {b s n m:ℕ} {x y:ℤ} (h:segment b s n=x) (k:segment b (s+n) m=y):segment b s (n+m)=x+y:=by rw [segment_split,h,k]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 120000000 in
theorem value:twist 6337=512:=by
  have h:segment 6337 1 (6337/2)=256:=combine block1 (combine block129 (combine block257 (combine block385 (combine block513 (combine block641 (combine block769 (combine block897 (combine block1025 (combine block1153 (combine block1281 (combine block1409 (combine block1537 (combine block1665 (combine block1793 (combine block1921 (combine block2049 (combine block2177 (combine block2305 (combine block2433 (combine block2561 (combine block2689 (combine block2817 (combine block2945 (block3073))))))))))))))))))))))))
  rw [half_twist (by decide) (by decide),h] <;> decide
end Value6337
namespace Value6361
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1:segment 6361 1 128=76:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block129:segment 6361 129 128=-16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block257:segment 6361 257 128=-76:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block385:segment 6361 385 128=88:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block513:segment 6361 513 128=0:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block641:segment 6361 641 128=60:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block769:segment 6361 769 128=-32:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block897:segment 6361 897 128=-68:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1025:segment 6361 1025 128=-20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1153:segment 6361 1153 128=-8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1281:segment 6361 1281 128=-28:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1409:segment 6361 1409 128=-36:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1537:segment 6361 1537 128=0:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1665:segment 6361 1665 128=4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1793:segment 6361 1793 128=44:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1921:segment 6361 1921 128=-28:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2049:segment 6361 2049 128=-24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2177:segment 6361 2177 128=32:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2305:segment 6361 2305 128=32:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2433:segment 6361 2433 128=4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2561:segment 6361 2561 128=-4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2689:segment 6361 2689 128=76:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2817:segment 6361 2817 128=-28:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2945:segment 6361 2945 128=36:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3073:segment 6361 3073 108=-68:=by decide +kernel
private theorem combine {b s n m:ℕ} {x y:ℤ} (h:segment b s n=x) (k:segment b (s+n) m=y):segment b s (n+m)=x+y:=by rw [segment_split,h,k]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 120000000 in
theorem value:twist 6361=32:=by
  have h:segment 6361 1 (6361/2)=16:=combine block1 (combine block129 (combine block257 (combine block385 (combine block513 (combine block641 (combine block769 (combine block897 (combine block1025 (combine block1153 (combine block1281 (combine block1409 (combine block1537 (combine block1665 (combine block1793 (combine block1921 (combine block2049 (combine block2177 (combine block2305 (combine block2433 (combine block2561 (combine block2689 (combine block2817 (combine block2945 (block3073))))))))))))))))))))))))
  rw [half_twist (by decide) (by decide),h] <;> decide
end Value6361
namespace Value6473
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1:segment 6473 1 128=48:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block129:segment 6473 129 128=-28:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block257:segment 6473 257 128=32:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block385:segment 6473 385 128=40:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block513:segment 6473 513 128=20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block641:segment 6473 641 128=8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block769:segment 6473 769 128=40:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block897:segment 6473 897 128=20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1025:segment 6473 1025 128=-60:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1153:segment 6473 1153 128=40:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1281:segment 6473 1281 128=-40:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1409:segment 6473 1409 128=-60:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1537:segment 6473 1537 128=20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1665:segment 6473 1665 128=-36:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1793:segment 6473 1793 128=4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1921:segment 6473 1921 128=24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2049:segment 6473 2049 128=40:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2177:segment 6473 2177 128=4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2305:segment 6473 2305 128=4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2433:segment 6473 2433 128=-40:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2561:segment 6473 2561 128=-12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2689:segment 6473 2689 128=16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2817:segment 6473 2817 128=4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2945:segment 6473 2945 128=-100:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3073:segment 6473 3073 128=40:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3201:segment 6473 3201 36=-12:=by decide +kernel
private theorem combine {b s n m:ℕ} {x y:ℤ} (h:segment b s n=x) (k:segment b (s+n) m=y):segment b s (n+m)=x+y:=by rw [segment_split,h,k]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 120000000 in
theorem value:twist 6473=32:=by
  have h:segment 6473 1 (6473/2)=16:=combine block1 (combine block129 (combine block257 (combine block385 (combine block513 (combine block641 (combine block769 (combine block897 (combine block1025 (combine block1153 (combine block1281 (combine block1409 (combine block1537 (combine block1665 (combine block1793 (combine block1921 (combine block2049 (combine block2177 (combine block2305 (combine block2433 (combine block2561 (combine block2689 (combine block2817 (combine block2945 (combine block3073 (block3201)))))))))))))))))))))))))
  rw [half_twist (by decide) (by decide),h] <;> decide
end Value6473
namespace Value6521
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1:segment 6521 1 128=120:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block129:segment 6521 129 128=-76:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block257:segment 6521 257 128=68:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block385:segment 6521 385 128=60:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block513:segment 6521 513 128=32:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block641:segment 6521 641 128=20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block769:segment 6521 769 128=-52:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block897:segment 6521 897 128=12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1025:segment 6521 1025 128=-8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1153:segment 6521 1153 128=48:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1281:segment 6521 1281 128=84:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1409:segment 6521 1409 128=-16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1537:segment 6521 1537 128=0:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1665:segment 6521 1665 128=-60:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1793:segment 6521 1793 128=-28:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1921:segment 6521 1921 128=32:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2049:segment 6521 2049 128=40:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2177:segment 6521 2177 128=20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2305:segment 6521 2305 128=36:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2433:segment 6521 2433 128=-8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2561:segment 6521 2561 128=24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2689:segment 6521 2689 128=40:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2817:segment 6521 2817 128=-76:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2945:segment 6521 2945 128=76:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3073:segment 6521 3073 128=12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3201:segment 6521 3201 60=0:=by decide +kernel
private theorem combine {b s n m:ℕ} {x y:ℤ} (h:segment b s n=x) (k:segment b (s+n) m=y):segment b s (n+m)=x+y:=by rw [segment_split,h,k]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 120000000 in
theorem value:twist 6521=800:=by
  have h:segment 6521 1 (6521/2)=400:=combine block1 (combine block129 (combine block257 (combine block385 (combine block513 (combine block641 (combine block769 (combine block897 (combine block1025 (combine block1153 (combine block1281 (combine block1409 (combine block1537 (combine block1665 (combine block1793 (combine block1921 (combine block2049 (combine block2177 (combine block2305 (combine block2433 (combine block2561 (combine block2689 (combine block2817 (combine block2945 (combine block3073 (block3201)))))))))))))))))))))))))
  rw [half_twist (by decide) (by decide),h] <;> decide
end Value6521
namespace Value6529
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1:segment 6529 1 128=32:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block129:segment 6529 129 128=56:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block257:segment 6529 257 128=-40:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block385:segment 6529 385 128=20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block513:segment 6529 513 128=32:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block641:segment 6529 641 128=72:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block769:segment 6529 769 128=96:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block897:segment 6529 897 128=4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1025:segment 6529 1025 128=-100:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1153:segment 6529 1153 128=4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1281:segment 6529 1281 128=-44:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1409:segment 6529 1409 128=36:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1537:segment 6529 1537 128=20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1665:segment 6529 1665 128=8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1793:segment 6529 1793 128=0:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1921:segment 6529 1921 128=-92:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2049:segment 6529 2049 128=-16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2177:segment 6529 2177 128=0:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2305:segment 6529 2305 128=44:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2433:segment 6529 2433 128=24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2561:segment 6529 2561 128=4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2689:segment 6529 2689 128=32:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2817:segment 6529 2817 128=48:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2945:segment 6529 2945 128=0:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3073:segment 6529 3073 128=24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3201:segment 6529 3201 64=-8:=by decide +kernel
private theorem combine {b s n m:ℕ} {x y:ℤ} (h:segment b s n=x) (k:segment b (s+n) m=y):segment b s (n+m)=x+y:=by rw [segment_split,h,k]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 120000000 in
theorem value:twist 6529=512:=by
  have h:segment 6529 1 (6529/2)=256:=combine block1 (combine block129 (combine block257 (combine block385 (combine block513 (combine block641 (combine block769 (combine block897 (combine block1025 (combine block1153 (combine block1281 (combine block1409 (combine block1537 (combine block1665 (combine block1793 (combine block1921 (combine block2049 (combine block2177 (combine block2305 (combine block2433 (combine block2561 (combine block2689 (combine block2817 (combine block2945 (combine block3073 (block3201)))))))))))))))))))))))))
  rw [half_twist (by decide) (by decide),h] <;> decide
end Value6529
namespace Value6553
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1:segment 6553 1 128=56:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block129:segment 6553 129 128=48:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block257:segment 6553 257 128=20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block385:segment 6553 385 128=-12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block513:segment 6553 513 128=12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block641:segment 6553 641 128=36:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block769:segment 6553 769 128=40:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block897:segment 6553 897 128=-48:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1025:segment 6553 1025 128=-20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1153:segment 6553 1153 128=-56:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1281:segment 6553 1281 128=-52:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1409:segment 6553 1409 128=-84:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1537:segment 6553 1537 128=84:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1665:segment 6553 1665 128=0:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1793:segment 6553 1793 128=-4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1921:segment 6553 1921 128=36:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2049:segment 6553 2049 128=20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2177:segment 6553 2177 128=32:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2305:segment 6553 2305 128=-32:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2433:segment 6553 2433 128=-4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2561:segment 6553 2561 128=40:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2689:segment 6553 2689 128=48:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2817:segment 6553 2817 128=-60:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2945:segment 6553 2945 128=72:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3073:segment 6553 3073 128=-28:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3201:segment 6553 3201 76=0:=by decide +kernel
private theorem combine {b s n m:ℕ} {x y:ℤ} (h:segment b s n=x) (k:segment b (s+n) m=y):segment b s (n+m)=x+y:=by rw [segment_split,h,k]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 120000000 in
theorem value:twist 6553=288:=by
  have h:segment 6553 1 (6553/2)=144:=combine block1 (combine block129 (combine block257 (combine block385 (combine block513 (combine block641 (combine block769 (combine block897 (combine block1025 (combine block1153 (combine block1281 (combine block1409 (combine block1537 (combine block1665 (combine block1793 (combine block1921 (combine block2049 (combine block2177 (combine block2305 (combine block2433 (combine block2561 (combine block2689 (combine block2817 (combine block2945 (combine block3073 (block3201)))))))))))))))))))))))))
  rw [half_twist (by decide) (by decide),h] <;> decide
end Value6553
namespace Value6569
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1:segment 6569 1 128=20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block129:segment 6569 129 128=72:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block257:segment 6569 257 128=4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block385:segment 6569 385 128=-16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block513:segment 6569 513 128=-8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block641:segment 6569 641 128=8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block769:segment 6569 769 128=4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block897:segment 6569 897 128=-4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1025:segment 6569 1025 128=-36:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1153:segment 6569 1153 128=-56:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1281:segment 6569 1281 128=32:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1409:segment 6569 1409 128=28:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1537:segment 6569 1537 128=64:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1665:segment 6569 1665 128=-4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1793:segment 6569 1793 128=-44:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1921:segment 6569 1921 128=-36:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2049:segment 6569 2049 128=20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2177:segment 6569 2177 128=8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2305:segment 6569 2305 128=28:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2433:segment 6569 2433 128=-16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2561:segment 6569 2561 128=72:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2689:segment 6569 2689 128=24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2817:segment 6569 2817 128=28:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2945:segment 6569 2945 128=32:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3073:segment 6569 3073 128=-64:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3201:segment 6569 3201 84=-16:=by decide +kernel
private theorem combine {b s n m:ℕ} {x y:ℤ} (h:segment b s n=x) (k:segment b (s+n) m=y):segment b s (n+m)=x+y:=by rw [segment_split,h,k]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 120000000 in
theorem value:twist 6569=288:=by
  have h:segment 6569 1 (6569/2)=144:=combine block1 (combine block129 (combine block257 (combine block385 (combine block513 (combine block641 (combine block769 (combine block897 (combine block1025 (combine block1153 (combine block1281 (combine block1409 (combine block1537 (combine block1665 (combine block1793 (combine block1921 (combine block2049 (combine block2177 (combine block2305 (combine block2433 (combine block2561 (combine block2689 (combine block2817 (combine block2945 (combine block3073 (block3201)))))))))))))))))))))))))
  rw [half_twist (by decide) (by decide),h] <;> decide
end Value6569
namespace Value6689
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1:segment 6689 1 128=108:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block129:segment 6689 129 128=28:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block257:segment 6689 257 128=-4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block385:segment 6689 385 128=-24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block513:segment 6689 513 128=-40:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block641:segment 6689 641 128=4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block769:segment 6689 769 128=20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block897:segment 6689 897 128=52:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1025:segment 6689 1025 128=-20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1153:segment 6689 1153 128=32:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1281:segment 6689 1281 128=8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1409:segment 6689 1409 128=-32:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1537:segment 6689 1537 128=-8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1665:segment 6689 1665 128=-100:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1793:segment 6689 1793 128=20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1921:segment 6689 1921 128=-24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2049:segment 6689 2049 128=28:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2177:segment 6689 2177 128=44:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2305:segment 6689 2305 128=60:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2433:segment 6689 2433 128=44:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2561:segment 6689 2561 128=-32:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2689:segment 6689 2689 128=24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2817:segment 6689 2817 128=-52:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2945:segment 6689 2945 128=-28:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3073:segment 6689 3073 128=-4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3201:segment 6689 3201 128=-56:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3329:segment 6689 3329 16=16:=by decide +kernel
private theorem combine {b s n m:ℕ} {x y:ℤ} (h:segment b s n=x) (k:segment b (s+n) m=y):segment b s (n+m)=x+y:=by rw [segment_split,h,k]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 120000000 in
theorem value:twist 6689=128:=by
  have h:segment 6689 1 (6689/2)=64:=combine block1 (combine block129 (combine block257 (combine block385 (combine block513 (combine block641 (combine block769 (combine block897 (combine block1025 (combine block1153 (combine block1281 (combine block1409 (combine block1537 (combine block1665 (combine block1793 (combine block1921 (combine block2049 (combine block2177 (combine block2305 (combine block2433 (combine block2561 (combine block2689 (combine block2817 (combine block2945 (combine block3073 (combine block3201 (block3329))))))))))))))))))))))))))
  rw [half_twist (by decide) (by decide),h] <;> decide
end Value6689
namespace Value6737
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1:segment 6737 1 128=0:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block129:segment 6737 129 128=24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block257:segment 6737 257 128=-24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block385:segment 6737 385 128=40:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block513:segment 6737 513 128=32:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block641:segment 6737 641 128=68:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block769:segment 6737 769 128=28:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block897:segment 6737 897 128=4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1025:segment 6737 1025 128=28:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1153:segment 6737 1153 128=-4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1281:segment 6737 1281 128=68:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1409:segment 6737 1409 128=-32:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1537:segment 6737 1537 128=-44:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1665:segment 6737 1665 128=-16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1793:segment 6737 1793 128=28:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1921:segment 6737 1921 128=0:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2049:segment 6737 2049 128=-20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2177:segment 6737 2177 128=-8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2305:segment 6737 2305 128=12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2433:segment 6737 2433 128=-56:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2561:segment 6737 2561 128=60:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2689:segment 6737 2689 128=-16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2817:segment 6737 2817 128=-56:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2945:segment 6737 2945 128=-28:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3073:segment 6737 3073 128=16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3201:segment 6737 3201 128=-36:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3329:segment 6737 3329 40=-4:=by decide +kernel
private theorem combine {b s n m:ℕ} {x y:ℤ} (h:segment b s n=x) (k:segment b (s+n) m=y):segment b s (n+m)=x+y:=by rw [segment_split,h,k]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 120000000 in
theorem value:twist 6737=128:=by
  have h:segment 6737 1 (6737/2)=64:=combine block1 (combine block129 (combine block257 (combine block385 (combine block513 (combine block641 (combine block769 (combine block897 (combine block1025 (combine block1153 (combine block1281 (combine block1409 (combine block1537 (combine block1665 (combine block1793 (combine block1921 (combine block2049 (combine block2177 (combine block2305 (combine block2433 (combine block2561 (combine block2689 (combine block2817 (combine block2945 (combine block3073 (combine block3201 (block3329))))))))))))))))))))))))))
  rw [half_twist (by decide) (by decide),h] <;> decide
end Value6737
namespace Value6761
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1:segment 6761 1 128=44:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block129:segment 6761 129 128=-12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block257:segment 6761 257 128=44:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block385:segment 6761 385 128=56:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block513:segment 6761 513 128=16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block641:segment 6761 641 128=64:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block769:segment 6761 769 128=28:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block897:segment 6761 897 128=-16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1025:segment 6761 1025 128=0:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1153:segment 6761 1153 128=-76:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1281:segment 6761 1281 128=12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1409:segment 6761 1409 128=28:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1537:segment 6761 1537 128=-8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1665:segment 6761 1665 128=-56:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1793:segment 6761 1793 128=24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1921:segment 6761 1921 128=20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2049:segment 6761 2049 128=24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2177:segment 6761 2177 128=32:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2305:segment 6761 2305 128=28:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2433:segment 6761 2433 128=44:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2561:segment 6761 2561 128=0:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2689:segment 6761 2689 128=40:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2817:segment 6761 2817 128=48:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2945:segment 6761 2945 128=-48:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3073:segment 6761 3073 128=-16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3201:segment 6761 3201 128=68:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3329:segment 6761 3329 52=12:=by decide +kernel
private theorem combine {b s n m:ℕ} {x y:ℤ} (h:segment b s n=x) (k:segment b (s+n) m=y):segment b s (n+m)=x+y:=by rw [segment_split,h,k]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 120000000 in
theorem value:twist 6761=800:=by
  have h:segment 6761 1 (6761/2)=400:=combine block1 (combine block129 (combine block257 (combine block385 (combine block513 (combine block641 (combine block769 (combine block897 (combine block1025 (combine block1153 (combine block1281 (combine block1409 (combine block1537 (combine block1665 (combine block1793 (combine block1921 (combine block2049 (combine block2177 (combine block2305 (combine block2433 (combine block2561 (combine block2689 (combine block2817 (combine block2945 (combine block3073 (combine block3201 (block3329))))))))))))))))))))))))))
  rw [half_twist (by decide) (by decide),h] <;> decide
end Value6761
namespace Value6793
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1:segment 6793 1 128=44:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block129:segment 6793 129 128=24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block257:segment 6793 257 128=28:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block385:segment 6793 385 128=16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block513:segment 6793 513 128=28:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block641:segment 6793 641 128=-68:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block769:segment 6793 769 128=56:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block897:segment 6793 897 128=32:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1025:segment 6793 1025 128=44:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1153:segment 6793 1153 128=-40:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1281:segment 6793 1281 128=-20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1409:segment 6793 1409 128=-32:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1537:segment 6793 1537 128=-8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1665:segment 6793 1665 128=-36:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1793:segment 6793 1793 128=-68:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1921:segment 6793 1921 128=-4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2049:segment 6793 2049 128=-76:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2177:segment 6793 2177 128=-44:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2305:segment 6793 2305 128=16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2433:segment 6793 2433 128=8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2561:segment 6793 2561 128=-16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2689:segment 6793 2689 128=36:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2817:segment 6793 2817 128=56:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2945:segment 6793 2945 128=-56:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3073:segment 6793 3073 128=32:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3201:segment 6793 3201 128=76:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3329:segment 6793 3329 68=-12:=by decide +kernel
private theorem combine {b s n m:ℕ} {x y:ℤ} (h:segment b s n=x) (k:segment b (s+n) m=y):segment b s (n+m)=x+y:=by rw [segment_split,h,k]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 120000000 in
theorem value:twist 6793=32:=by
  have h:segment 6793 1 (6793/2)=16:=combine block1 (combine block129 (combine block257 (combine block385 (combine block513 (combine block641 (combine block769 (combine block897 (combine block1025 (combine block1153 (combine block1281 (combine block1409 (combine block1537 (combine block1665 (combine block1793 (combine block1921 (combine block2049 (combine block2177 (combine block2305 (combine block2433 (combine block2561 (combine block2689 (combine block2817 (combine block2945 (combine block3073 (combine block3201 (block3329))))))))))))))))))))))))))
  rw [half_twist (by decide) (by decide),h] <;> decide
end Value6793
namespace Value6833
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1:segment 6833 1 128=24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block129:segment 6833 129 128=28:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block257:segment 6833 257 128=-72:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block385:segment 6833 385 128=-60:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block513:segment 6833 513 128=-48:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block641:segment 6833 641 128=-8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block769:segment 6833 769 128=80:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block897:segment 6833 897 128=44:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1025:segment 6833 1025 128=-48:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1153:segment 6833 1153 128=8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1281:segment 6833 1281 128=-24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1409:segment 6833 1409 128=12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1537:segment 6833 1537 128=-4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1665:segment 6833 1665 128=12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1793:segment 6833 1793 128=-20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1921:segment 6833 1921 128=44:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2049:segment 6833 2049 128=84:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2177:segment 6833 2177 128=-8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2305:segment 6833 2305 128=28:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2433:segment 6833 2433 128=20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2561:segment 6833 2561 128=24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2689:segment 6833 2689 128=-4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2817:segment 6833 2817 128=12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2945:segment 6833 2945 128=-76:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3073:segment 6833 3073 128=60:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3201:segment 6833 3201 128=8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3329:segment 6833 3329 88=-52:=by decide +kernel
private theorem combine {b s n m:ℕ} {x y:ℤ} (h:segment b s n=x) (k:segment b (s+n) m=y):segment b s (n+m)=x+y:=by rw [segment_split,h,k]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 120000000 in
theorem value:twist 6833=128:=by
  have h:segment 6833 1 (6833/2)=64:=combine block1 (combine block129 (combine block257 (combine block385 (combine block513 (combine block641 (combine block769 (combine block897 (combine block1025 (combine block1153 (combine block1281 (combine block1409 (combine block1537 (combine block1665 (combine block1793 (combine block1921 (combine block2049 (combine block2177 (combine block2305 (combine block2433 (combine block2561 (combine block2689 (combine block2817 (combine block2945 (combine block3073 (combine block3201 (block3329))))))))))))))))))))))))))
  rw [half_twist (by decide) (by decide),h] <;> decide
end Value6833
namespace Value6841
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1:segment 6841 1 128=60:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block129:segment 6841 129 128=-64:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block257:segment 6841 257 128=28:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block385:segment 6841 385 128=-48:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block513:segment 6841 513 128=8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block641:segment 6841 641 128=8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block769:segment 6841 769 128=-12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block897:segment 6841 897 128=40:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1025:segment 6841 1025 128=56:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1153:segment 6841 1153 128=-56:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1281:segment 6841 1281 128=44:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1409:segment 6841 1409 128=-32:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1537:segment 6841 1537 128=36:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1665:segment 6841 1665 128=4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1793:segment 6841 1793 128=-32:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1921:segment 6841 1921 128=-28:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2049:segment 6841 2049 128=28:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2177:segment 6841 2177 128=-4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2305:segment 6841 2305 128=8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2433:segment 6841 2433 128=40:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2561:segment 6841 2561 128=-28:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2689:segment 6841 2689 128=-36:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2817:segment 6841 2817 128=-20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2945:segment 6841 2945 128=32:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3073:segment 6841 3073 128=-12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3201:segment 6841 3201 128=-20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3329:segment 6841 3329 92=16:=by decide +kernel
private theorem combine {b s n m:ℕ} {x y:ℤ} (h:segment b s n=x) (k:segment b (s+n) m=y):segment b s (n+m)=x+y:=by rw [segment_split,h,k]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 120000000 in
theorem value:twist 6841=32:=by
  have h:segment 6841 1 (6841/2)=16:=combine block1 (combine block129 (combine block257 (combine block385 (combine block513 (combine block641 (combine block769 (combine block897 (combine block1025 (combine block1153 (combine block1281 (combine block1409 (combine block1537 (combine block1665 (combine block1793 (combine block1921 (combine block2049 (combine block2177 (combine block2305 (combine block2433 (combine block2561 (combine block2689 (combine block2817 (combine block2945 (combine block3073 (combine block3201 (block3329))))))))))))))))))))))))))
  rw [half_twist (by decide) (by decide),h] <;> decide
end Value6841
namespace Value6857
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1:segment 6857 1 128=16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block129:segment 6857 129 128=-28:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block257:segment 6857 257 128=28:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block385:segment 6857 385 128=-48:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block513:segment 6857 513 128=-48:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block641:segment 6857 641 128=4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block769:segment 6857 769 128=84:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block897:segment 6857 897 128=-4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1025:segment 6857 1025 128=-28:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1153:segment 6857 1153 128=0:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1281:segment 6857 1281 128=0:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1409:segment 6857 1409 128=8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1537:segment 6857 1537 128=28:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1665:segment 6857 1665 128=-44:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1793:segment 6857 1793 128=84:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1921:segment 6857 1921 128=20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2049:segment 6857 2049 128=64:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2177:segment 6857 2177 128=40:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2305:segment 6857 2305 128=-20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2433:segment 6857 2433 128=-20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2561:segment 6857 2561 128=-12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2689:segment 6857 2689 128=48:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2817:segment 6857 2817 128=-28:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2945:segment 6857 2945 128=-24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3073:segment 6857 3073 128=-4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3201:segment 6857 3201 128=-36:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3329:segment 6857 3329 100=-64:=by decide +kernel
private theorem combine {b s n m:ℕ} {x y:ℤ} (h:segment b s n=x) (k:segment b (s+n) m=y):segment b s (n+m)=x+y:=by rw [segment_split,h,k]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 120000000 in
theorem value:twist 6857=32:=by
  have h:segment 6857 1 (6857/2)=16:=combine block1 (combine block129 (combine block257 (combine block385 (combine block513 (combine block641 (combine block769 (combine block897 (combine block1025 (combine block1153 (combine block1281 (combine block1409 (combine block1537 (combine block1665 (combine block1793 (combine block1921 (combine block2049 (combine block2177 (combine block2305 (combine block2433 (combine block2561 (combine block2689 (combine block2817 (combine block2945 (combine block3073 (combine block3201 (block3329))))))))))))))))))))))))))
  rw [half_twist (by decide) (by decide),h] <;> decide
end Value6857
namespace Value6961
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1:segment 6961 1 128=68:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block129:segment 6961 129 128=44:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block257:segment 6961 257 128=0:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block385:segment 6961 385 128=-4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block513:segment 6961 513 128=-24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block641:segment 6961 641 128=36:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block769:segment 6961 769 128=96:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block897:segment 6961 897 128=4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1025:segment 6961 1025 128=20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1153:segment 6961 1153 128=-8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1281:segment 6961 1281 128=76:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1409:segment 6961 1409 128=-12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1537:segment 6961 1537 128=84:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1665:segment 6961 1665 128=20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1793:segment 6961 1793 128=-12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1921:segment 6961 1921 128=16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2049:segment 6961 2049 128=84:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2177:segment 6961 2177 128=12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2305:segment 6961 2305 128=-36:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2433:segment 6961 2433 128=16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2561:segment 6961 2561 128=-36:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2689:segment 6961 2689 128=-8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2817:segment 6961 2817 128=40:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2945:segment 6961 2945 128=124:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3073:segment 6961 3073 128=12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3201:segment 6961 3201 128=-12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3329:segment 6961 3329 128=16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3457:segment 6961 3457 24=-40:=by decide +kernel
private theorem combine {b s n m:ℕ} {x y:ℤ} (h:segment b s n=x) (k:segment b (s+n) m=y):segment b s (n+m)=x+y:=by rw [segment_split,h,k]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 120000000 in
theorem value:twist 6961=1152:=by
  have h:segment 6961 1 (6961/2)=576:=combine block1 (combine block129 (combine block257 (combine block385 (combine block513 (combine block641 (combine block769 (combine block897 (combine block1025 (combine block1153 (combine block1281 (combine block1409 (combine block1537 (combine block1665 (combine block1793 (combine block1921 (combine block2049 (combine block2177 (combine block2305 (combine block2433 (combine block2561 (combine block2689 (combine block2817 (combine block2945 (combine block3073 (combine block3201 (combine block3329 (block3457)))))))))))))))))))))))))))
  rw [half_twist (by decide) (by decide),h] <;> decide
end Value6961
namespace Value6977
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1:segment 6977 1 128=-28:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block129:segment 6977 129 128=-36:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block257:segment 6977 257 128=52:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block385:segment 6977 385 128=40:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block513:segment 6977 513 128=-60:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block641:segment 6977 641 128=44:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block769:segment 6977 769 128=24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block897:segment 6977 897 128=-32:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1025:segment 6977 1025 128=84:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1153:segment 6977 1153 128=-112:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1281:segment 6977 1281 128=28:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1409:segment 6977 1409 128=36:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1537:segment 6977 1537 128=24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1665:segment 6977 1665 128=-20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1793:segment 6977 1793 128=4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1921:segment 6977 1921 128=24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2049:segment 6977 2049 128=72:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2177:segment 6977 2177 128=-44:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2305:segment 6977 2305 128=16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2433:segment 6977 2433 128=48:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2561:segment 6977 2561 128=-16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2689:segment 6977 2689 128=44:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2817:segment 6977 2817 128=44:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2945:segment 6977 2945 128=-4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3073:segment 6977 3073 128=-24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3201:segment 6977 3201 128=-116:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3329:segment 6977 3329 128=0:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3457:segment 6977 3457 32=-28:=by decide +kernel
private theorem combine {b s n m:ℕ} {x y:ℤ} (h:segment b s n=x) (k:segment b (s+n) m=y):segment b s (n+m)=x+y:=by rw [segment_split,h,k]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 120000000 in
theorem value:twist 6977=128:=by
  have h:segment 6977 1 (6977/2)=64:=combine block1 (combine block129 (combine block257 (combine block385 (combine block513 (combine block641 (combine block769 (combine block897 (combine block1025 (combine block1153 (combine block1281 (combine block1409 (combine block1537 (combine block1665 (combine block1793 (combine block1921 (combine block2049 (combine block2177 (combine block2305 (combine block2433 (combine block2561 (combine block2689 (combine block2817 (combine block2945 (combine block3073 (combine block3201 (combine block3329 (block3457)))))))))))))))))))))))))))
  rw [half_twist (by decide) (by decide),h] <;> decide
end Value6977
namespace Value7001
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1:segment 7001 1 128=-16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block129:segment 7001 129 128=-4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block257:segment 7001 257 128=-8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block385:segment 7001 385 128=-28:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block513:segment 7001 513 128=4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block641:segment 7001 641 128=-32:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block769:segment 7001 769 128=28:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block897:segment 7001 897 128=-12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1025:segment 7001 1025 128=16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1153:segment 7001 1153 128=-64:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1281:segment 7001 1281 128=0:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1409:segment 7001 1409 128=0:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1537:segment 7001 1537 128=-40:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1665:segment 7001 1665 128=-12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1793:segment 7001 1793 128=-44:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1921:segment 7001 1921 128=-20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2049:segment 7001 2049 128=48:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2177:segment 7001 2177 128=24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2305:segment 7001 2305 128=80:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2433:segment 7001 2433 128=36:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2561:segment 7001 2561 128=64:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2689:segment 7001 2689 128=-20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2817:segment 7001 2817 128=4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2945:segment 7001 2945 128=-76:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3073:segment 7001 3073 128=-8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3201:segment 7001 3201 128=72:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3329:segment 7001 3329 128=60:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3457:segment 7001 3457 44=-36:=by decide +kernel
private theorem combine {b s n m:ℕ} {x y:ℤ} (h:segment b s n=x) (k:segment b (s+n) m=y):segment b s (n+m)=x+y:=by rw [segment_split,h,k]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 120000000 in
theorem value:twist 7001=32:=by
  have h:segment 7001 1 (7001/2)=16:=combine block1 (combine block129 (combine block257 (combine block385 (combine block513 (combine block641 (combine block769 (combine block897 (combine block1025 (combine block1153 (combine block1281 (combine block1409 (combine block1537 (combine block1665 (combine block1793 (combine block1921 (combine block2049 (combine block2177 (combine block2305 (combine block2433 (combine block2561 (combine block2689 (combine block2817 (combine block2945 (combine block3073 (combine block3201 (combine block3329 (block3457)))))))))))))))))))))))))))
  rw [half_twist (by decide) (by decide),h] <;> decide
end Value7001
namespace Value7121
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1:segment 7121 1 128=32:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block129:segment 7121 129 128=-8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block257:segment 7121 257 128=-24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block385:segment 7121 385 128=-40:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block513:segment 7121 513 128=-20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block641:segment 7121 641 128=4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block769:segment 7121 769 128=28:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block897:segment 7121 897 128=48:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1025:segment 7121 1025 128=-20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1153:segment 7121 1153 128=48:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1281:segment 7121 1281 128=40:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1409:segment 7121 1409 128=-44:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1537:segment 7121 1537 128=-36:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1665:segment 7121 1665 128=8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1793:segment 7121 1793 128=72:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1921:segment 7121 1921 128=84:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2049:segment 7121 2049 128=44:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2177:segment 7121 2177 128=8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2305:segment 7121 2305 128=116:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2433:segment 7121 2433 128=0:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2561:segment 7121 2561 128=36:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2689:segment 7121 2689 128=-32:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2817:segment 7121 2817 128=-24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2945:segment 7121 2945 128=8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3073:segment 7121 3073 128=-64:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3201:segment 7121 3201 128=44:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3329:segment 7121 3329 128=-60:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3457:segment 7121 3457 104=8:=by decide +kernel
private theorem combine {b s n m:ℕ} {x y:ℤ} (h:segment b s n=x) (k:segment b (s+n) m=y):segment b s (n+m)=x+y:=by rw [segment_split,h,k]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 120000000 in
theorem value:twist 7121=512:=by
  have h:segment 7121 1 (7121/2)=256:=combine block1 (combine block129 (combine block257 (combine block385 (combine block513 (combine block641 (combine block769 (combine block897 (combine block1025 (combine block1153 (combine block1281 (combine block1409 (combine block1537 (combine block1665 (combine block1793 (combine block1921 (combine block2049 (combine block2177 (combine block2305 (combine block2433 (combine block2561 (combine block2689 (combine block2817 (combine block2945 (combine block3073 (combine block3201 (combine block3329 (block3457)))))))))))))))))))))))))))
  rw [half_twist (by decide) (by decide),h] <;> decide
end Value7121
private theorem values0 {b:ℕ} (h:b∈([5009,5081,5113,5153,5209,5233,5273,5297,5393,5417,5441,5449]:List ℕ)):twist b≠0:=by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · rw [Value5009.value];decide
  · rw [Value5081.value];decide
  · rw [Value5113.value];decide
  · rw [Value5153.value];decide
  · rw [Value5209.value];decide
  · rw [Value5233.value];decide
  · rw [Value5273.value];decide
  · rw [Value5297.value];decide
  · rw [Value5393.value];decide
  · rw [Value5417.value];decide
  · rw [Value5441.value];decide
  · rw [Value5449.value];decide
private theorem values1 {b:ℕ} (h:b∈([5521,5569,5641,5657,5689,5737,5801,5849,5857,5881,5897,5953]:List ℕ)):twist b≠0:=by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · rw [Value5521.value];decide
  · rw [Value5569.value];decide
  · rw [Value5641.value];decide
  · rw [Value5657.value];decide
  · rw [Value5689.value];decide
  · rw [Value5737.value];decide
  · rw [Value5801.value];decide
  · rw [Value5849.value];decide
  · rw [Value5857.value];decide
  · rw [Value5881.value];decide
  · rw [Value5897.value];decide
  · rw [Value5953.value];decide
private theorem values2 {b:ℕ} (h:b∈([6073,6089,6113,6121,6217,6257,6329,6337,6361,6473,6521,6529]:List ℕ)):twist b≠0:=by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · rw [Value6073.value];decide
  · rw [Value6089.value];decide
  · rw [Value6113.value];decide
  · rw [Value6121.value];decide
  · rw [Value6217.value];decide
  · rw [Value6257.value];decide
  · rw [Value6329.value];decide
  · rw [Value6337.value];decide
  · rw [Value6361.value];decide
  · rw [Value6473.value];decide
  · rw [Value6521.value];decide
  · rw [Value6529.value];decide
private theorem values3 {b:ℕ} (h:b∈([6553,6569,6689,6737,6761,6793,6833,6841,6857,6961,6977,7001]:List ℕ)):twist b≠0:=by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · rw [Value6553.value];decide
  · rw [Value6569.value];decide
  · rw [Value6689.value];decide
  · rw [Value6737.value];decide
  · rw [Value6761.value];decide
  · rw [Value6793.value];decide
  · rw [Value6833.value];decide
  · rw [Value6841.value];decide
  · rw [Value6857.value];decide
  · rw [Value6961.value];decide
  · rw [Value6977.value];decide
  · rw [Value7001.value];decide
private theorem values4 {b:ℕ} (h:b∈([7121]:List ℕ)):twist b≠0:=by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  subst b
  rw [Value7121.value];decide
set_option maxRecDepth 32000 in
set_option maxHeartbeats 80000000 in
private theorem census {b:ℕ} (h:b∈([5009,5081,5113,5153,5209,5233,5273,5297,5393,5417,5441,5449,5521,5569,5641,5657,5689,5737,5801,5849,5857,5881,5897,5953,6073,6089,6113,6121,6217,6257,6329,6337,6361,6473,6521,6529,6553,6569,6689,6737,6761,6793,6833,6841,6857,6961,6977,7001,7121]:List ℕ)):b%2=1 ∧ twist b≠0:=by
  have odd:([5009,5081,5113,5153,5209,5233,5273,5297,5393,5417,5441,5449,5521,5569,5641,5657,5689,5737,5801,5849,5857,5881,5897,5953,6073,6089,6113,6121,6217,6257,6329,6337,6361,6473,6521,6529,6553,6569,6689,6737,6761,6793,6833,6841,6857,6961,6977,7001,7121]:List ℕ).all (fun t=>decide (t%2=1))=true:=by decide +kernel
  refine ⟨of_decide_eq_true (List.all_eq_true.mp odd b h),?_⟩
  have eq:([5009,5081,5113,5153,5209,5233,5273,5297,5393,5417,5441,5449,5521,5569,5641,5657,5689,5737,5801,5849,5857,5881,5897,5953,6073,6089,6113,6121,6217,6257,6329,6337,6361,6473,6521,6529,6553,6569,6689,6737,6761,6793,6833,6841,6857,6961,6977,7001,7121]:List ℕ)=([[5009,5081,5113,5153,5209,5233,5273,5297,5393,5417,5441,5449],[5521,5569,5641,5657,5689,5737,5801,5849,5857,5881,5897,5953],[6073,6089,6113,6121,6217,6257,6329,6337,6361,6473,6521,6529],[6553,6569,6689,6737,6761,6793,6833,6841,6857,6961,6977,7001],[7121]]:List (List ℕ)).flatten:=by decide +kernel
  rw [eq,List.mem_flatten] at h
  obtain ⟨t,ht,hb⟩:=h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl
  · exact values0 hb
  · exact values1 hb
  · exact values2 hb
  · exact values3 hb
  · exact values4 hb
end PowerfulEuclid.LinkedTwistPrimeTwo
open PowerfulEuclid.LinkedTwistPrimeTwo
theorem PowerfulEuclid.VerifiedTwists.PrimeTwo : OMA.R_mo_191889_R1_H1_R1_H1_R2_H2_R1_H2_R1.H2 :=by
  intro w law b mem
  have same:w=canonical:=canonical_unique law
  subst w
  obtain ⟨odd,z⟩:=census mem
  intro vanishes
  exact z ((canonical_value b odd).symm.trans vanishes)
