import OMAReductions.R_mo_191889_R1_H1_R1_H1_R2_H2_R1_H2_R1_H4_R1
import Mathlib
/-! The normalized level-64 character sums on the listed parameters are nonzero. The Euclidean paths and the quadratic characters are evaluated in bounded blocks. Credit: @Oceanswave. -/
namespace PowerfulEuclid.LinkedTwistPrimeFourB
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
namespace Value9257
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1:segment 9257 1 128=-44:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block129:segment 9257 129 128=-48:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block257:segment 9257 257 128=-4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block385:segment 9257 385 128=56:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block513:segment 9257 513 128=20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block641:segment 9257 641 128=4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block769:segment 9257 769 128=24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block897:segment 9257 897 128=20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1025:segment 9257 1025 128=96:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1153:segment 9257 1153 128=-12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1281:segment 9257 1281 128=56:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1409:segment 9257 1409 128=36:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1537:segment 9257 1537 128=-140:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1665:segment 9257 1665 128=-40:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1793:segment 9257 1793 128=12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1921:segment 9257 1921 128=40:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2049:segment 9257 2049 128=-40:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2177:segment 9257 2177 128=-4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2305:segment 9257 2305 128=-24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2433:segment 9257 2433 128=20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2561:segment 9257 2561 128=-4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2689:segment 9257 2689 128=0:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2817:segment 9257 2817 128=68:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2945:segment 9257 2945 128=12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3073:segment 9257 3073 128=-28:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3201:segment 9257 3201 128=76:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3329:segment 9257 3329 128=20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3457:segment 9257 3457 128=-4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3585:segment 9257 3585 128=64:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3713:segment 9257 3713 128=-28:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3841:segment 9257 3841 128=28:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3969:segment 9257 3969 128=-16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block4097:segment 9257 4097 128=-56:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block4225:segment 9257 4225 128=-68:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block4353:segment 9257 4353 128=-84:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block4481:segment 9257 4481 128=12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block4609:segment 9257 4609 20=-4:=by decide +kernel
private theorem combine {b s n m:ℕ} {x y:ℤ} (h:segment b s n=x) (k:segment b (s+n) m=y):segment b s (n+m)=x+y:=by rw [segment_split,h,k]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 120000000 in
theorem value:twist 9257=32:=by
  have h:segment 9257 1 (9257/2)=16:=combine block1 (combine block129 (combine block257 (combine block385 (combine block513 (combine block641 (combine block769 (combine block897 (combine block1025 (combine block1153 (combine block1281 (combine block1409 (combine block1537 (combine block1665 (combine block1793 (combine block1921 (combine block2049 (combine block2177 (combine block2305 (combine block2433 (combine block2561 (combine block2689 (combine block2817 (combine block2945 (combine block3073 (combine block3201 (combine block3329 (combine block3457 (combine block3585 (combine block3713 (combine block3841 (combine block3969 (combine block4097 (combine block4225 (combine block4353 (combine block4481 (block4609))))))))))))))))))))))))))))))))))))
  rw [half_twist (by decide) (by decide),h] <;> decide
end Value9257
namespace Value9337
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1:segment 9337 1 128=20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block129:segment 9337 129 128=12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block257:segment 9337 257 128=80:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block385:segment 9337 385 128=0:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block513:segment 9337 513 128=8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block641:segment 9337 641 128=40:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block769:segment 9337 769 128=40:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block897:segment 9337 897 128=16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1025:segment 9337 1025 128=4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1153:segment 9337 1153 128=12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1281:segment 9337 1281 128=-28:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1409:segment 9337 1409 128=-4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1537:segment 9337 1537 128=-28:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1665:segment 9337 1665 128=-4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1793:segment 9337 1793 128=-84:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1921:segment 9337 1921 128=-60:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2049:segment 9337 2049 128=-36:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2177:segment 9337 2177 128=12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2305:segment 9337 2305 128=-4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2433:segment 9337 2433 128=32:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2561:segment 9337 2561 128=28:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2689:segment 9337 2689 128=-4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2817:segment 9337 2817 128=-52:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2945:segment 9337 2945 128=4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3073:segment 9337 3073 128=32:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3201:segment 9337 3201 128=8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3329:segment 9337 3329 128=60:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3457:segment 9337 3457 128=-56:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3585:segment 9337 3585 128=16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3713:segment 9337 3713 128=32:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3841:segment 9337 3841 128=52:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3969:segment 9337 3969 128=40:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block4097:segment 9337 4097 128=20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block4225:segment 9337 4225 128=-60:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block4353:segment 9337 4353 128=4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block4481:segment 9337 4481 128=-24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block4609:segment 9337 4609 60=16:=by decide +kernel
private theorem combine {b s n m:ℕ} {x y:ℤ} (h:segment b s n=x) (k:segment b (s+n) m=y):segment b s (n+m)=x+y:=by rw [segment_split,h,k]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 120000000 in
theorem value:twist 9337=288:=by
  have h:segment 9337 1 (9337/2)=144:=combine block1 (combine block129 (combine block257 (combine block385 (combine block513 (combine block641 (combine block769 (combine block897 (combine block1025 (combine block1153 (combine block1281 (combine block1409 (combine block1537 (combine block1665 (combine block1793 (combine block1921 (combine block2049 (combine block2177 (combine block2305 (combine block2433 (combine block2561 (combine block2689 (combine block2817 (combine block2945 (combine block3073 (combine block3201 (combine block3329 (combine block3457 (combine block3585 (combine block3713 (combine block3841 (combine block3969 (combine block4097 (combine block4225 (combine block4353 (combine block4481 (block4609))))))))))))))))))))))))))))))))))))
  rw [half_twist (by decide) (by decide),h] <;> decide
end Value9337
namespace Value9377
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1:segment 9377 1 128=76:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block129:segment 9377 129 128=-16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block257:segment 9377 257 128=36:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block385:segment 9377 385 128=-16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block513:segment 9377 513 128=-32:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block641:segment 9377 641 128=-24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block769:segment 9377 769 128=-8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block897:segment 9377 897 128=40:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1025:segment 9377 1025 128=44:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1153:segment 9377 1153 128=56:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1281:segment 9377 1281 128=4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1409:segment 9377 1409 128=-36:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1537:segment 9377 1537 128=0:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1665:segment 9377 1665 128=-16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1793:segment 9377 1793 128=-28:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1921:segment 9377 1921 128=32:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2049:segment 9377 2049 128=-20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2177:segment 9377 2177 128=-24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2305:segment 9377 2305 128=-16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2433:segment 9377 2433 128=28:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2561:segment 9377 2561 128=4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2689:segment 9377 2689 128=32:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2817:segment 9377 2817 128=16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2945:segment 9377 2945 128=40:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3073:segment 9377 3073 128=4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3201:segment 9377 3201 128=72:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3329:segment 9377 3329 128=44:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3457:segment 9377 3457 128=32:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3585:segment 9377 3585 128=16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3713:segment 9377 3713 128=-8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3841:segment 9377 3841 128=28:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3969:segment 9377 3969 128=-96:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block4097:segment 9377 4097 128=-64:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block4225:segment 9377 4225 128=-64:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block4353:segment 9377 4353 128=-28:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block4481:segment 9377 4481 128=-20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block4609:segment 9377 4609 80=-24:=by decide +kernel
private theorem combine {b s n m:ℕ} {x y:ℤ} (h:segment b s n=x) (k:segment b (s+n) m=y):segment b s (n+m)=x+y:=by rw [segment_split,h,k]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 120000000 in
theorem value:twist 9377=128:=by
  have h:segment 9377 1 (9377/2)=64:=combine block1 (combine block129 (combine block257 (combine block385 (combine block513 (combine block641 (combine block769 (combine block897 (combine block1025 (combine block1153 (combine block1281 (combine block1409 (combine block1537 (combine block1665 (combine block1793 (combine block1921 (combine block2049 (combine block2177 (combine block2305 (combine block2433 (combine block2561 (combine block2689 (combine block2817 (combine block2945 (combine block3073 (combine block3201 (combine block3329 (combine block3457 (combine block3585 (combine block3713 (combine block3841 (combine block3969 (combine block4097 (combine block4225 (combine block4353 (combine block4481 (block4609))))))))))))))))))))))))))))))))))))
  rw [half_twist (by decide) (by decide),h] <;> decide
end Value9377
namespace Value9433
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1:segment 9433 1 128=-32:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block129:segment 9433 129 128=-12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block257:segment 9433 257 128=88:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block385:segment 9433 385 128=84:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block513:segment 9433 513 128=100:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block641:segment 9433 641 128=-36:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block769:segment 9433 769 128=12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block897:segment 9433 897 128=-56:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1025:segment 9433 1025 128=-16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1153:segment 9433 1153 128=0:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1281:segment 9433 1281 128=-4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1409:segment 9433 1409 128=8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1537:segment 9433 1537 128=8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1665:segment 9433 1665 128=-12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1793:segment 9433 1793 128=-44:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1921:segment 9433 1921 128=44:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2049:segment 9433 2049 128=-28:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2177:segment 9433 2177 128=-8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2305:segment 9433 2305 128=24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2433:segment 9433 2433 128=-40:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2561:segment 9433 2561 128=-16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2689:segment 9433 2689 128=-36:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2817:segment 9433 2817 128=-32:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2945:segment 9433 2945 128=-68:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3073:segment 9433 3073 128=4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3201:segment 9433 3201 128=-12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3329:segment 9433 3329 128=44:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3457:segment 9433 3457 128=92:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3585:segment 9433 3585 128=-48:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3713:segment 9433 3713 128=-8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3841:segment 9433 3841 128=48:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3969:segment 9433 3969 128=20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block4097:segment 9433 4097 128=-16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block4225:segment 9433 4225 128=124:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block4353:segment 9433 4353 128=-12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block4481:segment 9433 4481 128=-12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block4609:segment 9433 4609 108=-8:=by decide +kernel
private theorem combine {b s n m:ℕ} {x y:ℤ} (h:segment b s n=x) (k:segment b (s+n) m=y):segment b s (n+m)=x+y:=by rw [segment_split,h,k]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 120000000 in
theorem value:twist 9433=288:=by
  have h:segment 9433 1 (9433/2)=144:=combine block1 (combine block129 (combine block257 (combine block385 (combine block513 (combine block641 (combine block769 (combine block897 (combine block1025 (combine block1153 (combine block1281 (combine block1409 (combine block1537 (combine block1665 (combine block1793 (combine block1921 (combine block2049 (combine block2177 (combine block2305 (combine block2433 (combine block2561 (combine block2689 (combine block2817 (combine block2945 (combine block3073 (combine block3201 (combine block3329 (combine block3457 (combine block3585 (combine block3713 (combine block3841 (combine block3969 (combine block4097 (combine block4225 (combine block4353 (combine block4481 (block4609))))))))))))))))))))))))))))))))))))
  rw [half_twist (by decide) (by decide),h] <;> decide
end Value9433
namespace Value9473
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1:segment 9473 1 128=28:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block129:segment 9473 129 128=-24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block257:segment 9473 257 128=68:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block385:segment 9473 385 128=-92:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block513:segment 9473 513 128=104:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block641:segment 9473 641 128=96:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block769:segment 9473 769 128=-40:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block897:segment 9473 897 128=-44:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1025:segment 9473 1025 128=8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1153:segment 9473 1153 128=20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1281:segment 9473 1281 128=12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1409:segment 9473 1409 128=8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1537:segment 9473 1537 128=-4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1665:segment 9473 1665 128=-96:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1793:segment 9473 1793 128=-36:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1921:segment 9473 1921 128=4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2049:segment 9473 2049 128=-20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2177:segment 9473 2177 128=48:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2305:segment 9473 2305 128=16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2433:segment 9473 2433 128=0:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2561:segment 9473 2561 128=-8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2689:segment 9473 2689 128=20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2817:segment 9473 2817 128=28:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2945:segment 9473 2945 128=72:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3073:segment 9473 3073 128=-4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3201:segment 9473 3201 128=4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3329:segment 9473 3329 128=28:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3457:segment 9473 3457 128=20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3585:segment 9473 3585 128=0:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3713:segment 9473 3713 128=52:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3841:segment 9473 3841 128=-88:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3969:segment 9473 3969 128=48:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block4097:segment 9473 4097 128=56:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block4225:segment 9473 4225 128=12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block4353:segment 9473 4353 128=-72:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block4481:segment 9473 4481 128=44:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block4609:segment 9473 4609 128=-12:=by decide +kernel
private theorem combine {b s n m:ℕ} {x y:ℤ} (h:segment b s n=x) (k:segment b (s+n) m=y):segment b s (n+m)=x+y:=by rw [segment_split,h,k]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 120000000 in
theorem value:twist 9473=512:=by
  have h:segment 9473 1 (9473/2)=256:=combine block1 (combine block129 (combine block257 (combine block385 (combine block513 (combine block641 (combine block769 (combine block897 (combine block1025 (combine block1153 (combine block1281 (combine block1409 (combine block1537 (combine block1665 (combine block1793 (combine block1921 (combine block2049 (combine block2177 (combine block2305 (combine block2433 (combine block2561 (combine block2689 (combine block2817 (combine block2945 (combine block3073 (combine block3201 (combine block3329 (combine block3457 (combine block3585 (combine block3713 (combine block3841 (combine block3969 (combine block4097 (combine block4225 (combine block4353 (combine block4481 (block4609))))))))))))))))))))))))))))))))))))
  rw [half_twist (by decide) (by decide),h] <;> decide
end Value9473
namespace Value9497
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1:segment 9497 1 128=-28:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block129:segment 9497 129 128=8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block257:segment 9497 257 128=-20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block385:segment 9497 385 128=20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block513:segment 9497 513 128=4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block641:segment 9497 641 128=0:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block769:segment 9497 769 128=-8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block897:segment 9497 897 128=32:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1025:segment 9497 1025 128=40:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1153:segment 9497 1153 128=0:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1281:segment 9497 1281 128=12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1409:segment 9497 1409 128=-8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1537:segment 9497 1537 128=56:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1665:segment 9497 1665 128=-8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1793:segment 9497 1793 128=56:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1921:segment 9497 1921 128=4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2049:segment 9497 2049 128=8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2177:segment 9497 2177 128=56:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2305:segment 9497 2305 128=-8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2433:segment 9497 2433 128=-60:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2561:segment 9497 2561 128=44:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2689:segment 9497 2689 128=64:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2817:segment 9497 2817 128=92:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2945:segment 9497 2945 128=-36:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3073:segment 9497 3073 128=68:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3201:segment 9497 3201 128=-44:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3329:segment 9497 3329 128=-8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3457:segment 9497 3457 128=-52:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3585:segment 9497 3585 128=-8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3713:segment 9497 3713 128=72:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3841:segment 9497 3841 128=32:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3969:segment 9497 3969 128=-4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block4097:segment 9497 4097 128=32:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block4225:segment 9497 4225 128=-24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block4353:segment 9497 4353 128=-140:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block4481:segment 9497 4481 128=-72:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block4609:segment 9497 4609 128=-36:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block4737:segment 9497 4737 12=8:=by decide +kernel
private theorem combine {b s n m:ℕ} {x y:ℤ} (h:segment b s n=x) (k:segment b (s+n) m=y):segment b s (n+m)=x+y:=by rw [segment_split,h,k]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 120000000 in
theorem value:twist 9497=288:=by
  have h:segment 9497 1 (9497/2)=144:=combine block1 (combine block129 (combine block257 (combine block385 (combine block513 (combine block641 (combine block769 (combine block897 (combine block1025 (combine block1153 (combine block1281 (combine block1409 (combine block1537 (combine block1665 (combine block1793 (combine block1921 (combine block2049 (combine block2177 (combine block2305 (combine block2433 (combine block2561 (combine block2689 (combine block2817 (combine block2945 (combine block3073 (combine block3201 (combine block3329 (combine block3457 (combine block3585 (combine block3713 (combine block3841 (combine block3969 (combine block4097 (combine block4225 (combine block4353 (combine block4481 (combine block4609 (block4737)))))))))))))))))))))))))))))))))))))
  rw [half_twist (by decide) (by decide),h] <;> decide
end Value9497
namespace Value9521
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1:segment 9521 1 128=-16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block129:segment 9521 129 128=-4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block257:segment 9521 257 128=168:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block385:segment 9521 385 128=-76:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block513:segment 9521 513 128=28:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block641:segment 9521 641 128=-16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block769:segment 9521 769 128=-4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block897:segment 9521 897 128=28:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1025:segment 9521 1025 128=-12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1153:segment 9521 1153 128=48:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1281:segment 9521 1281 128=24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1409:segment 9521 1409 128=16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1537:segment 9521 1537 128=-32:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1665:segment 9521 1665 128=-8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1793:segment 9521 1793 128=36:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1921:segment 9521 1921 128=-32:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2049:segment 9521 2049 128=-20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2177:segment 9521 2177 128=-28:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2305:segment 9521 2305 128=24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2433:segment 9521 2433 128=44:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2561:segment 9521 2561 128=16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2689:segment 9521 2689 128=-68:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2817:segment 9521 2817 128=-24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2945:segment 9521 2945 128=36:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3073:segment 9521 3073 128=80:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3201:segment 9521 3201 128=-4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3329:segment 9521 3329 128=60:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3457:segment 9521 3457 128=88:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3585:segment 9521 3585 128=-44:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3713:segment 9521 3713 128=4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3841:segment 9521 3841 128=-20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3969:segment 9521 3969 128=-28:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block4097:segment 9521 4097 128=-36:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block4225:segment 9521 4225 128=56:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block4353:segment 9521 4353 128=60:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block4481:segment 9521 4481 128=4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block4609:segment 9521 4609 128=-36:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block4737:segment 9521 4737 24=-56:=by decide +kernel
private theorem combine {b s n m:ℕ} {x y:ℤ} (h:segment b s n=x) (k:segment b (s+n) m=y):segment b s (n+m)=x+y:=by rw [segment_split,h,k]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 120000000 in
theorem value:twist 9521=512:=by
  have h:segment 9521 1 (9521/2)=256:=combine block1 (combine block129 (combine block257 (combine block385 (combine block513 (combine block641 (combine block769 (combine block897 (combine block1025 (combine block1153 (combine block1281 (combine block1409 (combine block1537 (combine block1665 (combine block1793 (combine block1921 (combine block2049 (combine block2177 (combine block2305 (combine block2433 (combine block2561 (combine block2689 (combine block2817 (combine block2945 (combine block3073 (combine block3201 (combine block3329 (combine block3457 (combine block3585 (combine block3713 (combine block3841 (combine block3969 (combine block4097 (combine block4225 (combine block4353 (combine block4481 (combine block4609 (block4737)))))))))))))))))))))))))))))))))))))
  rw [half_twist (by decide) (by decide),h] <;> decide
end Value9521
namespace Value9601
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1:segment 9601 1 128=92:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block129:segment 9601 129 128=-8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block257:segment 9601 257 128=16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block385:segment 9601 385 128=-8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block513:segment 9601 513 128=-4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block641:segment 9601 641 128=-44:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block769:segment 9601 769 128=28:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block897:segment 9601 897 128=-8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1025:segment 9601 1025 128=-12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1153:segment 9601 1153 128=28:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1281:segment 9601 1281 128=8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1409:segment 9601 1409 128=48:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1537:segment 9601 1537 128=-16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1665:segment 9601 1665 128=-4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1793:segment 9601 1793 128=8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1921:segment 9601 1921 128=0:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2049:segment 9601 2049 128=48:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2177:segment 9601 2177 128=40:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2305:segment 9601 2305 128=56:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2433:segment 9601 2433 128=-24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2561:segment 9601 2561 128=-12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2689:segment 9601 2689 128=-40:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2817:segment 9601 2817 128=36:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2945:segment 9601 2945 128=20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3073:segment 9601 3073 128=52:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3201:segment 9601 3201 128=-8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3329:segment 9601 3329 128=-56:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3457:segment 9601 3457 128=-12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3585:segment 9601 3585 128=36:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3713:segment 9601 3713 128=-64:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3841:segment 9601 3841 128=20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3969:segment 9601 3969 128=68:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block4097:segment 9601 4097 128=-12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block4225:segment 9601 4225 128=12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block4353:segment 9601 4353 128=-12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block4481:segment 9601 4481 128=-24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block4609:segment 9601 4609 128=24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block4737:segment 9601 4737 64=-16:=by decide +kernel
private theorem combine {b s n m:ℕ} {x y:ℤ} (h:segment b s n=x) (k:segment b (s+n) m=y):segment b s (n+m)=x+y:=by rw [segment_split,h,k]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 120000000 in
theorem value:twist 9601=512:=by
  have h:segment 9601 1 (9601/2)=256:=combine block1 (combine block129 (combine block257 (combine block385 (combine block513 (combine block641 (combine block769 (combine block897 (combine block1025 (combine block1153 (combine block1281 (combine block1409 (combine block1537 (combine block1665 (combine block1793 (combine block1921 (combine block2049 (combine block2177 (combine block2305 (combine block2433 (combine block2561 (combine block2689 (combine block2817 (combine block2945 (combine block3073 (combine block3201 (combine block3329 (combine block3457 (combine block3585 (combine block3713 (combine block3841 (combine block3969 (combine block4097 (combine block4225 (combine block4353 (combine block4481 (combine block4609 (block4737)))))))))))))))))))))))))))))))))))))
  rw [half_twist (by decide) (by decide),h] <;> decide
end Value9601
namespace Value9689
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1:segment 9689 1 128=72:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block129:segment 9689 129 128=108:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block257:segment 9689 257 128=-92:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block385:segment 9689 385 128=-8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block513:segment 9689 513 128=32:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block641:segment 9689 641 128=-12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block769:segment 9689 769 128=-8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block897:segment 9689 897 128=4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1025:segment 9689 1025 128=40:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1153:segment 9689 1153 128=-20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1281:segment 9689 1281 128=-24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1409:segment 9689 1409 128=-16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1537:segment 9689 1537 128=-96:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1665:segment 9689 1665 128=-48:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1793:segment 9689 1793 128=-16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1921:segment 9689 1921 128=20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2049:segment 9689 2049 128=0:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2177:segment 9689 2177 128=-68:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2305:segment 9689 2305 128=-20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2433:segment 9689 2433 128=8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2561:segment 9689 2561 128=4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2689:segment 9689 2689 128=32:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2817:segment 9689 2817 128=24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2945:segment 9689 2945 128=-8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3073:segment 9689 3073 128=40:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3201:segment 9689 3201 128=96:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3329:segment 9689 3329 128=8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3457:segment 9689 3457 128=12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3585:segment 9689 3585 128=64:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3713:segment 9689 3713 128=-16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3841:segment 9689 3841 128=-72:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3969:segment 9689 3969 128=-16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block4097:segment 9689 4097 128=-20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block4225:segment 9689 4225 128=-76:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block4353:segment 9689 4353 128=40:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block4481:segment 9689 4481 128=-24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block4609:segment 9689 4609 128=36:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block4737:segment 9689 4737 108=36:=by decide +kernel
private theorem combine {b s n m:ℕ} {x y:ℤ} (h:segment b s n=x) (k:segment b (s+n) m=y):segment b s (n+m)=x+y:=by rw [segment_split,h,k]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 120000000 in
theorem value:twist 9689=32:=by
  have h:segment 9689 1 (9689/2)=16:=combine block1 (combine block129 (combine block257 (combine block385 (combine block513 (combine block641 (combine block769 (combine block897 (combine block1025 (combine block1153 (combine block1281 (combine block1409 (combine block1537 (combine block1665 (combine block1793 (combine block1921 (combine block2049 (combine block2177 (combine block2305 (combine block2433 (combine block2561 (combine block2689 (combine block2817 (combine block2945 (combine block3073 (combine block3201 (combine block3329 (combine block3457 (combine block3585 (combine block3713 (combine block3841 (combine block3969 (combine block4097 (combine block4225 (combine block4353 (combine block4481 (combine block4609 (block4737)))))))))))))))))))))))))))))))))))))
  rw [half_twist (by decide) (by decide),h] <;> decide
end Value9689
namespace Value9697
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1:segment 9697 1 128=44:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block129:segment 9697 129 128=64:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block257:segment 9697 257 128=48:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block385:segment 9697 385 128=-8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block513:segment 9697 513 128=-8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block641:segment 9697 641 128=-8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block769:segment 9697 769 128=-20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block897:segment 9697 897 128=28:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1025:segment 9697 1025 128=12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1153:segment 9697 1153 128=56:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1281:segment 9697 1281 128=16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1409:segment 9697 1409 128=40:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1537:segment 9697 1537 128=-36:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1665:segment 9697 1665 128=-64:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1793:segment 9697 1793 128=12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1921:segment 9697 1921 128=-44:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2049:segment 9697 2049 128=-52:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2177:segment 9697 2177 128=20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2305:segment 9697 2305 128=-52:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2433:segment 9697 2433 128=-4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2561:segment 9697 2561 128=-8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2689:segment 9697 2689 128=-48:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2817:segment 9697 2817 128=32:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2945:segment 9697 2945 128=20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3073:segment 9697 3073 128=-68:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3201:segment 9697 3201 128=-24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3329:segment 9697 3329 128=20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3457:segment 9697 3457 128=-20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3585:segment 9697 3585 128=60:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3713:segment 9697 3713 128=12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3841:segment 9697 3841 128=52:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3969:segment 9697 3969 128=-44:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block4097:segment 9697 4097 128=-48:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block4225:segment 9697 4225 128=4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block4353:segment 9697 4353 128=12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block4481:segment 9697 4481 128=28:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block4609:segment 9697 4609 128=24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block4737:segment 9697 4737 112=16:=by decide +kernel
private theorem combine {b s n m:ℕ} {x y:ℤ} (h:segment b s n=x) (k:segment b (s+n) m=y):segment b s (n+m)=x+y:=by rw [segment_split,h,k]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 120000000 in
theorem value:twist 9697=128:=by
  have h:segment 9697 1 (9697/2)=64:=combine block1 (combine block129 (combine block257 (combine block385 (combine block513 (combine block641 (combine block769 (combine block897 (combine block1025 (combine block1153 (combine block1281 (combine block1409 (combine block1537 (combine block1665 (combine block1793 (combine block1921 (combine block2049 (combine block2177 (combine block2305 (combine block2433 (combine block2561 (combine block2689 (combine block2817 (combine block2945 (combine block3073 (combine block3201 (combine block3329 (combine block3457 (combine block3585 (combine block3713 (combine block3841 (combine block3969 (combine block4097 (combine block4225 (combine block4353 (combine block4481 (combine block4609 (block4737)))))))))))))))))))))))))))))))))))))
  rw [half_twist (by decide) (by decide),h] <;> decide
end Value9697
namespace Value9721
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1:segment 9721 1 128=-28:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block129:segment 9721 129 128=-52:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block257:segment 9721 257 128=-4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block385:segment 9721 385 128=-24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block513:segment 9721 513 128=-44:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block641:segment 9721 641 128=64:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block769:segment 9721 769 128=-44:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block897:segment 9721 897 128=-16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1025:segment 9721 1025 128=28:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1153:segment 9721 1153 128=52:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1281:segment 9721 1281 128=-56:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1409:segment 9721 1409 128=-24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1537:segment 9721 1537 128=20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1665:segment 9721 1665 128=-40:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1793:segment 9721 1793 128=16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1921:segment 9721 1921 128=-32:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2049:segment 9721 2049 128=52:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2177:segment 9721 2177 128=36:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2305:segment 9721 2305 128=-12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2433:segment 9721 2433 128=20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2561:segment 9721 2561 128=32:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2689:segment 9721 2689 128=64:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2817:segment 9721 2817 128=16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2945:segment 9721 2945 128=-32:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3073:segment 9721 3073 128=-4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3201:segment 9721 3201 128=24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3329:segment 9721 3329 128=-8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3457:segment 9721 3457 128=24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3585:segment 9721 3585 128=16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3713:segment 9721 3713 128=-40:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3841:segment 9721 3841 128=-68:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3969:segment 9721 3969 128=-56:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block4097:segment 9721 4097 128=52:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block4225:segment 9721 4225 128=48:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block4353:segment 9721 4353 128=0:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block4481:segment 9721 4481 128=108:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block4609:segment 9721 4609 128=-36:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block4737:segment 9721 4737 124=-36:=by decide +kernel
private theorem combine {b s n m:ℕ} {x y:ℤ} (h:segment b s n=x) (k:segment b (s+n) m=y):segment b s (n+m)=x+y:=by rw [segment_split,h,k]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 120000000 in
theorem value:twist 9721=32:=by
  have h:segment 9721 1 (9721/2)=16:=combine block1 (combine block129 (combine block257 (combine block385 (combine block513 (combine block641 (combine block769 (combine block897 (combine block1025 (combine block1153 (combine block1281 (combine block1409 (combine block1537 (combine block1665 (combine block1793 (combine block1921 (combine block2049 (combine block2177 (combine block2305 (combine block2433 (combine block2561 (combine block2689 (combine block2817 (combine block2945 (combine block3073 (combine block3201 (combine block3329 (combine block3457 (combine block3585 (combine block3713 (combine block3841 (combine block3969 (combine block4097 (combine block4225 (combine block4353 (combine block4481 (combine block4609 (block4737)))))))))))))))))))))))))))))))))))))
  rw [half_twist (by decide) (by decide),h] <;> decide
end Value9721
namespace Value9769
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1:segment 9769 1 128=100:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block129:segment 9769 129 128=-32:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block257:segment 9769 257 128=-12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block385:segment 9769 385 128=-24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block513:segment 9769 513 128=-20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block641:segment 9769 641 128=-68:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block769:segment 9769 769 128=-12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block897:segment 9769 897 128=52:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1025:segment 9769 1025 128=40:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1153:segment 9769 1153 128=-8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1281:segment 9769 1281 128=-24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1409:segment 9769 1409 128=8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1537:segment 9769 1537 128=64:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1665:segment 9769 1665 128=16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1793:segment 9769 1793 128=-40:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1921:segment 9769 1921 128=-4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2049:segment 9769 2049 128=-40:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2177:segment 9769 2177 128=0:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2305:segment 9769 2305 128=-44:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2433:segment 9769 2433 128=32:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2561:segment 9769 2561 128=-4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2689:segment 9769 2689 128=-56:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2817:segment 9769 2817 128=44:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2945:segment 9769 2945 128=-16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3073:segment 9769 3073 128=56:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3201:segment 9769 3201 128=-40:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3329:segment 9769 3329 128=-24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3457:segment 9769 3457 128=-56:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3585:segment 9769 3585 128=-64:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3713:segment 9769 3713 128=-8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3841:segment 9769 3841 128=40:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3969:segment 9769 3969 128=-4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block4097:segment 9769 4097 128=8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block4225:segment 9769 4225 128=-4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block4353:segment 9769 4353 128=32:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block4481:segment 9769 4481 128=64:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block4609:segment 9769 4609 128=96:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block4737:segment 9769 4737 128=12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block4865:segment 9769 4865 20=-44:=by decide +kernel
private theorem combine {b s n m:ℕ} {x y:ℤ} (h:segment b s n=x) (k:segment b (s+n) m=y):segment b s (n+m)=x+y:=by rw [segment_split,h,k]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 120000000 in
theorem value:twist 9769=32:=by
  have h:segment 9769 1 (9769/2)=16:=combine block1 (combine block129 (combine block257 (combine block385 (combine block513 (combine block641 (combine block769 (combine block897 (combine block1025 (combine block1153 (combine block1281 (combine block1409 (combine block1537 (combine block1665 (combine block1793 (combine block1921 (combine block2049 (combine block2177 (combine block2305 (combine block2433 (combine block2561 (combine block2689 (combine block2817 (combine block2945 (combine block3073 (combine block3201 (combine block3329 (combine block3457 (combine block3585 (combine block3713 (combine block3841 (combine block3969 (combine block4097 (combine block4225 (combine block4353 (combine block4481 (combine block4609 (combine block4737 (block4865))))))))))))))))))))))))))))))))))))))
  rw [half_twist (by decide) (by decide),h] <;> decide
end Value9769
namespace Value9817
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1:segment 9817 1 128=8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block129:segment 9817 129 128=-44:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block257:segment 9817 257 128=-24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block385:segment 9817 385 128=-68:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block513:segment 9817 513 128=-8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block641:segment 9817 641 128=-44:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block769:segment 9817 769 128=-16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block897:segment 9817 897 128=-24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1025:segment 9817 1025 128=72:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1153:segment 9817 1153 128=16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1281:segment 9817 1281 128=12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1409:segment 9817 1409 128=12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1537:segment 9817 1537 128=28:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1665:segment 9817 1665 128=8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1793:segment 9817 1793 128=4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1921:segment 9817 1921 128=-4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2049:segment 9817 2049 128=0:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2177:segment 9817 2177 128=-24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2305:segment 9817 2305 128=0:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2433:segment 9817 2433 128=12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2561:segment 9817 2561 128=56:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2689:segment 9817 2689 128=-48:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2817:segment 9817 2817 128=-60:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2945:segment 9817 2945 128=-36:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3073:segment 9817 3073 128=-104:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3201:segment 9817 3201 128=-60:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3329:segment 9817 3329 128=20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3457:segment 9817 3457 128=28:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3585:segment 9817 3585 128=8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3713:segment 9817 3713 128=64:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3841:segment 9817 3841 128=44:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3969:segment 9817 3969 128=64:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block4097:segment 9817 4097 128=48:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block4225:segment 9817 4225 128=-20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block4353:segment 9817 4353 128=88:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block4481:segment 9817 4481 128=28:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block4609:segment 9817 4609 128=60:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block4737:segment 9817 4737 128=-64:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block4865:segment 9817 4865 44=-16:=by decide +kernel
private theorem combine {b s n m:ℕ} {x y:ℤ} (h:segment b s n=x) (k:segment b (s+n) m=y):segment b s (n+m)=x+y:=by rw [segment_split,h,k]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 120000000 in
theorem value:twist 9817=32:=by
  have h:segment 9817 1 (9817/2)=16:=combine block1 (combine block129 (combine block257 (combine block385 (combine block513 (combine block641 (combine block769 (combine block897 (combine block1025 (combine block1153 (combine block1281 (combine block1409 (combine block1537 (combine block1665 (combine block1793 (combine block1921 (combine block2049 (combine block2177 (combine block2305 (combine block2433 (combine block2561 (combine block2689 (combine block2817 (combine block2945 (combine block3073 (combine block3201 (combine block3329 (combine block3457 (combine block3585 (combine block3713 (combine block3841 (combine block3969 (combine block4097 (combine block4225 (combine block4353 (combine block4481 (combine block4609 (combine block4737 (block4865))))))))))))))))))))))))))))))))))))))
  rw [half_twist (by decide) (by decide),h] <;> decide
end Value9817
namespace Value9833
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1:segment 9833 1 128=-12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block129:segment 9833 129 128=20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block257:segment 9833 257 128=52:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block385:segment 9833 385 128=-64:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block513:segment 9833 513 128=56:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block641:segment 9833 641 128=-28:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block769:segment 9833 769 128=8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block897:segment 9833 897 128=-44:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1025:segment 9833 1025 128=-64:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1153:segment 9833 1153 128=88:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1281:segment 9833 1281 128=-40:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1409:segment 9833 1409 128=-32:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1537:segment 9833 1537 128=4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1665:segment 9833 1665 128=-16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1793:segment 9833 1793 128=24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1921:segment 9833 1921 128=36:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2049:segment 9833 2049 128=60:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2177:segment 9833 2177 128=-4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2305:segment 9833 2305 128=-28:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2433:segment 9833 2433 128=12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2561:segment 9833 2561 128=12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2689:segment 9833 2689 128=-20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2817:segment 9833 2817 128=-32:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2945:segment 9833 2945 128=36:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3073:segment 9833 3073 128=60:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3201:segment 9833 3201 128=-20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3329:segment 9833 3329 128=-52:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3457:segment 9833 3457 128=-56:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3585:segment 9833 3585 128=96:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3713:segment 9833 3713 128=-36:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3841:segment 9833 3841 128=-40:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3969:segment 9833 3969 128=-4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block4097:segment 9833 4097 128=24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block4225:segment 9833 4225 128=-32:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block4353:segment 9833 4353 128=24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block4481:segment 9833 4481 128=92:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block4609:segment 9833 4609 128=-68:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block4737:segment 9833 4737 128=0:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block4865:segment 9833 4865 52=4:=by decide +kernel
private theorem combine {b s n m:ℕ} {x y:ℤ} (h:segment b s n=x) (k:segment b (s+n) m=y):segment b s (n+m)=x+y:=by rw [segment_split,h,k]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 120000000 in
theorem value:twist 9833=32:=by
  have h:segment 9833 1 (9833/2)=16:=combine block1 (combine block129 (combine block257 (combine block385 (combine block513 (combine block641 (combine block769 (combine block897 (combine block1025 (combine block1153 (combine block1281 (combine block1409 (combine block1537 (combine block1665 (combine block1793 (combine block1921 (combine block2049 (combine block2177 (combine block2305 (combine block2433 (combine block2561 (combine block2689 (combine block2817 (combine block2945 (combine block3073 (combine block3201 (combine block3329 (combine block3457 (combine block3585 (combine block3713 (combine block3841 (combine block3969 (combine block4097 (combine block4225 (combine block4353 (combine block4481 (combine block4609 (combine block4737 (block4865))))))))))))))))))))))))))))))))))))))
  rw [half_twist (by decide) (by decide),h] <;> decide
end Value9833
namespace Value9929
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1:segment 9929 1 128=80:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block129:segment 9929 129 128=-8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block257:segment 9929 257 128=-44:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block385:segment 9929 385 128=56:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block513:segment 9929 513 128=-16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block641:segment 9929 641 128=-20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block769:segment 9929 769 128=-20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block897:segment 9929 897 128=-68:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1025:segment 9929 1025 128=-44:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1153:segment 9929 1153 128=16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1281:segment 9929 1281 128=-24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1409:segment 9929 1409 128=-32:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1537:segment 9929 1537 128=4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1665:segment 9929 1665 128=-24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1793:segment 9929 1793 128=-68:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1921:segment 9929 1921 128=-4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2049:segment 9929 2049 128=8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2177:segment 9929 2177 128=4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2305:segment 9929 2305 128=36:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2433:segment 9929 2433 128=36:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2561:segment 9929 2561 128=-16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2689:segment 9929 2689 128=-4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2817:segment 9929 2817 128=48:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2945:segment 9929 2945 128=-36:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3073:segment 9929 3073 128=12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3201:segment 9929 3201 128=40:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3329:segment 9929 3329 128=-8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3457:segment 9929 3457 128=-8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3585:segment 9929 3585 128=40:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3713:segment 9929 3713 128=-8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3841:segment 9929 3841 128=8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3969:segment 9929 3969 128=-28:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block4097:segment 9929 4097 128=-28:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block4225:segment 9929 4225 128=40:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block4353:segment 9929 4353 128=68:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block4481:segment 9929 4481 128=40:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block4609:segment 9929 4609 128=-16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block4737:segment 9929 4737 128=8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block4865:segment 9929 4865 100=-4:=by decide +kernel
private theorem combine {b s n m:ℕ} {x y:ℤ} (h:segment b s n=x) (k:segment b (s+n) m=y):segment b s (n+m)=x+y:=by rw [segment_split,h,k]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 120000000 in
theorem value:twist 9929=32:=by
  have h:segment 9929 1 (9929/2)=16:=combine block1 (combine block129 (combine block257 (combine block385 (combine block513 (combine block641 (combine block769 (combine block897 (combine block1025 (combine block1153 (combine block1281 (combine block1409 (combine block1537 (combine block1665 (combine block1793 (combine block1921 (combine block2049 (combine block2177 (combine block2305 (combine block2433 (combine block2561 (combine block2689 (combine block2817 (combine block2945 (combine block3073 (combine block3201 (combine block3329 (combine block3457 (combine block3585 (combine block3713 (combine block3841 (combine block3969 (combine block4097 (combine block4225 (combine block4353 (combine block4481 (combine block4609 (combine block4737 (block4865))))))))))))))))))))))))))))))))))))))
  rw [half_twist (by decide) (by decide),h] <;> decide
end Value9929
private theorem values0 {b:ℕ} (h:b∈([9257,9337,9377,9433,9473,9497,9521,9601,9689,9697,9721,9769]:List ℕ)):twist b≠0:=by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · rw [Value9257.value];decide
  · rw [Value9337.value];decide
  · rw [Value9377.value];decide
  · rw [Value9433.value];decide
  · rw [Value9473.value];decide
  · rw [Value9497.value];decide
  · rw [Value9521.value];decide
  · rw [Value9601.value];decide
  · rw [Value9689.value];decide
  · rw [Value9697.value];decide
  · rw [Value9721.value];decide
  · rw [Value9769.value];decide
private theorem values1 {b:ℕ} (h:b∈([9817,9833,9929]:List ℕ)):twist b≠0:=by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl
  · rw [Value9817.value];decide
  · rw [Value9833.value];decide
  · rw [Value9929.value];decide
set_option maxRecDepth 32000 in
set_option maxHeartbeats 80000000 in
private theorem census {b:ℕ} (h:b∈([9257,9337,9377,9433,9473,9497,9521,9601,9689,9697,9721,9769,9817,9833,9929]:List ℕ)):b%2=1 ∧ twist b≠0:=by
  have odd:([9257,9337,9377,9433,9473,9497,9521,9601,9689,9697,9721,9769,9817,9833,9929]:List ℕ).all (fun t=>decide (t%2=1))=true:=by decide +kernel
  refine ⟨of_decide_eq_true (List.all_eq_true.mp odd b h),?_⟩
  have eq:([9257,9337,9377,9433,9473,9497,9521,9601,9689,9697,9721,9769,9817,9833,9929]:List ℕ)=([[9257,9337,9377,9433,9473,9497,9521,9601,9689,9697,9721,9769],[9817,9833,9929]]:List (List ℕ)).flatten:=by decide +kernel
  rw [eq,List.mem_flatten] at h
  obtain ⟨t,ht,hb⟩:=h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl
  · exact values0 hb
  · exact values1 hb
end PowerfulEuclid.LinkedTwistPrimeFourB
open PowerfulEuclid.LinkedTwistPrimeFourB
theorem PowerfulEuclid.VerifiedTwists.PrimeFourB : OMA.R_mo_191889_R1_H1_R1_H1_R2_H2_R1_H2_R1_H4_R1.H2 :=by
  intro w law b mem
  have same:w=canonical:=canonical_unique law
  subst w
  obtain ⟨odd,z⟩:=census mem
  intro vanishes
  exact z ((canonical_value b odd).symm.trans vanishes)
