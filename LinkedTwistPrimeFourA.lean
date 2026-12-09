import OMAReductions.R_mo_191889_R1_H1_R1_H1_R2_H2_R1_H2_R1_H4_R1
import Mathlib
/-! The normalized level-64 character sums on the listed parameters are nonzero. The Euclidean paths and the quadratic characters are evaluated in bounded blocks. Credit: @Oceanswave. -/
namespace PowerfulEuclid.LinkedTwistPrimeFourA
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
namespace Value8537
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1:segment 8537 1 128=56:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block129:segment 8537 129 128=36:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block257:segment 8537 257 128=-72:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block385:segment 8537 385 128=56:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block513:segment 8537 513 128=32:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block641:segment 8537 641 128=-8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block769:segment 8537 769 128=48:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block897:segment 8537 897 128=40:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1025:segment 8537 1025 128=24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1153:segment 8537 1153 128=-52:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1281:segment 8537 1281 128=56:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1409:segment 8537 1409 128=-84:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1537:segment 8537 1537 128=-16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1665:segment 8537 1665 128=-20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1793:segment 8537 1793 128=-8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1921:segment 8537 1921 128=-64:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2049:segment 8537 2049 128=-28:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2177:segment 8537 2177 128=0:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2305:segment 8537 2305 128=-56:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2433:segment 8537 2433 128=8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2561:segment 8537 2561 128=-4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2689:segment 8537 2689 128=4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2817:segment 8537 2817 128=84:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2945:segment 8537 2945 128=-8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3073:segment 8537 3073 128=60:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3201:segment 8537 3201 128=-28:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3329:segment 8537 3329 128=40:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3457:segment 8537 3457 128=-16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3585:segment 8537 3585 128=16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3713:segment 8537 3713 128=20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3841:segment 8537 3841 128=32:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3969:segment 8537 3969 128=-124:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block4097:segment 8537 4097 128=0:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block4225:segment 8537 4225 44=-8:=by decide +kernel
private theorem combine {b s n m:ℕ} {x y:ℤ} (h:segment b s n=x) (k:segment b (s+n) m=y):segment b s (n+m)=x+y:=by rw [segment_split,h,k]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 120000000 in
theorem value:twist 8537=32:=by
  have h:segment 8537 1 (8537/2)=16:=combine block1 (combine block129 (combine block257 (combine block385 (combine block513 (combine block641 (combine block769 (combine block897 (combine block1025 (combine block1153 (combine block1281 (combine block1409 (combine block1537 (combine block1665 (combine block1793 (combine block1921 (combine block2049 (combine block2177 (combine block2305 (combine block2433 (combine block2561 (combine block2689 (combine block2817 (combine block2945 (combine block3073 (combine block3201 (combine block3329 (combine block3457 (combine block3585 (combine block3713 (combine block3841 (combine block3969 (combine block4097 (block4225)))))))))))))))))))))))))))))))))
  rw [half_twist (by decide) (by decide),h] <;> decide
end Value8537
namespace Value8609
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1:segment 8609 1 128=-8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block129:segment 8609 129 128=84:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block257:segment 8609 257 128=12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block385:segment 8609 385 128=56:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block513:segment 8609 513 128=16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block641:segment 8609 641 128=-76:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block769:segment 8609 769 128=44:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block897:segment 8609 897 128=0:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1025:segment 8609 1025 128=20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1153:segment 8609 1153 128=-16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1281:segment 8609 1281 128=-40:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1409:segment 8609 1409 128=8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1537:segment 8609 1537 128=8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1665:segment 8609 1665 128=84:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1793:segment 8609 1793 128=36:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1921:segment 8609 1921 128=60:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2049:segment 8609 2049 128=-20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2177:segment 8609 2177 128=72:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2305:segment 8609 2305 128=0:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2433:segment 8609 2433 128=48:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2561:segment 8609 2561 128=-8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2689:segment 8609 2689 128=-28:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2817:segment 8609 2817 128=20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2945:segment 8609 2945 128=48:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3073:segment 8609 3073 128=-8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3201:segment 8609 3201 128=20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3329:segment 8609 3329 128=-8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3457:segment 8609 3457 128=32:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3585:segment 8609 3585 128=-48:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3713:segment 8609 3713 128=-20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3841:segment 8609 3841 128=-36:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3969:segment 8609 3969 128=-60:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block4097:segment 8609 4097 128=-40:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block4225:segment 8609 4225 80=4:=by decide +kernel
private theorem combine {b s n m:ℕ} {x y:ℤ} (h:segment b s n=x) (k:segment b (s+n) m=y):segment b s (n+m)=x+y:=by rw [segment_split,h,k]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 120000000 in
theorem value:twist 8609=512:=by
  have h:segment 8609 1 (8609/2)=256:=combine block1 (combine block129 (combine block257 (combine block385 (combine block513 (combine block641 (combine block769 (combine block897 (combine block1025 (combine block1153 (combine block1281 (combine block1409 (combine block1537 (combine block1665 (combine block1793 (combine block1921 (combine block2049 (combine block2177 (combine block2305 (combine block2433 (combine block2561 (combine block2689 (combine block2817 (combine block2945 (combine block3073 (combine block3201 (combine block3329 (combine block3457 (combine block3585 (combine block3713 (combine block3841 (combine block3969 (combine block4097 (block4225)))))))))))))))))))))))))))))))))
  rw [half_twist (by decide) (by decide),h] <;> decide
end Value8609
namespace Value8641
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1:segment 8641 1 128=64:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block129:segment 8641 129 128=8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block257:segment 8641 257 128=8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block385:segment 8641 385 128=-40:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block513:segment 8641 513 128=24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block641:segment 8641 641 128=0:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block769:segment 8641 769 128=12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block897:segment 8641 897 128=-52:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1025:segment 8641 1025 128=-36:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1153:segment 8641 1153 128=4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1281:segment 8641 1281 128=44:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1409:segment 8641 1409 128=48:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1537:segment 8641 1537 128=108:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1665:segment 8641 1665 128=0:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1793:segment 8641 1793 128=-40:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1921:segment 8641 1921 128=-28:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2049:segment 8641 2049 128=-32:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2177:segment 8641 2177 128=-4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2305:segment 8641 2305 128=-44:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2433:segment 8641 2433 128=44:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2561:segment 8641 2561 128=-12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2689:segment 8641 2689 128=44:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2817:segment 8641 2817 128=24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2945:segment 8641 2945 128=68:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3073:segment 8641 3073 128=16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3201:segment 8641 3201 128=20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3329:segment 8641 3329 128=-8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3457:segment 8641 3457 128=-4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3585:segment 8641 3585 128=24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3713:segment 8641 3713 128=64:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3841:segment 8641 3841 128=-24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3969:segment 8641 3969 128=-52:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block4097:segment 8641 4097 128=0:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block4225:segment 8641 4225 96=8:=by decide +kernel
private theorem combine {b s n m:ℕ} {x y:ℤ} (h:segment b s n=x) (k:segment b (s+n) m=y):segment b s (n+m)=x+y:=by rw [segment_split,h,k]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 120000000 in
theorem value:twist 8641=512:=by
  have h:segment 8641 1 (8641/2)=256:=combine block1 (combine block129 (combine block257 (combine block385 (combine block513 (combine block641 (combine block769 (combine block897 (combine block1025 (combine block1153 (combine block1281 (combine block1409 (combine block1537 (combine block1665 (combine block1793 (combine block1921 (combine block2049 (combine block2177 (combine block2305 (combine block2433 (combine block2561 (combine block2689 (combine block2817 (combine block2945 (combine block3073 (combine block3201 (combine block3329 (combine block3457 (combine block3585 (combine block3713 (combine block3841 (combine block3969 (combine block4097 (block4225)))))))))))))))))))))))))))))))))
  rw [half_twist (by decide) (by decide),h] <;> decide
end Value8641
namespace Value8681
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1:segment 8681 1 128=44:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block129:segment 8681 129 128=24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block257:segment 8681 257 128=-4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block385:segment 8681 385 128=-64:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block513:segment 8681 513 128=-20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block641:segment 8681 641 128=-8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block769:segment 8681 769 128=28:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block897:segment 8681 897 128=76:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1025:segment 8681 1025 128=-24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1153:segment 8681 1153 128=-28:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1281:segment 8681 1281 128=-8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1409:segment 8681 1409 128=-64:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1537:segment 8681 1537 128=-24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1665:segment 8681 1665 128=20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1793:segment 8681 1793 128=48:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1921:segment 8681 1921 128=-20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2049:segment 8681 2049 128=-48:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2177:segment 8681 2177 128=-36:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2305:segment 8681 2305 128=-12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2433:segment 8681 2433 128=12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2561:segment 8681 2561 128=-32:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2689:segment 8681 2689 128=-12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2817:segment 8681 2817 128=116:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2945:segment 8681 2945 128=16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3073:segment 8681 3073 128=0:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3201:segment 8681 3201 128=32:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3329:segment 8681 3329 128=-44:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3457:segment 8681 3457 128=60:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3585:segment 8681 3585 128=28:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3713:segment 8681 3713 128=0:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3841:segment 8681 3841 128=-52:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3969:segment 8681 3969 128=4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block4097:segment 8681 4097 128=40:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block4225:segment 8681 4225 116=-32:=by decide +kernel
private theorem combine {b s n m:ℕ} {x y:ℤ} (h:segment b s n=x) (k:segment b (s+n) m=y):segment b s (n+m)=x+y:=by rw [segment_split,h,k]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 120000000 in
theorem value:twist 8681=32:=by
  have h:segment 8681 1 (8681/2)=16:=combine block1 (combine block129 (combine block257 (combine block385 (combine block513 (combine block641 (combine block769 (combine block897 (combine block1025 (combine block1153 (combine block1281 (combine block1409 (combine block1537 (combine block1665 (combine block1793 (combine block1921 (combine block2049 (combine block2177 (combine block2305 (combine block2433 (combine block2561 (combine block2689 (combine block2817 (combine block2945 (combine block3073 (combine block3201 (combine block3329 (combine block3457 (combine block3585 (combine block3713 (combine block3841 (combine block3969 (combine block4097 (block4225)))))))))))))))))))))))))))))))))
  rw [half_twist (by decide) (by decide),h] <;> decide
end Value8681
namespace Value8689
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1:segment 8689 1 128=32:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block129:segment 8689 129 128=40:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block257:segment 8689 257 128=-8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block385:segment 8689 385 128=40:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block513:segment 8689 513 128=4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block641:segment 8689 641 128=20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block769:segment 8689 769 128=16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block897:segment 8689 897 128=44:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1025:segment 8689 1025 128=-12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1153:segment 8689 1153 128=4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1281:segment 8689 1281 128=48:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1409:segment 8689 1409 128=16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1537:segment 8689 1537 128=-124:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1665:segment 8689 1665 128=-8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1793:segment 8689 1793 128=12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1921:segment 8689 1921 128=44:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2049:segment 8689 2049 128=12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2177:segment 8689 2177 128=60:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2305:segment 8689 2305 128=-64:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2433:segment 8689 2433 128=-44:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2561:segment 8689 2561 128=40:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2689:segment 8689 2689 128=-48:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2817:segment 8689 2817 128=8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2945:segment 8689 2945 128=-16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3073:segment 8689 3073 128=24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3201:segment 8689 3201 128=-16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3329:segment 8689 3329 128=-20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3457:segment 8689 3457 128=12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3585:segment 8689 3585 128=4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3713:segment 8689 3713 128=-44:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3841:segment 8689 3841 128=40:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3969:segment 8689 3969 128=-24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block4097:segment 8689 4097 128=-72:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block4225:segment 8689 4225 120=44:=by decide +kernel
private theorem combine {b s n m:ℕ} {x y:ℤ} (h:segment b s n=x) (k:segment b (s+n) m=y):segment b s (n+m)=x+y:=by rw [segment_split,h,k]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 120000000 in
theorem value:twist 8689=128:=by
  have h:segment 8689 1 (8689/2)=64:=combine block1 (combine block129 (combine block257 (combine block385 (combine block513 (combine block641 (combine block769 (combine block897 (combine block1025 (combine block1153 (combine block1281 (combine block1409 (combine block1537 (combine block1665 (combine block1793 (combine block1921 (combine block2049 (combine block2177 (combine block2305 (combine block2433 (combine block2561 (combine block2689 (combine block2817 (combine block2945 (combine block3073 (combine block3201 (combine block3329 (combine block3457 (combine block3585 (combine block3713 (combine block3841 (combine block3969 (combine block4097 (block4225)))))))))))))))))))))))))))))))))
  rw [half_twist (by decide) (by decide),h] <;> decide
end Value8689
namespace Value8713
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1:segment 8713 1 128=52:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block129:segment 8713 129 128=-48:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block257:segment 8713 257 128=52:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block385:segment 8713 385 128=-12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block513:segment 8713 513 128=-36:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block641:segment 8713 641 128=4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block769:segment 8713 769 128=32:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block897:segment 8713 897 128=64:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1025:segment 8713 1025 128=-4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1153:segment 8713 1153 128=-104:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1281:segment 8713 1281 128=36:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1409:segment 8713 1409 128=56:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1537:segment 8713 1537 128=-24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1665:segment 8713 1665 128=-60:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1793:segment 8713 1793 128=-20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1921:segment 8713 1921 128=-36:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2049:segment 8713 2049 128=4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2177:segment 8713 2177 128=-12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2305:segment 8713 2305 128=8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2433:segment 8713 2433 128=20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2561:segment 8713 2561 128=12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2689:segment 8713 2689 128=-8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2817:segment 8713 2817 128=60:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2945:segment 8713 2945 128=40:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3073:segment 8713 3073 128=-56:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3201:segment 8713 3201 128=24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3329:segment 8713 3329 128=56:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3457:segment 8713 3457 128=8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3585:segment 8713 3585 128=44:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3713:segment 8713 3713 128=20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3841:segment 8713 3841 128=-12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3969:segment 8713 3969 128=12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block4097:segment 8713 4097 128=44:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block4225:segment 8713 4225 128=-72:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block4353:segment 8713 4353 4=0:=by decide +kernel
private theorem combine {b s n m:ℕ} {x y:ℤ} (h:segment b s n=x) (k:segment b (s+n) m=y):segment b s (n+m)=x+y:=by rw [segment_split,h,k]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 120000000 in
theorem value:twist 8713=288:=by
  have h:segment 8713 1 (8713/2)=144:=combine block1 (combine block129 (combine block257 (combine block385 (combine block513 (combine block641 (combine block769 (combine block897 (combine block1025 (combine block1153 (combine block1281 (combine block1409 (combine block1537 (combine block1665 (combine block1793 (combine block1921 (combine block2049 (combine block2177 (combine block2305 (combine block2433 (combine block2561 (combine block2689 (combine block2817 (combine block2945 (combine block3073 (combine block3201 (combine block3329 (combine block3457 (combine block3585 (combine block3713 (combine block3841 (combine block3969 (combine block4097 (combine block4225 (block4353))))))))))))))))))))))))))))))))))
  rw [half_twist (by decide) (by decide),h] <;> decide
end Value8713
namespace Value8761
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1:segment 8761 1 128=92:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block129:segment 8761 129 128=-32:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block257:segment 8761 257 128=52:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block385:segment 8761 385 128=0:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block513:segment 8761 513 128=-72:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block641:segment 8761 641 128=-24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block769:segment 8761 769 128=-20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block897:segment 8761 897 128=12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1025:segment 8761 1025 128=-16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1153:segment 8761 1153 128=32:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1281:segment 8761 1281 128=28:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1409:segment 8761 1409 128=4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1537:segment 8761 1537 128=20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1665:segment 8761 1665 128=68:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1793:segment 8761 1793 128=-52:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1921:segment 8761 1921 128=-20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2049:segment 8761 2049 128=56:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2177:segment 8761 2177 128=48:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2305:segment 8761 2305 128=-80:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2433:segment 8761 2433 128=16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2561:segment 8761 2561 128=44:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2689:segment 8761 2689 128=-60:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2817:segment 8761 2817 128=-24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2945:segment 8761 2945 128=-72:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3073:segment 8761 3073 128=0:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3201:segment 8761 3201 128=4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3329:segment 8761 3329 128=-84:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3457:segment 8761 3457 128=-56:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3585:segment 8761 3585 128=-48:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3713:segment 8761 3713 128=8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3841:segment 8761 3841 128=64:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3969:segment 8761 3969 128=16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block4097:segment 8761 4097 128=40:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block4225:segment 8761 4225 128=64:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block4353:segment 8761 4353 28=8:=by decide +kernel
private theorem combine {b s n m:ℕ} {x y:ℤ} (h:segment b s n=x) (k:segment b (s+n) m=y):segment b s (n+m)=x+y:=by rw [segment_split,h,k]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 120000000 in
theorem value:twist 8761=32:=by
  have h:segment 8761 1 (8761/2)=16:=combine block1 (combine block129 (combine block257 (combine block385 (combine block513 (combine block641 (combine block769 (combine block897 (combine block1025 (combine block1153 (combine block1281 (combine block1409 (combine block1537 (combine block1665 (combine block1793 (combine block1921 (combine block2049 (combine block2177 (combine block2305 (combine block2433 (combine block2561 (combine block2689 (combine block2817 (combine block2945 (combine block3073 (combine block3201 (combine block3329 (combine block3457 (combine block3585 (combine block3713 (combine block3841 (combine block3969 (combine block4097 (combine block4225 (block4353))))))))))))))))))))))))))))))))))
  rw [half_twist (by decide) (by decide),h] <;> decide
end Value8761
namespace Value8849
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1:segment 8849 1 128=76:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block129:segment 8849 129 128=-36:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block257:segment 8849 257 128=-36:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block385:segment 8849 385 128=-88:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block513:segment 8849 513 128=0:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block641:segment 8849 641 128=16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block769:segment 8849 769 128=36:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block897:segment 8849 897 128=-4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1025:segment 8849 1025 128=12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1153:segment 8849 1153 128=-48:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1281:segment 8849 1281 128=4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1409:segment 8849 1409 128=-68:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1537:segment 8849 1537 128=28:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1665:segment 8849 1665 128=8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1793:segment 8849 1793 128=-48:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1921:segment 8849 1921 128=-56:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2049:segment 8849 2049 128=-36:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2177:segment 8849 2177 128=24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2305:segment 8849 2305 128=-28:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2433:segment 8849 2433 128=48:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2561:segment 8849 2561 128=24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2689:segment 8849 2689 128=-4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2817:segment 8849 2817 128=28:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2945:segment 8849 2945 128=120:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3073:segment 8849 3073 128=80:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3201:segment 8849 3201 128=-16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3329:segment 8849 3329 128=-24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3457:segment 8849 3457 128=12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3585:segment 8849 3585 128=-24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3713:segment 8849 3713 128=32:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3841:segment 8849 3841 128=0:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3969:segment 8849 3969 128=-52:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block4097:segment 8849 4097 128=68:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block4225:segment 8849 4225 128=32:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block4353:segment 8849 4353 72=-16:=by decide +kernel
private theorem combine {b s n m:ℕ} {x y:ℤ} (h:segment b s n=x) (k:segment b (s+n) m=y):segment b s (n+m)=x+y:=by rw [segment_split,h,k]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 120000000 in
theorem value:twist 8849=128:=by
  have h:segment 8849 1 (8849/2)=64:=combine block1 (combine block129 (combine block257 (combine block385 (combine block513 (combine block641 (combine block769 (combine block897 (combine block1025 (combine block1153 (combine block1281 (combine block1409 (combine block1537 (combine block1665 (combine block1793 (combine block1921 (combine block2049 (combine block2177 (combine block2305 (combine block2433 (combine block2561 (combine block2689 (combine block2817 (combine block2945 (combine block3073 (combine block3201 (combine block3329 (combine block3457 (combine block3585 (combine block3713 (combine block3841 (combine block3969 (combine block4097 (combine block4225 (block4353))))))))))))))))))))))))))))))))))
  rw [half_twist (by decide) (by decide),h] <;> decide
end Value8849
namespace Value8929
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1:segment 8929 1 128=100:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block129:segment 8929 129 128=28:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block257:segment 8929 257 128=-32:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block385:segment 8929 385 128=76:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block513:segment 8929 513 128=20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block641:segment 8929 641 128=-44:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block769:segment 8929 769 128=8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block897:segment 8929 897 128=36:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1025:segment 8929 1025 128=-8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1153:segment 8929 1153 128=-20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1281:segment 8929 1281 128=52:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1409:segment 8929 1409 128=84:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1537:segment 8929 1537 128=-96:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1665:segment 8929 1665 128=80:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1793:segment 8929 1793 128=12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1921:segment 8929 1921 128=20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2049:segment 8929 2049 128=60:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2177:segment 8929 2177 128=0:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2305:segment 8929 2305 128=36:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2433:segment 8929 2433 128=-88:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2561:segment 8929 2561 128=48:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2689:segment 8929 2689 128=-20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2817:segment 8929 2817 128=20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2945:segment 8929 2945 128=-40:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3073:segment 8929 3073 128=-72:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3201:segment 8929 3201 128=4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3329:segment 8929 3329 128=-32:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3457:segment 8929 3457 128=-36:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3585:segment 8929 3585 128=28:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3713:segment 8929 3713 128=-20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3841:segment 8929 3841 128=-76:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3969:segment 8929 3969 128=-36:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block4097:segment 8929 4097 128=-16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block4225:segment 8929 4225 128=4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block4353:segment 8929 4353 112=-16:=by decide +kernel
private theorem combine {b s n m:ℕ} {x y:ℤ} (h:segment b s n=x) (k:segment b (s+n) m=y):segment b s (n+m)=x+y:=by rw [segment_split,h,k]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 120000000 in
theorem value:twist 8929=128:=by
  have h:segment 8929 1 (8929/2)=64:=combine block1 (combine block129 (combine block257 (combine block385 (combine block513 (combine block641 (combine block769 (combine block897 (combine block1025 (combine block1153 (combine block1281 (combine block1409 (combine block1537 (combine block1665 (combine block1793 (combine block1921 (combine block2049 (combine block2177 (combine block2305 (combine block2433 (combine block2561 (combine block2689 (combine block2817 (combine block2945 (combine block3073 (combine block3201 (combine block3329 (combine block3457 (combine block3585 (combine block3713 (combine block3841 (combine block3969 (combine block4097 (combine block4225 (block4353))))))))))))))))))))))))))))))))))
  rw [half_twist (by decide) (by decide),h] <;> decide
end Value8929
namespace Value8969
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1:segment 8969 1 128=4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block129:segment 8969 129 128=40:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block257:segment 8969 257 128=-92:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block385:segment 8969 385 128=0:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block513:segment 8969 513 128=0:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block641:segment 8969 641 128=-44:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block769:segment 8969 769 128=44:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block897:segment 8969 897 128=-8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1025:segment 8969 1025 128=-4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1153:segment 8969 1153 128=60:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1281:segment 8969 1281 128=-20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1409:segment 8969 1409 128=-32:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1537:segment 8969 1537 128=-32:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1665:segment 8969 1665 128=68:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1793:segment 8969 1793 128=-48:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1921:segment 8969 1921 128=-28:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2049:segment 8969 2049 128=-20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2177:segment 8969 2177 128=-16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2305:segment 8969 2305 128=-48:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2433:segment 8969 2433 128=72:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2561:segment 8969 2561 128=8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2689:segment 8969 2689 128=-4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2817:segment 8969 2817 128=48:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2945:segment 8969 2945 128=108:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3073:segment 8969 3073 128=-68:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3201:segment 8969 3201 128=16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3329:segment 8969 3329 128=20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3457:segment 8969 3457 128=-4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3585:segment 8969 3585 128=0:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3713:segment 8969 3713 128=-4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3841:segment 8969 3841 128=-32:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3969:segment 8969 3969 128=-8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block4097:segment 8969 4097 128=-36:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block4225:segment 8969 4225 128=92:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block4353:segment 8969 4353 128=-16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block4481:segment 8969 4481 4=0:=by decide +kernel
private theorem combine {b s n m:ℕ} {x y:ℤ} (h:segment b s n=x) (k:segment b (s+n) m=y):segment b s (n+m)=x+y:=by rw [segment_split,h,k]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 120000000 in
theorem value:twist 8969=32:=by
  have h:segment 8969 1 (8969/2)=16:=combine block1 (combine block129 (combine block257 (combine block385 (combine block513 (combine block641 (combine block769 (combine block897 (combine block1025 (combine block1153 (combine block1281 (combine block1409 (combine block1537 (combine block1665 (combine block1793 (combine block1921 (combine block2049 (combine block2177 (combine block2305 (combine block2433 (combine block2561 (combine block2689 (combine block2817 (combine block2945 (combine block3073 (combine block3201 (combine block3329 (combine block3457 (combine block3585 (combine block3713 (combine block3841 (combine block3969 (combine block4097 (combine block4225 (combine block4353 (block4481)))))))))))))))))))))))))))))))))))
  rw [half_twist (by decide) (by decide),h] <;> decide
end Value8969
namespace Value9001
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1:segment 9001 1 128=52:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block129:segment 9001 129 128=28:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block257:segment 9001 257 128=-36:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block385:segment 9001 385 128=32:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block513:segment 9001 513 128=12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block641:segment 9001 641 128=40:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block769:segment 9001 769 128=-60:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block897:segment 9001 897 128=20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1025:segment 9001 1025 128=0:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1153:segment 9001 1153 128=-24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1281:segment 9001 1281 128=40:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1409:segment 9001 1409 128=4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1537:segment 9001 1537 128=-28:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1665:segment 9001 1665 128=24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1793:segment 9001 1793 128=4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1921:segment 9001 1921 128=-56:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2049:segment 9001 2049 128=40:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2177:segment 9001 2177 128=8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2305:segment 9001 2305 128=-16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2433:segment 9001 2433 128=-52:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2561:segment 9001 2561 128=40:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2689:segment 9001 2689 128=-16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2817:segment 9001 2817 128=68:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2945:segment 9001 2945 128=-24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3073:segment 9001 3073 128=16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3201:segment 9001 3201 128=44:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3329:segment 9001 3329 128=-24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3457:segment 9001 3457 128=64:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3585:segment 9001 3585 128=24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3713:segment 9001 3713 128=-24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3841:segment 9001 3841 128=20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3969:segment 9001 3969 128=16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block4097:segment 9001 4097 128=0:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block4225:segment 9001 4225 128=-40:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block4353:segment 9001 4353 128=-36:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block4481:segment 9001 4481 20=-16:=by decide +kernel
private theorem combine {b s n m:ℕ} {x y:ℤ} (h:segment b s n=x) (k:segment b (s+n) m=y):segment b s (n+m)=x+y:=by rw [segment_split,h,k]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 120000000 in
theorem value:twist 9001=288:=by
  have h:segment 9001 1 (9001/2)=144:=combine block1 (combine block129 (combine block257 (combine block385 (combine block513 (combine block641 (combine block769 (combine block897 (combine block1025 (combine block1153 (combine block1281 (combine block1409 (combine block1537 (combine block1665 (combine block1793 (combine block1921 (combine block2049 (combine block2177 (combine block2305 (combine block2433 (combine block2561 (combine block2689 (combine block2817 (combine block2945 (combine block3073 (combine block3201 (combine block3329 (combine block3457 (combine block3585 (combine block3713 (combine block3841 (combine block3969 (combine block4097 (combine block4225 (combine block4353 (block4481)))))))))))))))))))))))))))))))))))
  rw [half_twist (by decide) (by decide),h] <;> decide
end Value9001
namespace Value9041
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1:segment 9041 1 128=88:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block129:segment 9041 129 128=16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block257:segment 9041 257 128=44:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block385:segment 9041 385 128=24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block513:segment 9041 513 128=-24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block641:segment 9041 641 128=-12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block769:segment 9041 769 128=40:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block897:segment 9041 897 128=4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1025:segment 9041 1025 128=40:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1153:segment 9041 1153 128=-8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1281:segment 9041 1281 128=44:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1409:segment 9041 1409 128=-24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1537:segment 9041 1537 128=32:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1665:segment 9041 1665 128=-64:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1793:segment 9041 1793 128=-8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1921:segment 9041 1921 128=-44:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2049:segment 9041 2049 128=-16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2177:segment 9041 2177 128=-4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2305:segment 9041 2305 128=24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2433:segment 9041 2433 128=68:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2561:segment 9041 2561 128=12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2689:segment 9041 2689 128=40:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2817:segment 9041 2817 128=28:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2945:segment 9041 2945 128=52:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3073:segment 9041 3073 128=-8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3201:segment 9041 3201 128=4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3329:segment 9041 3329 128=8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3457:segment 9041 3457 128=0:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3585:segment 9041 3585 128=76:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3713:segment 9041 3713 128=36:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3841:segment 9041 3841 128=4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3969:segment 9041 3969 128=-72:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block4097:segment 9041 4097 128=164:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block4225:segment 9041 4225 128=-8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block4353:segment 9041 4353 128=36:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block4481:segment 9041 4481 40=-16:=by decide +kernel
private theorem combine {b s n m:ℕ} {x y:ℤ} (h:segment b s n=x) (k:segment b (s+n) m=y):segment b s (n+m)=x+y:=by rw [segment_split,h,k]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 120000000 in
theorem value:twist 9041=1152:=by
  have h:segment 9041 1 (9041/2)=576:=combine block1 (combine block129 (combine block257 (combine block385 (combine block513 (combine block641 (combine block769 (combine block897 (combine block1025 (combine block1153 (combine block1281 (combine block1409 (combine block1537 (combine block1665 (combine block1793 (combine block1921 (combine block2049 (combine block2177 (combine block2305 (combine block2433 (combine block2561 (combine block2689 (combine block2817 (combine block2945 (combine block3073 (combine block3201 (combine block3329 (combine block3457 (combine block3585 (combine block3713 (combine block3841 (combine block3969 (combine block4097 (combine block4225 (combine block4353 (block4481)))))))))))))))))))))))))))))))))))
  rw [half_twist (by decide) (by decide),h] <;> decide
end Value9041
namespace Value9049
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1:segment 9049 1 128=20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block129:segment 9049 129 128=84:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block257:segment 9049 257 128=20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block385:segment 9049 385 128=-12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block513:segment 9049 513 128=12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block641:segment 9049 641 128=60:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block769:segment 9049 769 128=72:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block897:segment 9049 897 128=12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1025:segment 9049 1025 128=-24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1153:segment 9049 1153 128=-20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1281:segment 9049 1281 128=-84:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1409:segment 9049 1409 128=-80:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1537:segment 9049 1537 128=-32:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1665:segment 9049 1665 128=40:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1793:segment 9049 1793 128=8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1921:segment 9049 1921 128=-24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2049:segment 9049 2049 128=-104:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2177:segment 9049 2177 128=-44:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2305:segment 9049 2305 128=-16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2433:segment 9049 2433 128=-32:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2561:segment 9049 2561 128=76:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2689:segment 9049 2689 128=48:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2817:segment 9049 2817 128=-16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2945:segment 9049 2945 128=-76:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3073:segment 9049 3073 128=-72:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3201:segment 9049 3201 128=-28:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3329:segment 9049 3329 128=48:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3457:segment 9049 3457 128=32:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3585:segment 9049 3585 128=12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3713:segment 9049 3713 128=-20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3841:segment 9049 3841 128=40:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3969:segment 9049 3969 128=-20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block4097:segment 9049 4097 128=104:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block4225:segment 9049 4225 128=40:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block4353:segment 9049 4353 128=-12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block4481:segment 9049 4481 44=4:=by decide +kernel
private theorem combine {b s n m:ℕ} {x y:ℤ} (h:segment b s n=x) (k:segment b (s+n) m=y):segment b s (n+m)=x+y:=by rw [segment_split,h,k]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 120000000 in
theorem value:twist 9049=32:=by
  have h:segment 9049 1 (9049/2)=16:=combine block1 (combine block129 (combine block257 (combine block385 (combine block513 (combine block641 (combine block769 (combine block897 (combine block1025 (combine block1153 (combine block1281 (combine block1409 (combine block1537 (combine block1665 (combine block1793 (combine block1921 (combine block2049 (combine block2177 (combine block2305 (combine block2433 (combine block2561 (combine block2689 (combine block2817 (combine block2945 (combine block3073 (combine block3201 (combine block3329 (combine block3457 (combine block3585 (combine block3713 (combine block3841 (combine block3969 (combine block4097 (combine block4225 (combine block4353 (block4481)))))))))))))))))))))))))))))))))))
  rw [half_twist (by decide) (by decide),h] <;> decide
end Value9049
namespace Value9137
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1:segment 9137 1 128=-8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block129:segment 9137 129 128=36:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block257:segment 9137 257 128=44:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block385:segment 9137 385 128=8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block513:segment 9137 513 128=32:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block641:segment 9137 641 128=-12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block769:segment 9137 769 128=24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block897:segment 9137 897 128=-12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1025:segment 9137 1025 128=48:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1153:segment 9137 1153 128=20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1281:segment 9137 1281 128=-32:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1409:segment 9137 1409 128=48:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1537:segment 9137 1537 128=44:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1665:segment 9137 1665 128=-72:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1793:segment 9137 1793 128=-32:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1921:segment 9137 1921 128=-28:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2049:segment 9137 2049 128=32:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2177:segment 9137 2177 128=28:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2305:segment 9137 2305 128=72:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2433:segment 9137 2433 128=4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2561:segment 9137 2561 128=-12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2689:segment 9137 2689 128=-8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2817:segment 9137 2817 128=52:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2945:segment 9137 2945 128=-28:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3073:segment 9137 3073 128=0:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3201:segment 9137 3201 128=-56:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3329:segment 9137 3329 128=16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3457:segment 9137 3457 128=64:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3585:segment 9137 3585 128=40:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3713:segment 9137 3713 128=-44:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3841:segment 9137 3841 128=-60:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3969:segment 9137 3969 128=-40:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block4097:segment 9137 4097 128=104:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block4225:segment 9137 4225 128=-32:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block4353:segment 9137 4353 128=20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block4481:segment 9137 4481 88=-4:=by decide +kernel
private theorem combine {b s n m:ℕ} {x y:ℤ} (h:segment b s n=x) (k:segment b (s+n) m=y):segment b s (n+m)=x+y:=by rw [segment_split,h,k]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 120000000 in
theorem value:twist 9137=512:=by
  have h:segment 9137 1 (9137/2)=256:=combine block1 (combine block129 (combine block257 (combine block385 (combine block513 (combine block641 (combine block769 (combine block897 (combine block1025 (combine block1153 (combine block1281 (combine block1409 (combine block1537 (combine block1665 (combine block1793 (combine block1921 (combine block2049 (combine block2177 (combine block2305 (combine block2433 (combine block2561 (combine block2689 (combine block2817 (combine block2945 (combine block3073 (combine block3201 (combine block3329 (combine block3457 (combine block3585 (combine block3713 (combine block3841 (combine block3969 (combine block4097 (combine block4225 (combine block4353 (block4481)))))))))))))))))))))))))))))))))))
  rw [half_twist (by decide) (by decide),h] <;> decide
end Value9137
namespace Value9161
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1:segment 9161 1 128=-12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block129:segment 9161 129 128=16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block257:segment 9161 257 128=-56:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block385:segment 9161 385 128=76:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block513:segment 9161 513 128=32:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block641:segment 9161 641 128=16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block769:segment 9161 769 128=-12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block897:segment 9161 897 128=16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1025:segment 9161 1025 128=56:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1153:segment 9161 1153 128=-12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1281:segment 9161 1281 128=0:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1409:segment 9161 1409 128=-44:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1537:segment 9161 1537 128=4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1665:segment 9161 1665 128=36:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1793:segment 9161 1793 128=20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1921:segment 9161 1921 128=-24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2049:segment 9161 2049 128=-24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2177:segment 9161 2177 128=-4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2305:segment 9161 2305 128=-12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2433:segment 9161 2433 128=-64:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2561:segment 9161 2561 128=72:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2689:segment 9161 2689 128=44:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2817:segment 9161 2817 128=44:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2945:segment 9161 2945 128=24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3073:segment 9161 3073 128=-28:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3201:segment 9161 3201 128=-8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3329:segment 9161 3329 128=20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3457:segment 9161 3457 128=-36:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3585:segment 9161 3585 128=0:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3713:segment 9161 3713 128=24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3841:segment 9161 3841 128=64:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3969:segment 9161 3969 128=-20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block4097:segment 9161 4097 128=-52:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block4225:segment 9161 4225 128=-52:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block4353:segment 9161 4353 128=64:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block4481:segment 9161 4481 100=-24:=by decide +kernel
private theorem combine {b s n m:ℕ} {x y:ℤ} (h:segment b s n=x) (k:segment b (s+n) m=y):segment b s (n+m)=x+y:=by rw [segment_split,h,k]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 120000000 in
theorem value:twist 9161=288:=by
  have h:segment 9161 1 (9161/2)=144:=combine block1 (combine block129 (combine block257 (combine block385 (combine block513 (combine block641 (combine block769 (combine block897 (combine block1025 (combine block1153 (combine block1281 (combine block1409 (combine block1537 (combine block1665 (combine block1793 (combine block1921 (combine block2049 (combine block2177 (combine block2305 (combine block2433 (combine block2561 (combine block2689 (combine block2817 (combine block2945 (combine block3073 (combine block3201 (combine block3329 (combine block3457 (combine block3585 (combine block3713 (combine block3841 (combine block3969 (combine block4097 (combine block4225 (combine block4353 (block4481)))))))))))))))))))))))))))))))))))
  rw [half_twist (by decide) (by decide),h] <;> decide
end Value9161
namespace Value9209
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1:segment 9209 1 128=-24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block129:segment 9209 129 128=-4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block257:segment 9209 257 128=-28:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block385:segment 9209 385 128=-68:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block513:segment 9209 513 128=28:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block641:segment 9209 641 128=24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block769:segment 9209 769 128=32:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block897:segment 9209 897 128=52:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1025:segment 9209 1025 128=8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1153:segment 9209 1153 128=16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1281:segment 9209 1281 128=0:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1409:segment 9209 1409 128=-32:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1537:segment 9209 1537 128=4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1665:segment 9209 1665 128=-32:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1793:segment 9209 1793 128=32:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1921:segment 9209 1921 128=4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2049:segment 9209 2049 128=-48:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2177:segment 9209 2177 128=-32:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2305:segment 9209 2305 128=-4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2433:segment 9209 2433 128=-20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2561:segment 9209 2561 128=48:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2689:segment 9209 2689 128=40:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2817:segment 9209 2817 128=8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2945:segment 9209 2945 128=64:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3073:segment 9209 3073 128=44:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3201:segment 9209 3201 128=-64:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3329:segment 9209 3329 128=48:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3457:segment 9209 3457 128=-32:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3585:segment 9209 3585 128=60:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3713:segment 9209 3713 128=-40:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3841:segment 9209 3841 128=32:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3969:segment 9209 3969 128=-8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block4097:segment 9209 4097 128=-44:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block4225:segment 9209 4225 128=112:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block4353:segment 9209 4353 128=44:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block4481:segment 9209 4481 124=-76:=by decide +kernel
private theorem combine {b s n m:ℕ} {x y:ℤ} (h:segment b s n=x) (k:segment b (s+n) m=y):segment b s (n+m)=x+y:=by rw [segment_split,h,k]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 120000000 in
theorem value:twist 9209=288:=by
  have h:segment 9209 1 (9209/2)=144:=combine block1 (combine block129 (combine block257 (combine block385 (combine block513 (combine block641 (combine block769 (combine block897 (combine block1025 (combine block1153 (combine block1281 (combine block1409 (combine block1537 (combine block1665 (combine block1793 (combine block1921 (combine block2049 (combine block2177 (combine block2305 (combine block2433 (combine block2561 (combine block2689 (combine block2817 (combine block2945 (combine block3073 (combine block3201 (combine block3329 (combine block3457 (combine block3585 (combine block3713 (combine block3841 (combine block3969 (combine block4097 (combine block4225 (combine block4353 (block4481)))))))))))))))))))))))))))))))))))
  rw [half_twist (by decide) (by decide),h] <;> decide
end Value9209
namespace Value9241
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1:segment 9241 1 128=40:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block129:segment 9241 129 128=36:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block257:segment 9241 257 128=0:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block385:segment 9241 385 128=72:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block513:segment 9241 513 128=-32:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block641:segment 9241 641 128=-116:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block769:segment 9241 769 128=40:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block897:segment 9241 897 128=-64:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1025:segment 9241 1025 128=56:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1153:segment 9241 1153 128=16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1281:segment 9241 1281 128=-8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1409:segment 9241 1409 128=20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1537:segment 9241 1537 128=32:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1665:segment 9241 1665 128=24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1793:segment 9241 1793 128=36:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1921:segment 9241 1921 128=-52:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2049:segment 9241 2049 128=-20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2177:segment 9241 2177 128=12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2305:segment 9241 2305 128=-60:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2433:segment 9241 2433 128=-12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2561:segment 9241 2561 128=-72:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2689:segment 9241 2689 128=56:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2817:segment 9241 2817 128=20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2945:segment 9241 2945 128=24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3073:segment 9241 3073 128=-32:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3201:segment 9241 3201 128=28:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3329:segment 9241 3329 128=8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3457:segment 9241 3457 128=16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3585:segment 9241 3585 128=4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3713:segment 9241 3713 128=-56:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3841:segment 9241 3841 128=48:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3969:segment 9241 3969 128=-48:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block4097:segment 9241 4097 128=-68:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block4225:segment 9241 4225 128=64:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block4353:segment 9241 4353 128=-4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block4481:segment 9241 4481 128=24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block4609:segment 9241 4609 12=-16:=by decide +kernel
private theorem combine {b s n m:ℕ} {x y:ℤ} (h:segment b s n=x) (k:segment b (s+n) m=y):segment b s (n+m)=x+y:=by rw [segment_split,h,k]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 120000000 in
theorem value:twist 9241=32:=by
  have h:segment 9241 1 (9241/2)=16:=combine block1 (combine block129 (combine block257 (combine block385 (combine block513 (combine block641 (combine block769 (combine block897 (combine block1025 (combine block1153 (combine block1281 (combine block1409 (combine block1537 (combine block1665 (combine block1793 (combine block1921 (combine block2049 (combine block2177 (combine block2305 (combine block2433 (combine block2561 (combine block2689 (combine block2817 (combine block2945 (combine block3073 (combine block3201 (combine block3329 (combine block3457 (combine block3585 (combine block3713 (combine block3841 (combine block3969 (combine block4097 (combine block4225 (combine block4353 (combine block4481 (block4609))))))))))))))))))))))))))))))))))))
  rw [half_twist (by decide) (by decide),h] <;> decide
end Value9241
private theorem values0 {b:ℕ} (h:b∈([8537,8609,8641,8681,8689,8713,8761,8849,8929,8969,9001,9041]:List ℕ)):twist b≠0:=by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · rw [Value8537.value];decide
  · rw [Value8609.value];decide
  · rw [Value8641.value];decide
  · rw [Value8681.value];decide
  · rw [Value8689.value];decide
  · rw [Value8713.value];decide
  · rw [Value8761.value];decide
  · rw [Value8849.value];decide
  · rw [Value8929.value];decide
  · rw [Value8969.value];decide
  · rw [Value9001.value];decide
  · rw [Value9041.value];decide
private theorem values1 {b:ℕ} (h:b∈([9049,9137,9161,9209,9241]:List ℕ)):twist b≠0:=by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl
  · rw [Value9049.value];decide
  · rw [Value9137.value];decide
  · rw [Value9161.value];decide
  · rw [Value9209.value];decide
  · rw [Value9241.value];decide
set_option maxRecDepth 32000 in
set_option maxHeartbeats 80000000 in
private theorem census {b:ℕ} (h:b∈([8537,8609,8641,8681,8689,8713,8761,8849,8929,8969,9001,9041,9049,9137,9161,9209,9241]:List ℕ)):b%2=1 ∧ twist b≠0:=by
  have odd:([8537,8609,8641,8681,8689,8713,8761,8849,8929,8969,9001,9041,9049,9137,9161,9209,9241]:List ℕ).all (fun t=>decide (t%2=1))=true:=by decide +kernel
  refine ⟨of_decide_eq_true (List.all_eq_true.mp odd b h),?_⟩
  have eq:([8537,8609,8641,8681,8689,8713,8761,8849,8929,8969,9001,9041,9049,9137,9161,9209,9241]:List ℕ)=([[8537,8609,8641,8681,8689,8713,8761,8849,8929,8969,9001,9041],[9049,9137,9161,9209,9241]]:List (List ℕ)).flatten:=by decide +kernel
  rw [eq,List.mem_flatten] at h
  obtain ⟨t,ht,hb⟩:=h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl
  · exact values0 hb
  · exact values1 hb
end PowerfulEuclid.LinkedTwistPrimeFourA
open PowerfulEuclid.LinkedTwistPrimeFourA
theorem PowerfulEuclid.VerifiedTwists.PrimeFourA : OMA.R_mo_191889_R1_H1_R1_H1_R2_H2_R1_H2_R1_H4_R1.H1 :=by
  intro w law b mem
  have same:w=canonical:=canonical_unique law
  subst w
  obtain ⟨odd,z⟩:=census mem
  intro vanishes
  exact z ((canonical_value b odd).symm.trans vanishes)
