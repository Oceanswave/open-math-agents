import OMAReductions.R_mo_191889_R1_H1_R1_H1_R2_H2_R1_H2_R1
import Mathlib
/-! The normalized level-64 character sums on the listed parameters are nonzero. The Euclidean paths and the quadratic characters are evaluated in bounded blocks. Credit: @Oceanswave. -/
namespace PowerfulEuclid.LinkedTwistPrimeThree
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
namespace Value7129
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1:segment 7129 1 128=96:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block129:segment 7129 129 128=72:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block257:segment 7129 257 128=-32:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block385:segment 7129 385 128=52:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block513:segment 7129 513 128=52:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block641:segment 7129 641 128=112:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block769:segment 7129 769 128=12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block897:segment 7129 897 128=72:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1025:segment 7129 1025 128=-24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1153:segment 7129 1153 128=-64:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1281:segment 7129 1281 128=96:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1409:segment 7129 1409 128=16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1537:segment 7129 1537 128=-4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1665:segment 7129 1665 128=-44:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1793:segment 7129 1793 128=16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1921:segment 7129 1921 128=24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2049:segment 7129 2049 128=92:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2177:segment 7129 2177 128=28:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2305:segment 7129 2305 128=-36:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2433:segment 7129 2433 128=-8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2561:segment 7129 2561 128=56:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2689:segment 7129 2689 128=48:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2817:segment 7129 2817 128=-36:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2945:segment 7129 2945 128=84:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3073:segment 7129 3073 128=36:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3201:segment 7129 3201 128=56:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3329:segment 7129 3329 128=44:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3457:segment 7129 3457 108=-32:=by decide +kernel
private theorem combine {b s n m:ℕ} {x y:ℤ} (h:segment b s n=x) (k:segment b (s+n) m=y):segment b s (n+m)=x+y:=by rw [segment_split,h,k]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 120000000 in
theorem value:twist 7129=1568:=by
  have h:segment 7129 1 (7129/2)=784:=combine block1 (combine block129 (combine block257 (combine block385 (combine block513 (combine block641 (combine block769 (combine block897 (combine block1025 (combine block1153 (combine block1281 (combine block1409 (combine block1537 (combine block1665 (combine block1793 (combine block1921 (combine block2049 (combine block2177 (combine block2305 (combine block2433 (combine block2561 (combine block2689 (combine block2817 (combine block2945 (combine block3073 (combine block3201 (combine block3329 (block3457)))))))))))))))))))))))))))
  rw [half_twist (by decide) (by decide),h] <;> decide
end Value7129
namespace Value7177
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1:segment 7177 1 128=100:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block129:segment 7177 129 128=12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block257:segment 7177 257 128=-56:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block385:segment 7177 385 128=20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block513:segment 7177 513 128=-4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block641:segment 7177 641 128=-4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block769:segment 7177 769 128=4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block897:segment 7177 897 128=4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1025:segment 7177 1025 128=16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1153:segment 7177 1153 128=-44:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1281:segment 7177 1281 128=-20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1409:segment 7177 1409 128=-64:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1537:segment 7177 1537 128=-64:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1665:segment 7177 1665 128=-40:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1793:segment 7177 1793 128=16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1921:segment 7177 1921 128=-12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2049:segment 7177 2049 128=32:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2177:segment 7177 2177 128=12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2305:segment 7177 2305 128=-16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2433:segment 7177 2433 128=4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2561:segment 7177 2561 128=64:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2689:segment 7177 2689 128=-16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2817:segment 7177 2817 128=44:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2945:segment 7177 2945 128=-12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3073:segment 7177 3073 128=-36:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3201:segment 7177 3201 128=8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3329:segment 7177 3329 128=108:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3457:segment 7177 3457 128=-36:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3585:segment 7177 3585 4=-4:=by decide +kernel
private theorem combine {b s n m:ℕ} {x y:ℤ} (h:segment b s n=x) (k:segment b (s+n) m=y):segment b s (n+m)=x+y:=by rw [segment_split,h,k]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 120000000 in
theorem value:twist 7177=32:=by
  have h:segment 7177 1 (7177/2)=16:=combine block1 (combine block129 (combine block257 (combine block385 (combine block513 (combine block641 (combine block769 (combine block897 (combine block1025 (combine block1153 (combine block1281 (combine block1409 (combine block1537 (combine block1665 (combine block1793 (combine block1921 (combine block2049 (combine block2177 (combine block2305 (combine block2433 (combine block2561 (combine block2689 (combine block2817 (combine block2945 (combine block3073 (combine block3201 (combine block3329 (combine block3457 (block3585))))))))))))))))))))))))))))
  rw [half_twist (by decide) (by decide),h] <;> decide
end Value7177
namespace Value7193
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1:segment 7193 1 128=-4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block129:segment 7193 129 128=-28:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block257:segment 7193 257 128=-84:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block385:segment 7193 385 128=108:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block513:segment 7193 513 128=-8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block641:segment 7193 641 128=-12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block769:segment 7193 769 128=8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block897:segment 7193 897 128=8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1025:segment 7193 1025 128=0:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1153:segment 7193 1153 128=-28:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1281:segment 7193 1281 128=-52:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1409:segment 7193 1409 128=56:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1537:segment 7193 1537 128=24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1665:segment 7193 1665 128=-60:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1793:segment 7193 1793 128=40:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1921:segment 7193 1921 128=-28:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2049:segment 7193 2049 128=-60:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2177:segment 7193 2177 128=-12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2305:segment 7193 2305 128=48:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2433:segment 7193 2433 128=76:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2561:segment 7193 2561 128=52:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2689:segment 7193 2689 128=88:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2817:segment 7193 2817 128=36:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2945:segment 7193 2945 128=-12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3073:segment 7193 3073 128=8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3201:segment 7193 3201 128=20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3329:segment 7193 3329 128=-52:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3457:segment 7193 3457 128=12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3585:segment 7193 3585 12=0:=by decide +kernel
private theorem combine {b s n m:ℕ} {x y:ℤ} (h:segment b s n=x) (k:segment b (s+n) m=y):segment b s (n+m)=x+y:=by rw [segment_split,h,k]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 120000000 in
theorem value:twist 7193=288:=by
  have h:segment 7193 1 (7193/2)=144:=combine block1 (combine block129 (combine block257 (combine block385 (combine block513 (combine block641 (combine block769 (combine block897 (combine block1025 (combine block1153 (combine block1281 (combine block1409 (combine block1537 (combine block1665 (combine block1793 (combine block1921 (combine block2049 (combine block2177 (combine block2305 (combine block2433 (combine block2561 (combine block2689 (combine block2817 (combine block2945 (combine block3073 (combine block3201 (combine block3329 (combine block3457 (block3585))))))))))))))))))))))))))))
  rw [half_twist (by decide) (by decide),h] <;> decide
end Value7193
namespace Value7297
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1:segment 7297 1 128=28:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block129:segment 7297 129 128=-68:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block257:segment 7297 257 128=-12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block385:segment 7297 385 128=-4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block513:segment 7297 513 128=44:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block641:segment 7297 641 128=24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block769:segment 7297 769 128=-60:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block897:segment 7297 897 128=4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1025:segment 7297 1025 128=24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1153:segment 7297 1153 128=12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1281:segment 7297 1281 128=16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1409:segment 7297 1409 128=-88:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1537:segment 7297 1537 128=0:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1665:segment 7297 1665 128=-4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1793:segment 7297 1793 128=-8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1921:segment 7297 1921 128=24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2049:segment 7297 2049 128=-24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2177:segment 7297 2177 128=44:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2305:segment 7297 2305 128=12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2433:segment 7297 2433 128=56:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2561:segment 7297 2561 128=-32:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2689:segment 7297 2689 128=-28:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2817:segment 7297 2817 128=84:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2945:segment 7297 2945 128=24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3073:segment 7297 3073 128=8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3201:segment 7297 3201 128=32:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3329:segment 7297 3329 128=-28:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3457:segment 7297 3457 128=-24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3585:segment 7297 3585 64=8:=by decide +kernel
private theorem combine {b s n m:ℕ} {x y:ℤ} (h:segment b s n=x) (k:segment b (s+n) m=y):segment b s (n+m)=x+y:=by rw [segment_split,h,k]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 120000000 in
theorem value:twist 7297=128:=by
  have h:segment 7297 1 (7297/2)=64:=combine block1 (combine block129 (combine block257 (combine block385 (combine block513 (combine block641 (combine block769 (combine block897 (combine block1025 (combine block1153 (combine block1281 (combine block1409 (combine block1537 (combine block1665 (combine block1793 (combine block1921 (combine block2049 (combine block2177 (combine block2305 (combine block2433 (combine block2561 (combine block2689 (combine block2817 (combine block2945 (combine block3073 (combine block3201 (combine block3329 (combine block3457 (block3585))))))))))))))))))))))))))))
  rw [half_twist (by decide) (by decide),h] <;> decide
end Value7297
namespace Value7321
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1:segment 7321 1 128=44:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block129:segment 7321 129 128=100:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block257:segment 7321 257 128=96:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block385:segment 7321 385 128=-40:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block513:segment 7321 513 128=-20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block641:segment 7321 641 128=44:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block769:segment 7321 769 128=4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block897:segment 7321 897 128=52:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1025:segment 7321 1025 128=48:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1153:segment 7321 1153 128=20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1281:segment 7321 1281 128=-20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1409:segment 7321 1409 128=40:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1537:segment 7321 1537 128=48:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1665:segment 7321 1665 128=12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1793:segment 7321 1793 128=-24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1921:segment 7321 1921 128=-48:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2049:segment 7321 2049 128=32:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2177:segment 7321 2177 128=12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2305:segment 7321 2305 128=-96:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2433:segment 7321 2433 128=-84:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2561:segment 7321 2561 128=-4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2689:segment 7321 2689 128=84:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2817:segment 7321 2817 128=-24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2945:segment 7321 2945 128=-72:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3073:segment 7321 3073 128=28:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3201:segment 7321 3201 128=-44:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3329:segment 7321 3329 128=20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3457:segment 7321 3457 128=-24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3585:segment 7321 3585 76=-40:=by decide +kernel
private theorem combine {b s n m:ℕ} {x y:ℤ} (h:segment b s n=x) (k:segment b (s+n) m=y):segment b s (n+m)=x+y:=by rw [segment_split,h,k]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 120000000 in
theorem value:twist 7321=288:=by
  have h:segment 7321 1 (7321/2)=144:=combine block1 (combine block129 (combine block257 (combine block385 (combine block513 (combine block641 (combine block769 (combine block897 (combine block1025 (combine block1153 (combine block1281 (combine block1409 (combine block1537 (combine block1665 (combine block1793 (combine block1921 (combine block2049 (combine block2177 (combine block2305 (combine block2433 (combine block2561 (combine block2689 (combine block2817 (combine block2945 (combine block3073 (combine block3201 (combine block3329 (combine block3457 (block3585))))))))))))))))))))))))))))
  rw [half_twist (by decide) (by decide),h] <;> decide
end Value7321
namespace Value7369
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1:segment 7369 1 128=108:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block129:segment 7369 129 128=40:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block257:segment 7369 257 128=-20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block385:segment 7369 385 128=8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block513:segment 7369 513 128=16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block641:segment 7369 641 128=60:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block769:segment 7369 769 128=56:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block897:segment 7369 897 128=-28:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1025:segment 7369 1025 128=-16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1153:segment 7369 1153 128=-12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1281:segment 7369 1281 128=8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1409:segment 7369 1409 128=24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1537:segment 7369 1537 128=-24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1665:segment 7369 1665 128=-20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1793:segment 7369 1793 128=-32:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1921:segment 7369 1921 128=-52:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2049:segment 7369 2049 128=0:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2177:segment 7369 2177 128=28:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2305:segment 7369 2305 128=92:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2433:segment 7369 2433 128=-44:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2561:segment 7369 2561 128=44:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2689:segment 7369 2689 128=32:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2817:segment 7369 2817 128=8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2945:segment 7369 2945 128=40:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3073:segment 7369 3073 128=44:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3201:segment 7369 3201 128=-20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3329:segment 7369 3329 128=40:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3457:segment 7369 3457 128=36:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3585:segment 7369 3585 100=-16:=by decide +kernel
private theorem combine {b s n m:ℕ} {x y:ℤ} (h:segment b s n=x) (k:segment b (s+n) m=y):segment b s (n+m)=x+y:=by rw [segment_split,h,k]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 120000000 in
theorem value:twist 7369=800:=by
  have h:segment 7369 1 (7369/2)=400:=combine block1 (combine block129 (combine block257 (combine block385 (combine block513 (combine block641 (combine block769 (combine block897 (combine block1025 (combine block1153 (combine block1281 (combine block1409 (combine block1537 (combine block1665 (combine block1793 (combine block1921 (combine block2049 (combine block2177 (combine block2305 (combine block2433 (combine block2561 (combine block2689 (combine block2817 (combine block2945 (combine block3073 (combine block3201 (combine block3329 (combine block3457 (block3585))))))))))))))))))))))))))))
  rw [half_twist (by decide) (by decide),h] <;> decide
end Value7369
namespace Value7393
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1:segment 7393 1 128=32:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block129:segment 7393 129 128=-16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block257:segment 7393 257 128=32:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block385:segment 7393 385 128=-40:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block513:segment 7393 513 128=80:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block641:segment 7393 641 128=-20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block769:segment 7393 769 128=96:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block897:segment 7393 897 128=-32:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1025:segment 7393 1025 128=8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1153:segment 7393 1153 128=36:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1281:segment 7393 1281 128=-8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1409:segment 7393 1409 128=-40:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1537:segment 7393 1537 128=-40:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1665:segment 7393 1665 128=-52:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1793:segment 7393 1793 128=-28:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1921:segment 7393 1921 128=60:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2049:segment 7393 2049 128=-28:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2177:segment 7393 2177 128=-12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2305:segment 7393 2305 128=48:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2433:segment 7393 2433 128=-64:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2561:segment 7393 2561 128=36:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2689:segment 7393 2689 128=-36:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2817:segment 7393 2817 128=-4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2945:segment 7393 2945 128=80:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3073:segment 7393 3073 128=0:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3201:segment 7393 3201 128=28:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3329:segment 7393 3329 128=60:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3457:segment 7393 3457 128=-52:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3585:segment 7393 3585 112=-60:=by decide +kernel
private theorem combine {b s n m:ℕ} {x y:ℤ} (h:segment b s n=x) (k:segment b (s+n) m=y):segment b s (n+m)=x+y:=by rw [segment_split,h,k]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 120000000 in
theorem value:twist 7393=128:=by
  have h:segment 7393 1 (7393/2)=64:=combine block1 (combine block129 (combine block257 (combine block385 (combine block513 (combine block641 (combine block769 (combine block897 (combine block1025 (combine block1153 (combine block1281 (combine block1409 (combine block1537 (combine block1665 (combine block1793 (combine block1921 (combine block2049 (combine block2177 (combine block2305 (combine block2433 (combine block2561 (combine block2689 (combine block2817 (combine block2945 (combine block3073 (combine block3201 (combine block3329 (combine block3457 (block3585))))))))))))))))))))))))))))
  rw [half_twist (by decide) (by decide),h] <;> decide
end Value7393
namespace Value7417
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1:segment 7417 1 128=36:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block129:segment 7417 129 128=64:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block257:segment 7417 257 128=68:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block385:segment 7417 385 128=16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block513:segment 7417 513 128=64:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block641:segment 7417 641 128=-60:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block769:segment 7417 769 128=4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block897:segment 7417 897 128=-44:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1025:segment 7417 1025 128=-16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1153:segment 7417 1153 128=-8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1281:segment 7417 1281 128=4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1409:segment 7417 1409 128=-48:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1537:segment 7417 1537 128=-16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1665:segment 7417 1665 128=16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1793:segment 7417 1793 128=0:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1921:segment 7417 1921 128=32:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2049:segment 7417 2049 128=-20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2177:segment 7417 2177 128=52:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2305:segment 7417 2305 128=-28:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2433:segment 7417 2433 128=-40:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2561:segment 7417 2561 128=20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2689:segment 7417 2689 128=-36:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2817:segment 7417 2817 128=16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2945:segment 7417 2945 128=64:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3073:segment 7417 3073 128=16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3201:segment 7417 3201 128=-72:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3329:segment 7417 3329 128=32:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3457:segment 7417 3457 128=-16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3585:segment 7417 3585 124=44:=by decide +kernel
private theorem combine {b s n m:ℕ} {x y:ℤ} (h:segment b s n=x) (k:segment b (s+n) m=y):segment b s (n+m)=x+y:=by rw [segment_split,h,k]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 120000000 in
theorem value:twist 7417=288:=by
  have h:segment 7417 1 (7417/2)=144:=combine block1 (combine block129 (combine block257 (combine block385 (combine block513 (combine block641 (combine block769 (combine block897 (combine block1025 (combine block1153 (combine block1281 (combine block1409 (combine block1537 (combine block1665 (combine block1793 (combine block1921 (combine block2049 (combine block2177 (combine block2305 (combine block2433 (combine block2561 (combine block2689 (combine block2817 (combine block2945 (combine block3073 (combine block3201 (combine block3329 (combine block3457 (block3585))))))))))))))))))))))))))))
  rw [half_twist (by decide) (by decide),h] <;> decide
end Value7417
namespace Value7433
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1:segment 7433 1 128=12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block129:segment 7433 129 128=-8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block257:segment 7433 257 128=-4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block385:segment 7433 385 128=44:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block513:segment 7433 513 128=-8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block641:segment 7433 641 128=-4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block769:segment 7433 769 128=-64:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block897:segment 7433 897 128=-44:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1025:segment 7433 1025 128=52:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1153:segment 7433 1153 128=-4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1281:segment 7433 1281 128=-20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1409:segment 7433 1409 128=-68:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1537:segment 7433 1537 128=24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1665:segment 7433 1665 128=60:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1793:segment 7433 1793 128=-36:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1921:segment 7433 1921 128=-48:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2049:segment 7433 2049 128=0:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2177:segment 7433 2177 128=60:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2305:segment 7433 2305 128=32:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2433:segment 7433 2433 128=56:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2561:segment 7433 2561 128=24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2689:segment 7433 2689 128=72:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2817:segment 7433 2817 128=44:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2945:segment 7433 2945 128=-40:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3073:segment 7433 3073 128=72:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3201:segment 7433 3201 128=76:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3329:segment 7433 3329 128=4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3457:segment 7433 3457 128=-148:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3585:segment 7433 3585 128=0:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3713:segment 7433 3713 4=8:=by decide +kernel
private theorem combine {b s n m:ℕ} {x y:ℤ} (h:segment b s n=x) (k:segment b (s+n) m=y):segment b s (n+m)=x+y:=by rw [segment_split,h,k]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 120000000 in
theorem value:twist 7433=288:=by
  have h:segment 7433 1 (7433/2)=144:=combine block1 (combine block129 (combine block257 (combine block385 (combine block513 (combine block641 (combine block769 (combine block897 (combine block1025 (combine block1153 (combine block1281 (combine block1409 (combine block1537 (combine block1665 (combine block1793 (combine block1921 (combine block2049 (combine block2177 (combine block2305 (combine block2433 (combine block2561 (combine block2689 (combine block2817 (combine block2945 (combine block3073 (combine block3201 (combine block3329 (combine block3457 (combine block3585 (block3713)))))))))))))))))))))))))))))
  rw [half_twist (by decide) (by decide),h] <;> decide
end Value7433
namespace Value7457
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1:segment 7457 1 128=-48:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block129:segment 7457 129 128=4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block257:segment 7457 257 128=-24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block385:segment 7457 385 128=48:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block513:segment 7457 513 128=-20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block641:segment 7457 641 128=4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block769:segment 7457 769 128=-32:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block897:segment 7457 897 128=8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1025:segment 7457 1025 128=32:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1153:segment 7457 1153 128=-28:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1281:segment 7457 1281 128=-56:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1409:segment 7457 1409 128=-24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1537:segment 7457 1537 128=16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1665:segment 7457 1665 128=68:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1793:segment 7457 1793 128=-48:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1921:segment 7457 1921 128=0:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2049:segment 7457 2049 128=56:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2177:segment 7457 2177 128=40:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2305:segment 7457 2305 128=-4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2433:segment 7457 2433 128=52:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2561:segment 7457 2561 128=-24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2689:segment 7457 2689 128=28:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2817:segment 7457 2817 128=4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2945:segment 7457 2945 128=40:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3073:segment 7457 3073 128=56:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3201:segment 7457 3201 128=40:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3329:segment 7457 3329 128=-64:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3457:segment 7457 3457 128=-36:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3585:segment 7457 3585 128=-20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3713:segment 7457 3713 16=-4:=by decide +kernel
private theorem combine {b s n m:ℕ} {x y:ℤ} (h:segment b s n=x) (k:segment b (s+n) m=y):segment b s (n+m)=x+y:=by rw [segment_split,h,k]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 120000000 in
theorem value:twist 7457=128:=by
  have h:segment 7457 1 (7457/2)=64:=combine block1 (combine block129 (combine block257 (combine block385 (combine block513 (combine block641 (combine block769 (combine block897 (combine block1025 (combine block1153 (combine block1281 (combine block1409 (combine block1537 (combine block1665 (combine block1793 (combine block1921 (combine block2049 (combine block2177 (combine block2305 (combine block2433 (combine block2561 (combine block2689 (combine block2817 (combine block2945 (combine block3073 (combine block3201 (combine block3329 (combine block3457 (combine block3585 (block3713)))))))))))))))))))))))))))))
  rw [half_twist (by decide) (by decide),h] <;> decide
end Value7457
namespace Value7481
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1:segment 7481 1 128=112:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block129:segment 7481 129 128=-36:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block257:segment 7481 257 128=16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block385:segment 7481 385 128=-12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block513:segment 7481 513 128=32:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block641:segment 7481 641 128=-44:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block769:segment 7481 769 128=36:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block897:segment 7481 897 128=12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1025:segment 7481 1025 128=-16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1153:segment 7481 1153 128=24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1281:segment 7481 1281 128=96:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1409:segment 7481 1409 128=36:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1537:segment 7481 1537 128=-12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1665:segment 7481 1665 128=-4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1793:segment 7481 1793 128=-20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1921:segment 7481 1921 128=32:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2049:segment 7481 2049 128=56:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2177:segment 7481 2177 128=-20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2305:segment 7481 2305 128=28:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2433:segment 7481 2433 128=60:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2561:segment 7481 2561 128=0:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2689:segment 7481 2689 128=56:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2817:segment 7481 2817 128=-28:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2945:segment 7481 2945 128=12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3073:segment 7481 3073 128=-32:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3201:segment 7481 3201 128=40:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3329:segment 7481 3329 128=-20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3457:segment 7481 3457 128=36:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3585:segment 7481 3585 128=-52:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3713:segment 7481 3713 28=12:=by decide +kernel
private theorem combine {b s n m:ℕ} {x y:ℤ} (h:segment b s n=x) (k:segment b (s+n) m=y):segment b s (n+m)=x+y:=by rw [segment_split,h,k]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 120000000 in
theorem value:twist 7481=800:=by
  have h:segment 7481 1 (7481/2)=400:=combine block1 (combine block129 (combine block257 (combine block385 (combine block513 (combine block641 (combine block769 (combine block897 (combine block1025 (combine block1153 (combine block1281 (combine block1409 (combine block1537 (combine block1665 (combine block1793 (combine block1921 (combine block2049 (combine block2177 (combine block2305 (combine block2433 (combine block2561 (combine block2689 (combine block2817 (combine block2945 (combine block3073 (combine block3201 (combine block3329 (combine block3457 (combine block3585 (block3713)))))))))))))))))))))))))))))
  rw [half_twist (by decide) (by decide),h] <;> decide
end Value7481
namespace Value7529
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1:segment 7529 1 128=88:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block129:segment 7529 129 128=8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block257:segment 7529 257 128=-56:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block385:segment 7529 385 128=36:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block513:segment 7529 513 128=32:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block641:segment 7529 641 128=-16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block769:segment 7529 769 128=20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block897:segment 7529 897 128=32:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1025:segment 7529 1025 128=-16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1153:segment 7529 1153 128=-24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1281:segment 7529 1281 128=-44:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1409:segment 7529 1409 128=12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1537:segment 7529 1537 128=-16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1665:segment 7529 1665 128=-36:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1793:segment 7529 1793 128=-40:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1921:segment 7529 1921 128=16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2049:segment 7529 2049 128=-12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2177:segment 7529 2177 128=40:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2305:segment 7529 2305 128=36:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2433:segment 7529 2433 128=116:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2561:segment 7529 2561 128=4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2689:segment 7529 2689 128=-32:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2817:segment 7529 2817 128=-4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2945:segment 7529 2945 128=8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3073:segment 7529 3073 128=56:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3201:segment 7529 3201 128=-24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3329:segment 7529 3329 128=-28:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3457:segment 7529 3457 128=12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3585:segment 7529 3585 128=20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3713:segment 7529 3713 52=-44:=by decide +kernel
private theorem combine {b s n m:ℕ} {x y:ℤ} (h:segment b s n=x) (k:segment b (s+n) m=y):segment b s (n+m)=x+y:=by rw [segment_split,h,k]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 120000000 in
theorem value:twist 7529=288:=by
  have h:segment 7529 1 (7529/2)=144:=combine block1 (combine block129 (combine block257 (combine block385 (combine block513 (combine block641 (combine block769 (combine block897 (combine block1025 (combine block1153 (combine block1281 (combine block1409 (combine block1537 (combine block1665 (combine block1793 (combine block1921 (combine block2049 (combine block2177 (combine block2305 (combine block2433 (combine block2561 (combine block2689 (combine block2817 (combine block2945 (combine block3073 (combine block3201 (combine block3329 (combine block3457 (combine block3585 (block3713)))))))))))))))))))))))))))))
  rw [half_twist (by decide) (by decide),h] <;> decide
end Value7529
namespace Value7561
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1:segment 7561 1 128=48:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block129:segment 7561 129 128=28:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block257:segment 7561 257 128=-16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block385:segment 7561 385 128=0:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block513:segment 7561 513 128=-60:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block641:segment 7561 641 128=40:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block769:segment 7561 769 128=72:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block897:segment 7561 897 128=52:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1025:segment 7561 1025 128=-24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1153:segment 7561 1153 128=-8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1281:segment 7561 1281 128=8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1409:segment 7561 1409 128=36:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1537:segment 7561 1537 128=-28:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1665:segment 7561 1665 128=76:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1793:segment 7561 1793 128=-44:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1921:segment 7561 1921 128=36:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2049:segment 7561 2049 128=-36:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2177:segment 7561 2177 128=24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2305:segment 7561 2305 128=28:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2433:segment 7561 2433 128=0:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2561:segment 7561 2561 128=0:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2689:segment 7561 2689 128=92:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2817:segment 7561 2817 128=104:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2945:segment 7561 2945 128=-48:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3073:segment 7561 3073 128=-24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3201:segment 7561 3201 128=-4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3329:segment 7561 3329 128=-44:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3457:segment 7561 3457 128=72:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3585:segment 7561 3585 128=32:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3713:segment 7561 3713 68=-12:=by decide +kernel
private theorem combine {b s n m:ℕ} {x y:ℤ} (h:segment b s n=x) (k:segment b (s+n) m=y):segment b s (n+m)=x+y:=by rw [segment_split,h,k]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 120000000 in
theorem value:twist 7561=800:=by
  have h:segment 7561 1 (7561/2)=400:=combine block1 (combine block129 (combine block257 (combine block385 (combine block513 (combine block641 (combine block769 (combine block897 (combine block1025 (combine block1153 (combine block1281 (combine block1409 (combine block1537 (combine block1665 (combine block1793 (combine block1921 (combine block2049 (combine block2177 (combine block2305 (combine block2433 (combine block2561 (combine block2689 (combine block2817 (combine block2945 (combine block3073 (combine block3201 (combine block3329 (combine block3457 (combine block3585 (block3713)))))))))))))))))))))))))))))
  rw [half_twist (by decide) (by decide),h] <;> decide
end Value7561
namespace Value7577
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1:segment 7577 1 128=-16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block129:segment 7577 129 128=-4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block257:segment 7577 257 128=36:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block385:segment 7577 385 128=24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block513:segment 7577 513 128=36:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block641:segment 7577 641 128=72:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block769:segment 7577 769 128=-32:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block897:segment 7577 897 128=16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1025:segment 7577 1025 128=16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1153:segment 7577 1153 128=-16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1281:segment 7577 1281 128=-44:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1409:segment 7577 1409 128=64:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1537:segment 7577 1537 128=-16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1665:segment 7577 1665 128=24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1793:segment 7577 1793 128=-16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1921:segment 7577 1921 128=0:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2049:segment 7577 2049 128=-44:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2177:segment 7577 2177 128=60:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2305:segment 7577 2305 128=12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2433:segment 7577 2433 128=40:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2561:segment 7577 2561 128=-20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2689:segment 7577 2689 128=-12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2817:segment 7577 2817 128=-32:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2945:segment 7577 2945 128=-32:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3073:segment 7577 3073 128=4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3201:segment 7577 3201 128=20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3329:segment 7577 3329 128=60:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3457:segment 7577 3457 128=12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3585:segment 7577 3585 128=-48:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3713:segment 7577 3713 76=-20:=by decide +kernel
private theorem combine {b s n m:ℕ} {x y:ℤ} (h:segment b s n=x) (k:segment b (s+n) m=y):segment b s (n+m)=x+y:=by rw [segment_split,h,k]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 120000000 in
theorem value:twist 7577=288:=by
  have h:segment 7577 1 (7577/2)=144:=combine block1 (combine block129 (combine block257 (combine block385 (combine block513 (combine block641 (combine block769 (combine block897 (combine block1025 (combine block1153 (combine block1281 (combine block1409 (combine block1537 (combine block1665 (combine block1793 (combine block1921 (combine block2049 (combine block2177 (combine block2305 (combine block2433 (combine block2561 (combine block2689 (combine block2817 (combine block2945 (combine block3073 (combine block3201 (combine block3329 (combine block3457 (combine block3585 (block3713)))))))))))))))))))))))))))))
  rw [half_twist (by decide) (by decide),h] <;> decide
end Value7577
namespace Value7649
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1:segment 7649 1 128=84:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block129:segment 7649 129 128=48:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block257:segment 7649 257 128=56:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block385:segment 7649 385 128=-20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block513:segment 7649 513 128=48:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block641:segment 7649 641 128=24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block769:segment 7649 769 128=60:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block897:segment 7649 897 128=16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1025:segment 7649 1025 128=-32:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1153:segment 7649 1153 128=-24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1281:segment 7649 1281 128=24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1409:segment 7649 1409 128=-32:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1537:segment 7649 1537 128=8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1665:segment 7649 1665 128=0:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1793:segment 7649 1793 128=-40:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1921:segment 7649 1921 128=-24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2049:segment 7649 2049 128=-8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2177:segment 7649 2177 128=0:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2305:segment 7649 2305 128=4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2433:segment 7649 2433 128=32:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2561:segment 7649 2561 128=68:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2689:segment 7649 2689 128=48:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2817:segment 7649 2817 128=-12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2945:segment 7649 2945 128=44:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3073:segment 7649 3073 128=56:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3201:segment 7649 3201 128=56:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3329:segment 7649 3329 128=-24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3457:segment 7649 3457 128=112:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3585:segment 7649 3585 128=-56:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3713:segment 7649 3713 112=60:=by decide +kernel
private theorem combine {b s n m:ℕ} {x y:ℤ} (h:segment b s n=x) (k:segment b (s+n) m=y):segment b s (n+m)=x+y:=by rw [segment_split,h,k]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 120000000 in
theorem value:twist 7649=1152:=by
  have h:segment 7649 1 (7649/2)=576:=combine block1 (combine block129 (combine block257 (combine block385 (combine block513 (combine block641 (combine block769 (combine block897 (combine block1025 (combine block1153 (combine block1281 (combine block1409 (combine block1537 (combine block1665 (combine block1793 (combine block1921 (combine block2049 (combine block2177 (combine block2305 (combine block2433 (combine block2561 (combine block2689 (combine block2817 (combine block2945 (combine block3073 (combine block3201 (combine block3329 (combine block3457 (combine block3585 (block3713)))))))))))))))))))))))))))))
  rw [half_twist (by decide) (by decide),h] <;> decide
end Value7649
namespace Value7673
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1:segment 7673 1 128=4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block129:segment 7673 129 128=-24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block257:segment 7673 257 128=8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block385:segment 7673 385 128=-24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block513:segment 7673 513 128=-16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block641:segment 7673 641 128=-36:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block769:segment 7673 769 128=12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block897:segment 7673 897 128=4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1025:segment 7673 1025 128=-12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1153:segment 7673 1153 128=0:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1281:segment 7673 1281 128=-52:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1409:segment 7673 1409 128=32:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1537:segment 7673 1537 128=-20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1665:segment 7673 1665 128=-16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1793:segment 7673 1793 128=4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1921:segment 7673 1921 128=32:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2049:segment 7673 2049 128=-16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2177:segment 7673 2177 128=36:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2305:segment 7673 2305 128=32:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2433:segment 7673 2433 128=-4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2561:segment 7673 2561 128=4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2689:segment 7673 2689 128=52:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2817:segment 7673 2817 128=-8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2945:segment 7673 2945 128=52:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3073:segment 7673 3073 128=0:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3201:segment 7673 3201 128=-48:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3329:segment 7673 3329 128=-36:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3457:segment 7673 3457 128=40:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3585:segment 7673 3585 128=-32:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3713:segment 7673 3713 124=48:=by decide +kernel
private theorem combine {b s n m:ℕ} {x y:ℤ} (h:segment b s n=x) (k:segment b (s+n) m=y):segment b s (n+m)=x+y:=by rw [segment_split,h,k]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 120000000 in
theorem value:twist 7673=32:=by
  have h:segment 7673 1 (7673/2)=16:=combine block1 (combine block129 (combine block257 (combine block385 (combine block513 (combine block641 (combine block769 (combine block897 (combine block1025 (combine block1153 (combine block1281 (combine block1409 (combine block1537 (combine block1665 (combine block1793 (combine block1921 (combine block2049 (combine block2177 (combine block2305 (combine block2433 (combine block2561 (combine block2689 (combine block2817 (combine block2945 (combine block3073 (combine block3201 (combine block3329 (combine block3457 (combine block3585 (block3713)))))))))))))))))))))))))))))
  rw [half_twist (by decide) (by decide),h] <;> decide
end Value7673
namespace Value7681
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1:segment 7681 1 128=72:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block129:segment 7681 129 128=-60:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block257:segment 7681 257 128=12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block385:segment 7681 385 128=-12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block513:segment 7681 513 128=-40:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block641:segment 7681 641 128=-32:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block769:segment 7681 769 128=8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block897:segment 7681 897 128=0:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1025:segment 7681 1025 128=8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1153:segment 7681 1153 128=-32:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1281:segment 7681 1281 128=-32:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1409:segment 7681 1409 128=-28:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1537:segment 7681 1537 128=0:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1665:segment 7681 1665 128=68:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1793:segment 7681 1793 128=16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1921:segment 7681 1921 128=4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2049:segment 7681 2049 128=-52:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2177:segment 7681 2177 128=-12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2305:segment 7681 2305 128=-24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2433:segment 7681 2433 128=28:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2561:segment 7681 2561 128=40:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2689:segment 7681 2689 128=56:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2817:segment 7681 2817 128=-8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2945:segment 7681 2945 128=80:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3073:segment 7681 3073 128=-76:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3201:segment 7681 3201 128=-32:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3329:segment 7681 3329 128=24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3457:segment 7681 3457 128=-16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3585:segment 7681 3585 128=92:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3713:segment 7681 3713 128=12:=by decide +kernel
private theorem combine {b s n m:ℕ} {x y:ℤ} (h:segment b s n=x) (k:segment b (s+n) m=y):segment b s (n+m)=x+y:=by rw [segment_split,h,k]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 120000000 in
theorem value:twist 7681=128:=by
  have h:segment 7681 1 (7681/2)=64:=combine block1 (combine block129 (combine block257 (combine block385 (combine block513 (combine block641 (combine block769 (combine block897 (combine block1025 (combine block1153 (combine block1281 (combine block1409 (combine block1537 (combine block1665 (combine block1793 (combine block1921 (combine block2049 (combine block2177 (combine block2305 (combine block2433 (combine block2561 (combine block2689 (combine block2817 (combine block2945 (combine block3073 (combine block3201 (combine block3329 (combine block3457 (combine block3585 (block3713)))))))))))))))))))))))))))))
  rw [half_twist (by decide) (by decide),h] <;> decide
end Value7681
namespace Value7753
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1:segment 7753 1 128=56:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block129:segment 7753 129 128=-40:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block257:segment 7753 257 128=-4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block385:segment 7753 385 128=-32:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block513:segment 7753 513 128=-24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block641:segment 7753 641 128=-68:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block769:segment 7753 769 128=36:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block897:segment 7753 897 128=48:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1025:segment 7753 1025 128=12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1153:segment 7753 1153 128=-20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1281:segment 7753 1281 128=0:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1409:segment 7753 1409 128=-36:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1537:segment 7753 1537 128=48:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1665:segment 7753 1665 128=8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1793:segment 7753 1793 128=-24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1921:segment 7753 1921 128=-12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2049:segment 7753 2049 128=-4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2177:segment 7753 2177 128=-40:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2305:segment 7753 2305 128=52:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2433:segment 7753 2433 128=-68:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2561:segment 7753 2561 128=-16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2689:segment 7753 2689 128=-8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2817:segment 7753 2817 128=4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2945:segment 7753 2945 128=12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3073:segment 7753 3073 128=32:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3201:segment 7753 3201 128=40:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3329:segment 7753 3329 128=-28:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3457:segment 7753 3457 128=132:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3585:segment 7753 3585 128=-52:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3713:segment 7753 3713 128=32:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3841:segment 7753 3841 36=-20:=by decide +kernel
private theorem combine {b s n m:ℕ} {x y:ℤ} (h:segment b s n=x) (k:segment b (s+n) m=y):segment b s (n+m)=x+y:=by rw [segment_split,h,k]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 120000000 in
theorem value:twist 7753=32:=by
  have h:segment 7753 1 (7753/2)=16:=combine block1 (combine block129 (combine block257 (combine block385 (combine block513 (combine block641 (combine block769 (combine block897 (combine block1025 (combine block1153 (combine block1281 (combine block1409 (combine block1537 (combine block1665 (combine block1793 (combine block1921 (combine block2049 (combine block2177 (combine block2305 (combine block2433 (combine block2561 (combine block2689 (combine block2817 (combine block2945 (combine block3073 (combine block3201 (combine block3329 (combine block3457 (combine block3585 (combine block3713 (block3841))))))))))))))))))))))))))))))
  rw [half_twist (by decide) (by decide),h] <;> decide
end Value7753
namespace Value7793
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1:segment 7793 1 128=12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block129:segment 7793 129 128=8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block257:segment 7793 257 128=-40:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block385:segment 7793 385 128=4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block513:segment 7793 513 128=-24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block641:segment 7793 641 128=-24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block769:segment 7793 769 128=-4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block897:segment 7793 897 128=44:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1025:segment 7793 1025 128=-32:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1153:segment 7793 1153 128=36:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1281:segment 7793 1281 128=-64:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1409:segment 7793 1409 128=24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1537:segment 7793 1537 128=8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1665:segment 7793 1665 128=-4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1793:segment 7793 1793 128=4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1921:segment 7793 1921 128=-24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2049:segment 7793 2049 128=36:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2177:segment 7793 2177 128=60:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2305:segment 7793 2305 128=8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2433:segment 7793 2433 128=52:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2561:segment 7793 2561 128=40:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2689:segment 7793 2689 128=-8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2817:segment 7793 2817 128=-20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2945:segment 7793 2945 128=28:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3073:segment 7793 3073 128=76:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3201:segment 7793 3201 128=-24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3329:segment 7793 3329 128=-56:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3457:segment 7793 3457 128=0:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3585:segment 7793 3585 128=-28:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3713:segment 7793 3713 128=28:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3841:segment 7793 3841 56=-52:=by decide +kernel
private theorem combine {b s n m:ℕ} {x y:ℤ} (h:segment b s n=x) (k:segment b (s+n) m=y):segment b s (n+m)=x+y:=by rw [segment_split,h,k]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 120000000 in
theorem value:twist 7793=128:=by
  have h:segment 7793 1 (7793/2)=64:=combine block1 (combine block129 (combine block257 (combine block385 (combine block513 (combine block641 (combine block769 (combine block897 (combine block1025 (combine block1153 (combine block1281 (combine block1409 (combine block1537 (combine block1665 (combine block1793 (combine block1921 (combine block2049 (combine block2177 (combine block2305 (combine block2433 (combine block2561 (combine block2689 (combine block2817 (combine block2945 (combine block3073 (combine block3201 (combine block3329 (combine block3457 (combine block3585 (combine block3713 (block3841))))))))))))))))))))))))))))))
  rw [half_twist (by decide) (by decide),h] <;> decide
end Value7793
namespace Value7817
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1:segment 7817 1 128=-28:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block129:segment 7817 129 128=-68:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block257:segment 7817 257 128=24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block385:segment 7817 385 128=52:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block513:segment 7817 513 128=8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block641:segment 7817 641 128=8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block769:segment 7817 769 128=16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block897:segment 7817 897 128=36:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1025:segment 7817 1025 128=16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1153:segment 7817 1153 128=-12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1281:segment 7817 1281 128=-48:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1409:segment 7817 1409 128=12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1537:segment 7817 1537 128=-28:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1665:segment 7817 1665 128=28:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1793:segment 7817 1793 128=28:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1921:segment 7817 1921 128=-16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2049:segment 7817 2049 128=44:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2177:segment 7817 2177 128=40:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2305:segment 7817 2305 128=-40:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2433:segment 7817 2433 128=16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2561:segment 7817 2561 128=12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2689:segment 7817 2689 128=8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2817:segment 7817 2817 128=0:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2945:segment 7817 2945 128=12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3073:segment 7817 3073 128=8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3201:segment 7817 3201 128=-52:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3329:segment 7817 3329 128=0:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3457:segment 7817 3457 128=-40:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3585:segment 7817 3585 128=-40:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3713:segment 7817 3713 128=-8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3841:segment 7817 3841 68=28:=by decide +kernel
private theorem combine {b s n m:ℕ} {x y:ℤ} (h:segment b s n=x) (k:segment b (s+n) m=y):segment b s (n+m)=x+y:=by rw [segment_split,h,k]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 120000000 in
theorem value:twist 7817=32:=by
  have h:segment 7817 1 (7817/2)=16:=combine block1 (combine block129 (combine block257 (combine block385 (combine block513 (combine block641 (combine block769 (combine block897 (combine block1025 (combine block1153 (combine block1281 (combine block1409 (combine block1537 (combine block1665 (combine block1793 (combine block1921 (combine block2049 (combine block2177 (combine block2305 (combine block2433 (combine block2561 (combine block2689 (combine block2817 (combine block2945 (combine block3073 (combine block3201 (combine block3329 (combine block3457 (combine block3585 (combine block3713 (block3841))))))))))))))))))))))))))))))
  rw [half_twist (by decide) (by decide),h] <;> decide
end Value7817
namespace Value7841
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1:segment 7841 1 128=-8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block129:segment 7841 129 128=76:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block257:segment 7841 257 128=-68:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block385:segment 7841 385 128=36:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block513:segment 7841 513 128=-32:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block641:segment 7841 641 128=-24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block769:segment 7841 769 128=44:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block897:segment 7841 897 128=-4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1025:segment 7841 1025 128=-8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1153:segment 7841 1153 128=68:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1281:segment 7841 1281 128=-48:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1409:segment 7841 1409 128=24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1537:segment 7841 1537 128=20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1665:segment 7841 1665 128=-80:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1793:segment 7841 1793 128=40:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1921:segment 7841 1921 128=56:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2049:segment 7841 2049 128=56:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2177:segment 7841 2177 128=-76:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2305:segment 7841 2305 128=60:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2433:segment 7841 2433 128=40:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2561:segment 7841 2561 128=8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2689:segment 7841 2689 128=-4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2817:segment 7841 2817 128=48:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2945:segment 7841 2945 128=-20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3073:segment 7841 3073 128=-4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3201:segment 7841 3201 128=4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3329:segment 7841 3329 128=-28:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3457:segment 7841 3457 128=-32:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3585:segment 7841 3585 128=28:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3713:segment 7841 3713 128=72:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3841:segment 7841 3841 80=12:=by decide +kernel
private theorem combine {b s n m:ℕ} {x y:ℤ} (h:segment b s n=x) (k:segment b (s+n) m=y):segment b s (n+m)=x+y:=by rw [segment_split,h,k]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 120000000 in
theorem value:twist 7841=512:=by
  have h:segment 7841 1 (7841/2)=256:=combine block1 (combine block129 (combine block257 (combine block385 (combine block513 (combine block641 (combine block769 (combine block897 (combine block1025 (combine block1153 (combine block1281 (combine block1409 (combine block1537 (combine block1665 (combine block1793 (combine block1921 (combine block2049 (combine block2177 (combine block2305 (combine block2433 (combine block2561 (combine block2689 (combine block2817 (combine block2945 (combine block3073 (combine block3201 (combine block3329 (combine block3457 (combine block3585 (combine block3713 (block3841))))))))))))))))))))))))))))))
  rw [half_twist (by decide) (by decide),h] <;> decide
end Value7841
namespace Value7873
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1:segment 7873 1 128=24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block129:segment 7873 129 128=8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block257:segment 7873 257 128=24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block385:segment 7873 385 128=28:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block513:segment 7873 513 128=-24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block641:segment 7873 641 128=68:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block769:segment 7873 769 128=-40:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block897:segment 7873 897 128=44:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1025:segment 7873 1025 128=-52:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1153:segment 7873 1153 128=0:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1281:segment 7873 1281 128=-28:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1409:segment 7873 1409 128=-32:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1537:segment 7873 1537 128=-84:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1665:segment 7873 1665 128=8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1793:segment 7873 1793 128=28:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1921:segment 7873 1921 128=16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2049:segment 7873 2049 128=-12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2177:segment 7873 2177 128=-4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2305:segment 7873 2305 128=24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2433:segment 7873 2433 128=-48:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2561:segment 7873 2561 128=-48:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2689:segment 7873 2689 128=48:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2817:segment 7873 2817 128=20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2945:segment 7873 2945 128=16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3073:segment 7873 3073 128=-4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3201:segment 7873 3201 128=-12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3329:segment 7873 3329 128=52:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3457:segment 7873 3457 128=44:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3585:segment 7873 3585 128=92:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3713:segment 7873 3713 128=-76:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3841:segment 7873 3841 96=-16:=by decide +kernel
private theorem combine {b s n m:ℕ} {x y:ℤ} (h:segment b s n=x) (k:segment b (s+n) m=y):segment b s (n+m)=x+y:=by rw [segment_split,h,k]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 120000000 in
theorem value:twist 7873=128:=by
  have h:segment 7873 1 (7873/2)=64:=combine block1 (combine block129 (combine block257 (combine block385 (combine block513 (combine block641 (combine block769 (combine block897 (combine block1025 (combine block1153 (combine block1281 (combine block1409 (combine block1537 (combine block1665 (combine block1793 (combine block1921 (combine block2049 (combine block2177 (combine block2305 (combine block2433 (combine block2561 (combine block2689 (combine block2817 (combine block2945 (combine block3073 (combine block3201 (combine block3329 (combine block3457 (combine block3585 (combine block3713 (block3841))))))))))))))))))))))))))))))
  rw [half_twist (by decide) (by decide),h] <;> decide
end Value7873
namespace Value7937
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1:segment 7937 1 128=-36:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block129:segment 7937 129 128=32:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block257:segment 7937 257 128=-4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block385:segment 7937 385 128=12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block513:segment 7937 513 128=28:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block641:segment 7937 641 128=-28:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block769:segment 7937 769 128=-16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block897:segment 7937 897 128=0:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1025:segment 7937 1025 128=-16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1153:segment 7937 1153 128=28:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1281:segment 7937 1281 128=-36:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1409:segment 7937 1409 128=12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1537:segment 7937 1537 128=-8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1665:segment 7937 1665 128=-20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1793:segment 7937 1793 128=-36:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1921:segment 7937 1921 128=-16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2049:segment 7937 2049 128=16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2177:segment 7937 2177 128=-32:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2305:segment 7937 2305 128=24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2433:segment 7937 2433 128=40:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2561:segment 7937 2561 128=-32:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2689:segment 7937 2689 128=36:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2817:segment 7937 2817 128=44:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2945:segment 7937 2945 128=32:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3073:segment 7937 3073 128=-52:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3201:segment 7937 3201 128=36:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3329:segment 7937 3329 128=-12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3457:segment 7937 3457 128=44:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3585:segment 7937 3585 128=40:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3713:segment 7937 3713 128=-32:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3841:segment 7937 3841 128=16:=by decide +kernel
private theorem combine {b s n m:ℕ} {x y:ℤ} (h:segment b s n=x) (k:segment b (s+n) m=y):segment b s (n+m)=x+y:=by rw [segment_split,h,k]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 120000000 in
theorem value:twist 7937=128:=by
  have h:segment 7937 1 (7937/2)=64:=combine block1 (combine block129 (combine block257 (combine block385 (combine block513 (combine block641 (combine block769 (combine block897 (combine block1025 (combine block1153 (combine block1281 (combine block1409 (combine block1537 (combine block1665 (combine block1793 (combine block1921 (combine block2049 (combine block2177 (combine block2305 (combine block2433 (combine block2561 (combine block2689 (combine block2817 (combine block2945 (combine block3073 (combine block3201 (combine block3329 (combine block3457 (combine block3585 (combine block3713 (block3841))))))))))))))))))))))))))))))
  rw [half_twist (by decide) (by decide),h] <;> decide
end Value7937
namespace Value7993
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1:segment 7993 1 128=48:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block129:segment 7993 129 128=-36:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block257:segment 7993 257 128=24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block385:segment 7993 385 128=-24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block513:segment 7993 513 128=-80:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block641:segment 7993 641 128=20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block769:segment 7993 769 128=-68:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block897:segment 7993 897 128=48:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1025:segment 7993 1025 128=-8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1153:segment 7993 1153 128=8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1281:segment 7993 1281 128=0:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1409:segment 7993 1409 128=72:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1537:segment 7993 1537 128=-32:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1665:segment 7993 1665 128=0:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1793:segment 7993 1793 128=36:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1921:segment 7993 1921 128=-36:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2049:segment 7993 2049 128=8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2177:segment 7993 2177 128=8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2305:segment 7993 2305 128=8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2433:segment 7993 2433 128=-36:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2561:segment 7993 2561 128=-16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2689:segment 7993 2689 128=12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2817:segment 7993 2817 128=40:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2945:segment 7993 2945 128=-4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3073:segment 7993 3073 128=24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3201:segment 7993 3201 128=-28:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3329:segment 7993 3329 128=8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3457:segment 7993 3457 128=-64:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3585:segment 7993 3585 128=72:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3713:segment 7993 3713 128=28:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3841:segment 7993 3841 128=-4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3969:segment 7993 3969 28=-12:=by decide +kernel
private theorem combine {b s n m:ℕ} {x y:ℤ} (h:segment b s n=x) (k:segment b (s+n) m=y):segment b s (n+m)=x+y:=by rw [segment_split,h,k]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 120000000 in
theorem value:twist 7993=32:=by
  have h:segment 7993 1 (7993/2)=16:=combine block1 (combine block129 (combine block257 (combine block385 (combine block513 (combine block641 (combine block769 (combine block897 (combine block1025 (combine block1153 (combine block1281 (combine block1409 (combine block1537 (combine block1665 (combine block1793 (combine block1921 (combine block2049 (combine block2177 (combine block2305 (combine block2433 (combine block2561 (combine block2689 (combine block2817 (combine block2945 (combine block3073 (combine block3201 (combine block3329 (combine block3457 (combine block3585 (combine block3713 (combine block3841 (block3969)))))))))))))))))))))))))))))))
  rw [half_twist (by decide) (by decide),h] <;> decide
end Value7993
namespace Value8009
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1:segment 8009 1 128=20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block129:segment 8009 129 128=44:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block257:segment 8009 257 128=-60:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block385:segment 8009 385 128=-20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block513:segment 8009 513 128=48:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block641:segment 8009 641 128=-8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block769:segment 8009 769 128=0:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block897:segment 8009 897 128=40:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1025:segment 8009 1025 128=36:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1153:segment 8009 1153 128=20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1281:segment 8009 1281 128=8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1409:segment 8009 1409 128=16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1537:segment 8009 1537 128=-32:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1665:segment 8009 1665 128=-96:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1793:segment 8009 1793 128=4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1921:segment 8009 1921 128=-36:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2049:segment 8009 2049 128=20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2177:segment 8009 2177 128=60:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2305:segment 8009 2305 128=-8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2433:segment 8009 2433 128=8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2561:segment 8009 2561 128=140:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2689:segment 8009 2689 128=48:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2817:segment 8009 2817 128=16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2945:segment 8009 2945 128=28:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3073:segment 8009 3073 128=-84:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3201:segment 8009 3201 128=-36:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3329:segment 8009 3329 128=24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3457:segment 8009 3457 128=-48:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3585:segment 8009 3585 128=-24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3713:segment 8009 3713 128=28:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3841:segment 8009 3841 128=20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3969:segment 8009 3969 36=-32:=by decide +kernel
private theorem combine {b s n m:ℕ} {x y:ℤ} (h:segment b s n=x) (k:segment b (s+n) m=y):segment b s (n+m)=x+y:=by rw [segment_split,h,k]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 120000000 in
theorem value:twist 8009=288:=by
  have h:segment 8009 1 (8009/2)=144:=combine block1 (combine block129 (combine block257 (combine block385 (combine block513 (combine block641 (combine block769 (combine block897 (combine block1025 (combine block1153 (combine block1281 (combine block1409 (combine block1537 (combine block1665 (combine block1793 (combine block1921 (combine block2049 (combine block2177 (combine block2305 (combine block2433 (combine block2561 (combine block2689 (combine block2817 (combine block2945 (combine block3073 (combine block3201 (combine block3329 (combine block3457 (combine block3585 (combine block3713 (combine block3841 (block3969)))))))))))))))))))))))))))))))
  rw [half_twist (by decide) (by decide),h] <;> decide
end Value8009
namespace Value8089
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1:segment 8089 1 128=76:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block129:segment 8089 129 128=-4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block257:segment 8089 257 128=-32:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block385:segment 8089 385 128=-120:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block513:segment 8089 513 128=4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block641:segment 8089 641 128=16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block769:segment 8089 769 128=-20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block897:segment 8089 897 128=40:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1025:segment 8089 1025 128=60:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1153:segment 8089 1153 128=24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1281:segment 8089 1281 128=0:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1409:segment 8089 1409 128=20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1537:segment 8089 1537 128=-12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1665:segment 8089 1665 128=-56:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1793:segment 8089 1793 128=-24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1921:segment 8089 1921 128=-4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2049:segment 8089 2049 128=24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2177:segment 8089 2177 128=-4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2305:segment 8089 2305 128=40:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2433:segment 8089 2433 128=12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2561:segment 8089 2561 128=80:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2689:segment 8089 2689 128=-40:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2817:segment 8089 2817 128=16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2945:segment 8089 2945 128=-20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3073:segment 8089 3073 128=-24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3201:segment 8089 3201 128=16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3329:segment 8089 3329 128=16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3457:segment 8089 3457 128=-4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3585:segment 8089 3585 128=84:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3713:segment 8089 3713 128=48:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3841:segment 8089 3841 128=-20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3969:segment 8089 3969 76=-48:=by decide +kernel
private theorem combine {b s n m:ℕ} {x y:ℤ} (h:segment b s n=x) (k:segment b (s+n) m=y):segment b s (n+m)=x+y:=by rw [segment_split,h,k]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 120000000 in
theorem value:twist 8089=288:=by
  have h:segment 8089 1 (8089/2)=144:=combine block1 (combine block129 (combine block257 (combine block385 (combine block513 (combine block641 (combine block769 (combine block897 (combine block1025 (combine block1153 (combine block1281 (combine block1409 (combine block1537 (combine block1665 (combine block1793 (combine block1921 (combine block2049 (combine block2177 (combine block2305 (combine block2433 (combine block2561 (combine block2689 (combine block2817 (combine block2945 (combine block3073 (combine block3201 (combine block3329 (combine block3457 (combine block3585 (combine block3713 (combine block3841 (block3969)))))))))))))))))))))))))))))))
  rw [half_twist (by decide) (by decide),h] <;> decide
end Value8089
namespace Value8161
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1:segment 8161 1 128=68:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block129:segment 8161 129 128=16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block257:segment 8161 257 128=-44:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block385:segment 8161 385 128=-20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block513:segment 8161 513 128=-12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block641:segment 8161 641 128=60:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block769:segment 8161 769 128=4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block897:segment 8161 897 128=4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1025:segment 8161 1025 128=-40:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1153:segment 8161 1153 128=16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1281:segment 8161 1281 128=12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1409:segment 8161 1409 128=28:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1537:segment 8161 1537 128=52:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1665:segment 8161 1665 128=-36:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1793:segment 8161 1793 128=-32:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1921:segment 8161 1921 128=32:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2049:segment 8161 2049 128=4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2177:segment 8161 2177 128=-148:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2305:segment 8161 2305 128=-16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2433:segment 8161 2433 128=-28:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2561:segment 8161 2561 128=0:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2689:segment 8161 2689 128=-72:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2817:segment 8161 2817 128=-48:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2945:segment 8161 2945 128=12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3073:segment 8161 3073 128=-80:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3201:segment 8161 3201 128=24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3329:segment 8161 3329 128=96:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3457:segment 8161 3457 128=40:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3585:segment 8161 3585 128=96:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3713:segment 8161 3713 128=-12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3841:segment 8161 3841 128=68:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3969:segment 8161 3969 112=20:=by decide +kernel
private theorem combine {b s n m:ℕ} {x y:ℤ} (h:segment b s n=x) (k:segment b (s+n) m=y):segment b s (n+m)=x+y:=by rw [segment_split,h,k]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 120000000 in
theorem value:twist 8161=128:=by
  have h:segment 8161 1 (8161/2)=64:=combine block1 (combine block129 (combine block257 (combine block385 (combine block513 (combine block641 (combine block769 (combine block897 (combine block1025 (combine block1153 (combine block1281 (combine block1409 (combine block1537 (combine block1665 (combine block1793 (combine block1921 (combine block2049 (combine block2177 (combine block2305 (combine block2433 (combine block2561 (combine block2689 (combine block2817 (combine block2945 (combine block3073 (combine block3201 (combine block3329 (combine block3457 (combine block3585 (combine block3713 (combine block3841 (block3969)))))))))))))))))))))))))))))))
  rw [half_twist (by decide) (by decide),h] <;> decide
end Value8161
namespace Value8209
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1:segment 8209 1 128=36:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block129:segment 8209 129 128=20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block257:segment 8209 257 128=-36:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block385:segment 8209 385 128=8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block513:segment 8209 513 128=-12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block641:segment 8209 641 128=28:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block769:segment 8209 769 128=28:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block897:segment 8209 897 128=32:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1025:segment 8209 1025 128=84:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1153:segment 8209 1153 128=-24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1281:segment 8209 1281 128=24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1409:segment 8209 1409 128=-40:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1537:segment 8209 1537 128=72:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1665:segment 8209 1665 128=-60:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1793:segment 8209 1793 128=40:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1921:segment 8209 1921 128=-12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2049:segment 8209 2049 128=-4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2177:segment 8209 2177 128=-52:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2305:segment 8209 2305 128=-44:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2433:segment 8209 2433 128=4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2561:segment 8209 2561 128=16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2689:segment 8209 2689 128=72:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2817:segment 8209 2817 128=0:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2945:segment 8209 2945 128=-44:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3073:segment 8209 3073 128=48:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3201:segment 8209 3201 128=12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3329:segment 8209 3329 128=28:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3457:segment 8209 3457 128=92:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3585:segment 8209 3585 128=-28:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3713:segment 8209 3713 128=68:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3841:segment 8209 3841 128=-56:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3969:segment 8209 3969 128=-16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block4097:segment 8209 4097 8=-28:=by decide +kernel
private theorem combine {b s n m:ℕ} {x y:ℤ} (h:segment b s n=x) (k:segment b (s+n) m=y):segment b s (n+m)=x+y:=by rw [segment_split,h,k]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 120000000 in
theorem value:twist 8209=512:=by
  have h:segment 8209 1 (8209/2)=256:=combine block1 (combine block129 (combine block257 (combine block385 (combine block513 (combine block641 (combine block769 (combine block897 (combine block1025 (combine block1153 (combine block1281 (combine block1409 (combine block1537 (combine block1665 (combine block1793 (combine block1921 (combine block2049 (combine block2177 (combine block2305 (combine block2433 (combine block2561 (combine block2689 (combine block2817 (combine block2945 (combine block3073 (combine block3201 (combine block3329 (combine block3457 (combine block3585 (combine block3713 (combine block3841 (combine block3969 (block4097))))))))))))))))))))))))))))))))
  rw [half_twist (by decide) (by decide),h] <;> decide
end Value8209
namespace Value8233
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1:segment 8233 1 128=64:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block129:segment 8233 129 128=4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block257:segment 8233 257 128=32:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block385:segment 8233 385 128=84:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block513:segment 8233 513 128=-44:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block641:segment 8233 641 128=-28:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block769:segment 8233 769 128=32:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block897:segment 8233 897 128=20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1025:segment 8233 1025 128=-8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1153:segment 8233 1153 128=-40:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1281:segment 8233 1281 128=16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1409:segment 8233 1409 128=-84:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1537:segment 8233 1537 128=-40:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1665:segment 8233 1665 128=-20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1793:segment 8233 1793 128=-28:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1921:segment 8233 1921 128=32:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2049:segment 8233 2049 128=-12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2177:segment 8233 2177 128=8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2305:segment 8233 2305 128=0:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2433:segment 8233 2433 128=60:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2561:segment 8233 2561 128=-4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2689:segment 8233 2689 128=-12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2817:segment 8233 2817 128=56:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2945:segment 8233 2945 128=28:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3073:segment 8233 3073 128=-4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3201:segment 8233 3201 128=20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3329:segment 8233 3329 128=-52:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3457:segment 8233 3457 128=28:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3585:segment 8233 3585 128=-24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3713:segment 8233 3713 128=-36:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3841:segment 8233 3841 128=-4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3969:segment 8233 3969 128=0:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block4097:segment 8233 4097 20=-28:=by decide +kernel
private theorem combine {b s n m:ℕ} {x y:ℤ} (h:segment b s n=x) (k:segment b (s+n) m=y):segment b s (n+m)=x+y:=by rw [segment_split,h,k]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 120000000 in
theorem value:twist 8233=32:=by
  have h:segment 8233 1 (8233/2)=16:=combine block1 (combine block129 (combine block257 (combine block385 (combine block513 (combine block641 (combine block769 (combine block897 (combine block1025 (combine block1153 (combine block1281 (combine block1409 (combine block1537 (combine block1665 (combine block1793 (combine block1921 (combine block2049 (combine block2177 (combine block2305 (combine block2433 (combine block2561 (combine block2689 (combine block2817 (combine block2945 (combine block3073 (combine block3201 (combine block3329 (combine block3457 (combine block3585 (combine block3713 (combine block3841 (combine block3969 (block4097))))))))))))))))))))))))))))))))
  rw [half_twist (by decide) (by decide),h] <;> decide
end Value8233
namespace Value8273
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1:segment 8273 1 128=28:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block129:segment 8273 129 128=-8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block257:segment 8273 257 128=-8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block385:segment 8273 385 128=60:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block513:segment 8273 513 128=28:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block641:segment 8273 641 128=-12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block769:segment 8273 769 128=-20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block897:segment 8273 897 128=12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1025:segment 8273 1025 128=-4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1153:segment 8273 1153 128=-64:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1281:segment 8273 1281 128=-8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1409:segment 8273 1409 128=-32:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1537:segment 8273 1537 128=-24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1665:segment 8273 1665 128=-20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1793:segment 8273 1793 128=8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1921:segment 8273 1921 128=28:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2049:segment 8273 2049 128=16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2177:segment 8273 2177 128=16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2305:segment 8273 2305 128=16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2433:segment 8273 2433 128=112:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2561:segment 8273 2561 128=52:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2689:segment 8273 2689 128=0:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2817:segment 8273 2817 128=-8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2945:segment 8273 2945 128=12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3073:segment 8273 3073 128=-24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3201:segment 8273 3201 128=16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3329:segment 8273 3329 128=-28:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3457:segment 8273 3457 128=-20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3585:segment 8273 3585 128=8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3713:segment 8273 3713 128=40:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3841:segment 8273 3841 128=-68:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3969:segment 8273 3969 128=-16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block4097:segment 8273 4097 40=-24:=by decide +kernel
private theorem combine {b s n m:ℕ} {x y:ℤ} (h:segment b s n=x) (k:segment b (s+n) m=y):segment b s (n+m)=x+y:=by rw [segment_split,h,k]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 120000000 in
theorem value:twist 8273=128:=by
  have h:segment 8273 1 (8273/2)=64:=combine block1 (combine block129 (combine block257 (combine block385 (combine block513 (combine block641 (combine block769 (combine block897 (combine block1025 (combine block1153 (combine block1281 (combine block1409 (combine block1537 (combine block1665 (combine block1793 (combine block1921 (combine block2049 (combine block2177 (combine block2305 (combine block2433 (combine block2561 (combine block2689 (combine block2817 (combine block2945 (combine block3073 (combine block3201 (combine block3329 (combine block3457 (combine block3585 (combine block3713 (combine block3841 (combine block3969 (block4097))))))))))))))))))))))))))))))))
  rw [half_twist (by decide) (by decide),h] <;> decide
end Value8273
namespace Value8297
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1:segment 8297 1 128=52:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block129:segment 8297 129 128=-64:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block257:segment 8297 257 128=0:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block385:segment 8297 385 128=8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block513:segment 8297 513 128=24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block641:segment 8297 641 128=-20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block769:segment 8297 769 128=20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block897:segment 8297 897 128=28:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1025:segment 8297 1025 128=52:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1153:segment 8297 1153 128=20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1281:segment 8297 1281 128=28:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1409:segment 8297 1409 128=-44:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1537:segment 8297 1537 128=8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1665:segment 8297 1665 128=-24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1793:segment 8297 1793 128=-68:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1921:segment 8297 1921 128=0:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2049:segment 8297 2049 128=-40:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2177:segment 8297 2177 128=44:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2305:segment 8297 2305 128=-20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2433:segment 8297 2433 128=8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2561:segment 8297 2561 128=-12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2689:segment 8297 2689 128=-36:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2817:segment 8297 2817 128=36:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2945:segment 8297 2945 128=-40:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3073:segment 8297 3073 128=44:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3201:segment 8297 3201 128=0:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3329:segment 8297 3329 128=60:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3457:segment 8297 3457 128=-52:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3585:segment 8297 3585 128=88:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3713:segment 8297 3713 128=-40:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3841:segment 8297 3841 128=-24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3969:segment 8297 3969 128=0:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block4097:segment 8297 4097 52=-20:=by decide +kernel
private theorem combine {b s n m:ℕ} {x y:ℤ} (h:segment b s n=x) (k:segment b (s+n) m=y):segment b s (n+m)=x+y:=by rw [segment_split,h,k]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 120000000 in
theorem value:twist 8297=32:=by
  have h:segment 8297 1 (8297/2)=16:=combine block1 (combine block129 (combine block257 (combine block385 (combine block513 (combine block641 (combine block769 (combine block897 (combine block1025 (combine block1153 (combine block1281 (combine block1409 (combine block1537 (combine block1665 (combine block1793 (combine block1921 (combine block2049 (combine block2177 (combine block2305 (combine block2433 (combine block2561 (combine block2689 (combine block2817 (combine block2945 (combine block3073 (combine block3201 (combine block3329 (combine block3457 (combine block3585 (combine block3713 (combine block3841 (combine block3969 (block4097))))))))))))))))))))))))))))))))
  rw [half_twist (by decide) (by decide),h] <;> decide
end Value8297
namespace Value8329
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1:segment 8329 1 128=68:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block129:segment 8329 129 128=0:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block257:segment 8329 257 128=-28:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block385:segment 8329 385 128=76:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block513:segment 8329 513 128=-44:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block641:segment 8329 641 128=-52:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block769:segment 8329 769 128=96:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block897:segment 8329 897 128=72:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1025:segment 8329 1025 128=28:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1153:segment 8329 1153 128=-44:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1281:segment 8329 1281 128=-12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1409:segment 8329 1409 128=76:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1537:segment 8329 1537 128=20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1665:segment 8329 1665 128=16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1793:segment 8329 1793 128=-52:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1921:segment 8329 1921 128=0:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2049:segment 8329 2049 128=28:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2177:segment 8329 2177 128=0:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2305:segment 8329 2305 128=-8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2433:segment 8329 2433 128=-56:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2561:segment 8329 2561 128=48:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2689:segment 8329 2689 128=-112:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2817:segment 8329 2817 128=40:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2945:segment 8329 2945 128=16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3073:segment 8329 3073 128=-24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3201:segment 8329 3201 128=-12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3329:segment 8329 3329 128=20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3457:segment 8329 3457 128=16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3585:segment 8329 3585 128=-12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3713:segment 8329 3713 128=44:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3841:segment 8329 3841 128=-8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3969:segment 8329 3969 128=-36:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block4097:segment 8329 4097 68=-20:=by decide +kernel
private theorem combine {b s n m:ℕ} {x y:ℤ} (h:segment b s n=x) (k:segment b (s+n) m=y):segment b s (n+m)=x+y:=by rw [segment_split,h,k]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 120000000 in
theorem value:twist 8329=288:=by
  have h:segment 8329 1 (8329/2)=144:=combine block1 (combine block129 (combine block257 (combine block385 (combine block513 (combine block641 (combine block769 (combine block897 (combine block1025 (combine block1153 (combine block1281 (combine block1409 (combine block1537 (combine block1665 (combine block1793 (combine block1921 (combine block2049 (combine block2177 (combine block2305 (combine block2433 (combine block2561 (combine block2689 (combine block2817 (combine block2945 (combine block3073 (combine block3201 (combine block3329 (combine block3457 (combine block3585 (combine block3713 (combine block3841 (combine block3969 (block4097))))))))))))))))))))))))))))))))
  rw [half_twist (by decide) (by decide),h] <;> decide
end Value8329
namespace Value8353
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1:segment 8353 1 128=52:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block129:segment 8353 129 128=32:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block257:segment 8353 257 128=60:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block385:segment 8353 385 128=12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block513:segment 8353 513 128=60:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block641:segment 8353 641 128=4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block769:segment 8353 769 128=-12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block897:segment 8353 897 128=-24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1025:segment 8353 1025 128=0:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1153:segment 8353 1153 128=-8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1281:segment 8353 1281 128=24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1409:segment 8353 1409 128=-104:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1537:segment 8353 1537 128=4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1665:segment 8353 1665 128=-32:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1793:segment 8353 1793 128=72:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1921:segment 8353 1921 128=-20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2049:segment 8353 2049 128=-16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2177:segment 8353 2177 128=-20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2305:segment 8353 2305 128=-16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2433:segment 8353 2433 128=4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2561:segment 8353 2561 128=-4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2689:segment 8353 2689 128=-28:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2817:segment 8353 2817 128=24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2945:segment 8353 2945 128=44:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3073:segment 8353 3073 128=12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3201:segment 8353 3201 128=-12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3329:segment 8353 3329 128=48:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3457:segment 8353 3457 128=36:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3585:segment 8353 3585 128=-4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3713:segment 8353 3713 128=-20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3841:segment 8353 3841 128=128:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3969:segment 8353 3969 128=-64:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block4097:segment 8353 4097 80=24:=by decide +kernel
private theorem combine {b s n m:ℕ} {x y:ℤ} (h:segment b s n=x) (k:segment b (s+n) m=y):segment b s (n+m)=x+y:=by rw [segment_split,h,k]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 120000000 in
theorem value:twist 8353=512:=by
  have h:segment 8353 1 (8353/2)=256:=combine block1 (combine block129 (combine block257 (combine block385 (combine block513 (combine block641 (combine block769 (combine block897 (combine block1025 (combine block1153 (combine block1281 (combine block1409 (combine block1537 (combine block1665 (combine block1793 (combine block1921 (combine block2049 (combine block2177 (combine block2305 (combine block2433 (combine block2561 (combine block2689 (combine block2817 (combine block2945 (combine block3073 (combine block3201 (combine block3329 (combine block3457 (combine block3585 (combine block3713 (combine block3841 (combine block3969 (block4097))))))))))))))))))))))))))))))))
  rw [half_twist (by decide) (by decide),h] <;> decide
end Value8353
namespace Value8369
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1:segment 8369 1 128=68:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block129:segment 8369 129 128=44:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block257:segment 8369 257 128=-20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block385:segment 8369 385 128=28:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block513:segment 8369 513 128=-16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block641:segment 8369 641 128=-12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block769:segment 8369 769 128=4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block897:segment 8369 897 128=8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1025:segment 8369 1025 128=-20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1153:segment 8369 1153 128=68:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1281:segment 8369 1281 128=0:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1409:segment 8369 1409 128=-12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1537:segment 8369 1537 128=-4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1665:segment 8369 1665 128=-64:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1793:segment 8369 1793 128=0:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1921:segment 8369 1921 128=0:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2049:segment 8369 2049 128=-32:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2177:segment 8369 2177 128=0:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2305:segment 8369 2305 128=-12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2433:segment 8369 2433 128=56:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2561:segment 8369 2561 128=52:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2689:segment 8369 2689 128=108:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2817:segment 8369 2817 128=-40:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2945:segment 8369 2945 128=-28:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3073:segment 8369 3073 128=24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3201:segment 8369 3201 128=44:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3329:segment 8369 3329 128=40:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3457:segment 8369 3457 128=12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3585:segment 8369 3585 128=-8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3713:segment 8369 3713 128=-32:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3841:segment 8369 3841 128=-20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3969:segment 8369 3969 128=20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block4097:segment 8369 4097 88=0:=by decide +kernel
private theorem combine {b s n m:ℕ} {x y:ℤ} (h:segment b s n=x) (k:segment b (s+n) m=y):segment b s (n+m)=x+y:=by rw [segment_split,h,k]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 120000000 in
theorem value:twist 8369=512:=by
  have h:segment 8369 1 (8369/2)=256:=combine block1 (combine block129 (combine block257 (combine block385 (combine block513 (combine block641 (combine block769 (combine block897 (combine block1025 (combine block1153 (combine block1281 (combine block1409 (combine block1537 (combine block1665 (combine block1793 (combine block1921 (combine block2049 (combine block2177 (combine block2305 (combine block2433 (combine block2561 (combine block2689 (combine block2817 (combine block2945 (combine block3073 (combine block3201 (combine block3329 (combine block3457 (combine block3585 (combine block3713 (combine block3841 (combine block3969 (block4097))))))))))))))))))))))))))))))))
  rw [half_twist (by decide) (by decide),h] <;> decide
end Value8369
namespace Value8377
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1:segment 8377 1 128=12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block129:segment 8377 129 128=-4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block257:segment 8377 257 128=64:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block385:segment 8377 385 128=40:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block513:segment 8377 513 128=16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block641:segment 8377 641 128=-32:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block769:segment 8377 769 128=24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block897:segment 8377 897 128=60:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1025:segment 8377 1025 128=-24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1153:segment 8377 1153 128=8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1281:segment 8377 1281 128=44:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1409:segment 8377 1409 128=68:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1537:segment 8377 1537 128=-12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1665:segment 8377 1665 128=8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1793:segment 8377 1793 128=4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1921:segment 8377 1921 128=28:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2049:segment 8377 2049 128=40:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2177:segment 8377 2177 128=28:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2305:segment 8377 2305 128=-8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2433:segment 8377 2433 128=108:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2561:segment 8377 2561 128=-84:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2689:segment 8377 2689 128=-28:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2817:segment 8377 2817 128=8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2945:segment 8377 2945 128=-20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3073:segment 8377 3073 128=-32:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3201:segment 8377 3201 128=8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3329:segment 8377 3329 128=8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3457:segment 8377 3457 128=-8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3585:segment 8377 3585 128=36:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3713:segment 8377 3713 128=56:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3841:segment 8377 3841 128=-32:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3969:segment 8377 3969 128=56:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block4097:segment 8377 4097 92=-40:=by decide +kernel
private theorem combine {b s n m:ℕ} {x y:ℤ} (h:segment b s n=x) (k:segment b (s+n) m=y):segment b s (n+m)=x+y:=by rw [segment_split,h,k]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 120000000 in
theorem value:twist 8377=800:=by
  have h:segment 8377 1 (8377/2)=400:=combine block1 (combine block129 (combine block257 (combine block385 (combine block513 (combine block641 (combine block769 (combine block897 (combine block1025 (combine block1153 (combine block1281 (combine block1409 (combine block1537 (combine block1665 (combine block1793 (combine block1921 (combine block2049 (combine block2177 (combine block2305 (combine block2433 (combine block2561 (combine block2689 (combine block2817 (combine block2945 (combine block3073 (combine block3201 (combine block3329 (combine block3457 (combine block3585 (combine block3713 (combine block3841 (combine block3969 (block4097))))))))))))))))))))))))))))))))
  rw [half_twist (by decide) (by decide),h] <;> decide
end Value8377
namespace Value8513
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1:segment 8513 1 128=-52:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block129:segment 8513 129 128=-40:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block257:segment 8513 257 128=-16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block385:segment 8513 385 128=0:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block513:segment 8513 513 128=48:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block641:segment 8513 641 128=-16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block769:segment 8513 769 128=8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block897:segment 8513 897 128=-12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1025:segment 8513 1025 128=136:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1153:segment 8513 1153 128=24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1281:segment 8513 1281 128=-64:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1409:segment 8513 1409 128=-60:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1537:segment 8513 1537 128=24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1665:segment 8513 1665 128=24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1793:segment 8513 1793 128=-12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1921:segment 8513 1921 128=84:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2049:segment 8513 2049 128=44:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2177:segment 8513 2177 128=24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2305:segment 8513 2305 128=-48:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2433:segment 8513 2433 128=44:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2561:segment 8513 2561 128=24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2689:segment 8513 2689 128=-24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2817:segment 8513 2817 128=28:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2945:segment 8513 2945 128=12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3073:segment 8513 3073 128=92:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3201:segment 8513 3201 128=88:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3329:segment 8513 3329 128=24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3457:segment 8513 3457 128=32:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3585:segment 8513 3585 128=-40:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3713:segment 8513 3713 128=-76:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3841:segment 8513 3841 128=36:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3969:segment 8513 3969 128=-100:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block4097:segment 8513 4097 128=20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block4225:segment 8513 4225 32=0:=by decide +kernel
private theorem combine {b s n m:ℕ} {x y:ℤ} (h:segment b s n=x) (k:segment b (s+n) m=y):segment b s (n+m)=x+y:=by rw [segment_split,h,k]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 120000000 in
theorem value:twist 8513=512:=by
  have h:segment 8513 1 (8513/2)=256:=combine block1 (combine block129 (combine block257 (combine block385 (combine block513 (combine block641 (combine block769 (combine block897 (combine block1025 (combine block1153 (combine block1281 (combine block1409 (combine block1537 (combine block1665 (combine block1793 (combine block1921 (combine block2049 (combine block2177 (combine block2305 (combine block2433 (combine block2561 (combine block2689 (combine block2817 (combine block2945 (combine block3073 (combine block3201 (combine block3329 (combine block3457 (combine block3585 (combine block3713 (combine block3841 (combine block3969 (combine block4097 (block4225)))))))))))))))))))))))))))))))))
  rw [half_twist (by decide) (by decide),h] <;> decide
end Value8513
namespace Value8521
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1:segment 8521 1 128=140:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block129:segment 8521 129 128=-36:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block257:segment 8521 257 128=40:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block385:segment 8521 385 128=44:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block513:segment 8521 513 128=32:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block641:segment 8521 641 128=-40:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block769:segment 8521 769 128=-8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block897:segment 8521 897 128=0:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1025:segment 8521 1025 128=-40:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1153:segment 8521 1153 128=-24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1281:segment 8521 1281 128=36:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1409:segment 8521 1409 128=36:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1537:segment 8521 1537 128=-52:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1665:segment 8521 1665 128=92:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1793:segment 8521 1793 128=72:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1921:segment 8521 1921 128=24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2049:segment 8521 2049 128=0:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2177:segment 8521 2177 128=8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2305:segment 8521 2305 128=4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2433:segment 8521 2433 128=96:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2561:segment 8521 2561 128=92:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2689:segment 8521 2689 128=96:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2817:segment 8521 2817 128=-16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2945:segment 8521 2945 128=36:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3073:segment 8521 3073 128=68:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3201:segment 8521 3201 128=-20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3329:segment 8521 3329 128=24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3457:segment 8521 3457 128=-8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3585:segment 8521 3585 128=16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3713:segment 8521 3713 128=-12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3841:segment 8521 3841 128=108:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3969:segment 8521 3969 128=-8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block4097:segment 8521 4097 128=24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block4225:segment 8521 4225 36=-40:=by decide +kernel
private theorem combine {b s n m:ℕ} {x y:ℤ} (h:segment b s n=x) (k:segment b (s+n) m=y):segment b s (n+m)=x+y:=by rw [segment_split,h,k]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 120000000 in
theorem value:twist 8521=1568:=by
  have h:segment 8521 1 (8521/2)=784:=combine block1 (combine block129 (combine block257 (combine block385 (combine block513 (combine block641 (combine block769 (combine block897 (combine block1025 (combine block1153 (combine block1281 (combine block1409 (combine block1537 (combine block1665 (combine block1793 (combine block1921 (combine block2049 (combine block2177 (combine block2305 (combine block2433 (combine block2561 (combine block2689 (combine block2817 (combine block2945 (combine block3073 (combine block3201 (combine block3329 (combine block3457 (combine block3585 (combine block3713 (combine block3841 (combine block3969 (combine block4097 (block4225)))))))))))))))))))))))))))))))))
  rw [half_twist (by decide) (by decide),h] <;> decide
end Value8521
private theorem values0 {b:ℕ} (h:b∈([7129,7177,7193,7297,7321,7369,7393,7417,7433,7457,7481,7529]:List ℕ)):twist b≠0:=by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · rw [Value7129.value];decide
  · rw [Value7177.value];decide
  · rw [Value7193.value];decide
  · rw [Value7297.value];decide
  · rw [Value7321.value];decide
  · rw [Value7369.value];decide
  · rw [Value7393.value];decide
  · rw [Value7417.value];decide
  · rw [Value7433.value];decide
  · rw [Value7457.value];decide
  · rw [Value7481.value];decide
  · rw [Value7529.value];decide
private theorem values1 {b:ℕ} (h:b∈([7561,7577,7649,7673,7681,7753,7793,7817,7841,7873,7937,7993]:List ℕ)):twist b≠0:=by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · rw [Value7561.value];decide
  · rw [Value7577.value];decide
  · rw [Value7649.value];decide
  · rw [Value7673.value];decide
  · rw [Value7681.value];decide
  · rw [Value7753.value];decide
  · rw [Value7793.value];decide
  · rw [Value7817.value];decide
  · rw [Value7841.value];decide
  · rw [Value7873.value];decide
  · rw [Value7937.value];decide
  · rw [Value7993.value];decide
private theorem values2 {b:ℕ} (h:b∈([8009,8089,8161,8209,8233,8273,8297,8329,8353,8369,8377,8513]:List ℕ)):twist b≠0:=by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · rw [Value8009.value];decide
  · rw [Value8089.value];decide
  · rw [Value8161.value];decide
  · rw [Value8209.value];decide
  · rw [Value8233.value];decide
  · rw [Value8273.value];decide
  · rw [Value8297.value];decide
  · rw [Value8329.value];decide
  · rw [Value8353.value];decide
  · rw [Value8369.value];decide
  · rw [Value8377.value];decide
  · rw [Value8513.value];decide
private theorem values3 {b:ℕ} (h:b∈([8521]:List ℕ)):twist b≠0:=by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  subst b
  rw [Value8521.value];decide
set_option maxRecDepth 32000 in
set_option maxHeartbeats 80000000 in
private theorem census {b:ℕ} (h:b∈([7129,7177,7193,7297,7321,7369,7393,7417,7433,7457,7481,7529,7561,7577,7649,7673,7681,7753,7793,7817,7841,7873,7937,7993,8009,8089,8161,8209,8233,8273,8297,8329,8353,8369,8377,8513,8521]:List ℕ)):b%2=1 ∧ twist b≠0:=by
  have odd:([7129,7177,7193,7297,7321,7369,7393,7417,7433,7457,7481,7529,7561,7577,7649,7673,7681,7753,7793,7817,7841,7873,7937,7993,8009,8089,8161,8209,8233,8273,8297,8329,8353,8369,8377,8513,8521]:List ℕ).all (fun t=>decide (t%2=1))=true:=by decide +kernel
  refine ⟨of_decide_eq_true (List.all_eq_true.mp odd b h),?_⟩
  have eq:([7129,7177,7193,7297,7321,7369,7393,7417,7433,7457,7481,7529,7561,7577,7649,7673,7681,7753,7793,7817,7841,7873,7937,7993,8009,8089,8161,8209,8233,8273,8297,8329,8353,8369,8377,8513,8521]:List ℕ)=([[7129,7177,7193,7297,7321,7369,7393,7417,7433,7457,7481,7529],[7561,7577,7649,7673,7681,7753,7793,7817,7841,7873,7937,7993],[8009,8089,8161,8209,8233,8273,8297,8329,8353,8369,8377,8513],[8521]]:List (List ℕ)).flatten:=by decide +kernel
  rw [eq,List.mem_flatten] at h
  obtain ⟨t,ht,hb⟩:=h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact values0 hb
  · exact values1 hb
  · exact values2 hb
  · exact values3 hb
end PowerfulEuclid.LinkedTwistPrimeThree
open PowerfulEuclid.LinkedTwistPrimeThree
theorem PowerfulEuclid.VerifiedTwists.PrimeThree : OMA.R_mo_191889_R1_H1_R1_H1_R2_H2_R1_H2_R1.H3 :=by
  intro w law b mem
  have same:w=canonical:=canonical_unique law
  subst w
  obtain ⟨odd,z⟩:=census mem
  intro vanishes
  exact z ((canonical_value b odd).symm.trans vanishes)
