import OMAReductions.R_mo_191889_R1_H1_R1_H1_R2_H2_R1
import Mathlib
/-! The normalized level-64 character sums on the listed parameters are nonzero. The Euclidean paths and the quadratic characters are evaluated in bounded blocks. Credit: @Oceanswave. -/
namespace PowerfulEuclid.LinkedTwistComposite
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

namespace Value697
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block0:segment 697 0 128=62:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block128:segment 697 128 128=10:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block256:segment 697 256 128=16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block384:segment 697 384 128=-10:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block512:segment 697 512 128=-4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block640:segment 697 640 57=54:=by decide +kernel
private theorem combine {b s n m:ℕ} {x y:ℤ} (h:segment b s n=x) (k:segment b (s+n) m=y):segment b s (n+m)=x+y:=by rw [segment_split,h,k]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 120000000 in
theorem value:twist 697=128:=(twist_segment _).trans (combine block0 (combine block128 (combine block256 (combine block384 (combine block512 (block640))))))
end Value697
namespace Value1241
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block0:segment 1241 0 128=34:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block128:segment 1241 128 128=64:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block256:segment 1241 256 128=-14:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block384:segment 1241 384 128=4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block512:segment 1241 512 128=-52:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block640:segment 1241 640 128=-8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block768:segment 1241 768 128=38:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block896:segment 1241 896 128=-4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1024:segment 1241 1024 128=64:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1152:segment 1241 1152 89=2:=by decide +kernel
private theorem combine {b s n m:ℕ} {x y:ℤ} (h:segment b s n=x) (k:segment b (s+n) m=y):segment b s (n+m)=x+y:=by rw [segment_split,h,k]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 120000000 in
theorem value:twist 1241=128:=(twist_segment _).trans (combine block0 (combine block128 (combine block256 (combine block384 (combine block512 (combine block640 (combine block768 (combine block896 (combine block1024 (block1152))))))))))
end Value1241
namespace Value1649
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block0:segment 1649 0 128=46:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block128:segment 1649 128 128=22:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block256:segment 1649 256 128=60:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block384:segment 1649 384 128=48:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block512:segment 1649 512 128=56:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block640:segment 1649 640 128=2:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block768:segment 1649 768 128=58:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block896:segment 1649 896 128=-10:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1024:segment 1649 1024 128=64:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1152:segment 1649 1152 128=36:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1280:segment 1649 1280 128=72:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1408:segment 1649 1408 128=18:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1536:segment 1649 1536 113=40:=by decide +kernel
private theorem combine {b s n m:ℕ} {x y:ℤ} (h:segment b s n=x) (k:segment b (s+n) m=y):segment b s (n+m)=x+y:=by rw [segment_split,h,k]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 120000000 in
theorem value:twist 1649=512:=(twist_segment _).trans (combine block0 (combine block128 (combine block256 (combine block384 (combine block512 (combine block640 (combine block768 (combine block896 (combine block1024 (combine block1152 (combine block1280 (combine block1408 (block1536)))))))))))))
end Value1649
namespace Value3281
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block0:segment 3281 0 128=68:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block128:segment 3281 128 128=42:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block256:segment 3281 256 128=38:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block384:segment 3281 384 128=58:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block512:segment 3281 512 128=48:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block640:segment 3281 640 128=-36:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block768:segment 3281 768 128=32:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block896:segment 3281 896 128=50:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1024:segment 3281 1024 128=18:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1152:segment 3281 1152 128=78:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1280:segment 3281 1280 128=-4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1408:segment 3281 1408 128=-104:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1536:segment 3281 1536 128=-60:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1664:segment 3281 1664 128=-26:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1792:segment 3281 1792 128=-94:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1920:segment 3281 1920 128=42:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2048:segment 3281 2048 128=52:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2176:segment 3281 2176 128=20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2304:segment 3281 2304 128=26:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2432:segment 3281 2432 128=48:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2560:segment 3281 2560 128=0:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2688:segment 3281 2688 128=20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2816:segment 3281 2816 128=74:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2944:segment 3281 2944 128=34:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3072:segment 3281 3072 128=50:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3200:segment 3281 3200 81=38:=by decide +kernel
private theorem combine {b s n m:ℕ} {x y:ℤ} (h:segment b s n=x) (k:segment b (s+n) m=y):segment b s (n+m)=x+y:=by rw [segment_split,h,k]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 120000000 in
theorem value:twist 3281=512:=(twist_segment _).trans (combine block0 (combine block128 (combine block256 (combine block384 (combine block512 (combine block640 (combine block768 (combine block896 (combine block1024 (combine block1152 (combine block1280 (combine block1408 (combine block1536 (combine block1664 (combine block1792 (combine block1920 (combine block2048 (combine block2176 (combine block2304 (combine block2432 (combine block2560 (combine block2688 (combine block2816 (combine block2944 (combine block3072 (block3200))))))))))))))))))))))))))
end Value3281
namespace Value3961
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block0:segment 3961 0 128=4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block128:segment 3961 128 128=62:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block256:segment 3961 256 128=-6:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block384:segment 3961 384 128=10:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block512:segment 3961 512 128=-90:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block640:segment 3961 640 128=18:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block768:segment 3961 768 128=58:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block896:segment 3961 896 128=-2:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1024:segment 3961 1024 128=18:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1152:segment 3961 1152 128=46:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1280:segment 3961 1280 128=-60:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1408:segment 3961 1408 128=16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1536:segment 3961 1536 128=-48:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1664:segment 3961 1664 128=76:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1792:segment 3961 1792 128=-60:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1920:segment 3961 1920 128=48:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2048:segment 3961 2048 128=-44:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2176:segment 3961 2176 128=60:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2304:segment 3961 2304 128=-46:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2432:segment 3961 2432 128=10:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2560:segment 3961 2560 128=-62:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2688:segment 3961 2688 128=44:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2816:segment 3961 2816 128=24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2944:segment 3961 2944 128=12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3072:segment 3961 3072 128=28:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3200:segment 3961 3200 128=24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3328:segment 3961 3328 128=-96:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3456:segment 3961 3456 128=20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3584:segment 3961 3584 128=0:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3712:segment 3961 3712 128=52:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3840:segment 3961 3840 121=12:=by decide +kernel
private theorem combine {b s n m:ℕ} {x y:ℤ} (h:segment b s n=x) (k:segment b (s+n) m=y):segment b s (n+m)=x+y:=by rw [segment_split,h,k]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 120000000 in
theorem value:twist 3961=128:=(twist_segment _).trans (combine block0 (combine block128 (combine block256 (combine block384 (combine block512 (combine block640 (combine block768 (combine block896 (combine block1024 (combine block1152 (combine block1280 (combine block1408 (combine block1536 (combine block1664 (combine block1792 (combine block1920 (combine block2048 (combine block2176 (combine block2304 (combine block2432 (combine block2560 (combine block2688 (combine block2816 (combine block2944 (combine block3072 (combine block3200 (combine block3328 (combine block3456 (combine block3584 (combine block3712 (block3840)))))))))))))))))))))))))))))))
end Value3961
namespace Value3977
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block0:segment 3977 0 128=26:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block128:segment 3977 128 128=0:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block256:segment 3977 256 128=-28:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block384:segment 3977 384 128=38:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block512:segment 3977 512 128=12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block640:segment 3977 640 128=-20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block768:segment 3977 768 128=-42:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block896:segment 3977 896 128=24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1024:segment 3977 1024 128=-38:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1152:segment 3977 1152 128=2:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1280:segment 3977 1280 128=20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1408:segment 3977 1408 128=-16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1536:segment 3977 1536 128=82:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1664:segment 3977 1664 128=12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1792:segment 3977 1792 128=-16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1920:segment 3977 1920 128=22:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2048:segment 3977 2048 128=14:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2176:segment 3977 2176 128=-32:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2304:segment 3977 2304 128=82:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2432:segment 3977 2432 128=0:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2560:segment 3977 2560 128=-12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2688:segment 3977 2688 128=14:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2816:segment 3977 2816 128=-4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2944:segment 3977 2944 128=4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3072:segment 3977 3072 128=-22:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3200:segment 3977 3200 128=-58:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3328:segment 3977 3328 128=16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3456:segment 3977 3456 128=24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3584:segment 3977 3584 128=18:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3712:segment 3977 3712 128=-56:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3840:segment 3977 3840 128=64:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3968:segment 3977 3968 9=-2:=by decide +kernel
private theorem combine {b s n m:ℕ} {x y:ℤ} (h:segment b s n=x) (k:segment b (s+n) m=y):segment b s (n+m)=x+y:=by rw [segment_split,h,k]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 120000000 in
theorem value:twist 3977=128:=(twist_segment _).trans (combine block0 (combine block128 (combine block256 (combine block384 (combine block512 (combine block640 (combine block768 (combine block896 (combine block1024 (combine block1152 (combine block1280 (combine block1408 (combine block1536 (combine block1664 (combine block1792 (combine block1920 (combine block2048 (combine block2176 (combine block2304 (combine block2432 (combine block2560 (combine block2688 (combine block2816 (combine block2944 (combine block3072 (combine block3200 (combine block3328 (combine block3456 (combine block3584 (combine block3712 (combine block3840 (block3968))))))))))))))))))))))))))))))))
end Value3977
namespace Value5321
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block0:segment 5321 0 128=28:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block128:segment 5321 128 128=84:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block256:segment 5321 256 128=52:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block384:segment 5321 384 128=0:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block512:segment 5321 512 128=-44:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block640:segment 5321 640 128=52:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block768:segment 5321 768 128=-18:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block896:segment 5321 896 128=-14:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1024:segment 5321 1024 128=30:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1152:segment 5321 1152 128=-110:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1280:segment 5321 1280 128=6:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1408:segment 5321 1408 128=-40:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1536:segment 5321 1536 128=72:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1664:segment 5321 1664 128=8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1792:segment 5321 1792 128=-44:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1920:segment 5321 1920 128=16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2048:segment 5321 2048 128=-74:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2176:segment 5321 2176 128=34:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2304:segment 5321 2304 128=-20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2432:segment 5321 2432 128=8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2560:segment 5321 2560 128=16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2688:segment 5321 2688 128=70:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2816:segment 5321 2816 128=58:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2944:segment 5321 2944 128=-78:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3072:segment 5321 3072 128=38:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3200:segment 5321 3200 128=-106:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3328:segment 5321 3328 128=2:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3456:segment 5321 3456 128=14:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3584:segment 5321 3584 128=0:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3712:segment 5321 3712 128=28:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3840:segment 5321 3840 128=12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3968:segment 5321 3968 128=-68:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block4096:segment 5321 4096 128=-84:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block4224:segment 5321 4224 128=34:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block4352:segment 5321 4352 128=2:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block4480:segment 5321 4480 128=20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block4608:segment 5321 4608 128=4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block4736:segment 5321 4736 128=-16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block4864:segment 5321 4864 128=-14:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block4992:segment 5321 4992 128=78:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block5120:segment 5321 5120 128=82:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block5248:segment 5321 5248 73=10:=by decide +kernel
private theorem combine {b s n m:ℕ} {x y:ℤ} (h:segment b s n=x) (k:segment b (s+n) m=y):segment b s (n+m)=x+y:=by rw [segment_split,h,k]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 120000000 in
theorem value:twist 5321=128:=(twist_segment _).trans (combine block0 (combine block128 (combine block256 (combine block384 (combine block512 (combine block640 (combine block768 (combine block896 (combine block1024 (combine block1152 (combine block1280 (combine block1408 (combine block1536 (combine block1664 (combine block1792 (combine block1920 (combine block2048 (combine block2176 (combine block2304 (combine block2432 (combine block2560 (combine block2688 (combine block2816 (combine block2944 (combine block3072 (combine block3200 (combine block3328 (combine block3456 (combine block3584 (combine block3712 (combine block3840 (combine block3968 (combine block4096 (combine block4224 (combine block4352 (combine block4480 (combine block4608 (combine block4736 (combine block4864 (combine block4992 (combine block5120 (block5248))))))))))))))))))))))))))))))))))))))))))
end Value5321
namespace Value6001
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block0:segment 6001 0 128=92:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block128:segment 6001 128 128=8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block256:segment 6001 256 128=-20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block384:segment 6001 384 128=-4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block512:segment 6001 512 128=10:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block640:segment 6001 640 128=14:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block768:segment 6001 768 128=42:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block896:segment 6001 896 128=-8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1024:segment 6001 1024 128=-16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1152:segment 6001 1152 128=-4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1280:segment 6001 1280 128=2:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1408:segment 6001 1408 128=-66:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1536:segment 6001 1536 128=-2:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1664:segment 6001 1664 128=-82:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1792:segment 6001 1792 128=90:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1920:segment 6001 1920 128=52:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2048:segment 6001 2048 128=28:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2176:segment 6001 2176 128=52:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2304:segment 6001 2304 128=24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2432:segment 6001 2432 128=20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2560:segment 6001 2560 128=-4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2688:segment 6001 2688 128=58:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2816:segment 6001 2816 128=-26:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2944:segment 6001 2944 128=-22:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3072:segment 6001 3072 128=-46:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3200:segment 6001 3200 128=78:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3328:segment 6001 3328 128=16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3456:segment 6001 3456 128=8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3584:segment 6001 3584 128=20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3712:segment 6001 3712 128=58:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3840:segment 6001 3840 128=34:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3968:segment 6001 3968 128=62:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block4096:segment 6001 4096 128=64:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block4224:segment 6001 4224 128=-68:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block4352:segment 6001 4352 128=24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block4480:segment 6001 4480 128=-106:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block4608:segment 6001 4608 128=10:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block4736:segment 6001 4736 128=12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block4864:segment 6001 4864 128=-36:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block4992:segment 6001 4992 128=8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block5120:segment 6001 5120 128=38:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block5248:segment 6001 5248 128=18:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block5376:segment 6001 5376 128=14:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block5504:segment 6001 5504 128=4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block5632:segment 6001 5632 128=-32:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block5760:segment 6001 5760 128=12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block5888:segment 6001 5888 113=82:=by decide +kernel
private theorem combine {b s n m:ℕ} {x y:ℤ} (h:segment b s n=x) (k:segment b (s+n) m=y):segment b s (n+m)=x+y:=by rw [segment_split,h,k]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 120000000 in
theorem value:twist 6001=512:=(twist_segment _).trans (combine block0 (combine block128 (combine block256 (combine block384 (combine block512 (combine block640 (combine block768 (combine block896 (combine block1024 (combine block1152 (combine block1280 (combine block1408 (combine block1536 (combine block1664 (combine block1792 (combine block1920 (combine block2048 (combine block2176 (combine block2304 (combine block2432 (combine block2560 (combine block2688 (combine block2816 (combine block2944 (combine block3072 (combine block3200 (combine block3328 (combine block3456 (combine block3584 (combine block3712 (combine block3840 (combine block3968 (combine block4096 (combine block4224 (combine block4352 (combine block4480 (combine block4608 (combine block4736 (combine block4864 (combine block4992 (combine block5120 (combine block5248 (combine block5376 (combine block5504 (combine block5632 (combine block5760 (block5888)))))))))))))))))))))))))))))))))))))))))))))))
end Value6001
namespace Value6953
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block0:segment 6953 0 128=44:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block128:segment 6953 128 128=36:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block256:segment 6953 256 128=6:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block384:segment 6953 384 128=50:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block512:segment 6953 512 128=34:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block640:segment 6953 640 128=-4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block768:segment 6953 768 128=92:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block896:segment 6953 896 128=28:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1024:segment 6953 1024 128=-2:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1152:segment 6953 1152 128=-10:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1280:segment 6953 1280 128=26:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1408:segment 6953 1408 128=-32:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1536:segment 6953 1536 128=-84:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1664:segment 6953 1664 128=-16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1792:segment 6953 1792 128=-14:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1920:segment 6953 1920 128=30:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2048:segment 6953 2048 128=74:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2176:segment 6953 2176 128=16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2304:segment 6953 2304 128=-72:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2432:segment 6953 2432 128=56:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2560:segment 6953 2560 128=-20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2688:segment 6953 2688 128=26:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2816:segment 6953 2816 128=-2:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2944:segment 6953 2944 128=-10:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3072:segment 6953 3072 128=0:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3200:segment 6953 3200 128=0:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3328:segment 6953 3328 128=-8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3456:segment 6953 3456 128=22:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3584:segment 6953 3584 128=10:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3712:segment 6953 3712 128=2:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3840:segment 6953 3840 128=-32:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3968:segment 6953 3968 128=-8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block4096:segment 6953 4096 128=28:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block4224:segment 6953 4224 128=-2:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block4352:segment 6953 4352 128=4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block4480:segment 6953 4480 128=-10:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block4608:segment 6953 4608 128=18:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block4736:segment 6953 4736 128=44:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block4864:segment 6953 4864 128=8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block4992:segment 6953 4992 128=20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block5120:segment 6953 5120 128=-14:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block5248:segment 6953 5248 128=-70:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block5376:segment 6953 5376 128=-58:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block5504:segment 6953 5504 128=24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block5632:segment 6953 5632 128=12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block5760:segment 6953 5760 128=0:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block5888:segment 6953 5888 128=-2:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block6016:segment 6953 6016 128=66:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block6144:segment 6953 6144 128=18:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block6272:segment 6953 6272 128=60:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block6400:segment 6953 6400 128=54:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block6528:segment 6953 6528 128=-6:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block6656:segment 6953 6656 128=44:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block6784:segment 6953 6784 128=22:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block6912:segment 6953 6912 41=14:=by decide +kernel
private theorem combine {b s n m:ℕ} {x y:ℤ} (h:segment b s n=x) (k:segment b (s+n) m=y):segment b s (n+m)=x+y:=by rw [segment_split,h,k]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 120000000 in
theorem value:twist 6953=512:=(twist_segment _).trans (combine block0 (combine block128 (combine block256 (combine block384 (combine block512 (combine block640 (combine block768 (combine block896 (combine block1024 (combine block1152 (combine block1280 (combine block1408 (combine block1536 (combine block1664 (combine block1792 (combine block1920 (combine block2048 (combine block2176 (combine block2304 (combine block2432 (combine block2560 (combine block2688 (combine block2816 (combine block2944 (combine block3072 (combine block3200 (combine block3328 (combine block3456 (combine block3584 (combine block3712 (combine block3840 (combine block3968 (combine block4096 (combine block4224 (combine block4352 (combine block4480 (combine block4608 (combine block4736 (combine block4864 (combine block4992 (combine block5120 (combine block5248 (combine block5376 (combine block5504 (combine block5632 (combine block5760 (combine block5888 (combine block6016 (combine block6144 (combine block6272 (combine block6400 (combine block6528 (combine block6656 (combine block6784 (block6912)))))))))))))))))))))))))))))))))))))))))))))))))))))))
end Value6953
namespace Value7913
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block0:segment 7913 0 128=84:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block128:segment 7913 128 128=32:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block256:segment 7913 256 128=-2:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block384:segment 7913 384 128=-32:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block512:segment 7913 512 128=48:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block640:segment 7913 640 128=14:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block768:segment 7913 768 128=76:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block896:segment 7913 896 128=32:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1024:segment 7913 1024 128=12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1152:segment 7913 1152 128=-84:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1280:segment 7913 1280 128=-80:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1408:segment 7913 1408 128=6:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1536:segment 7913 1536 128=40:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1664:segment 7913 1664 128=-124:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1792:segment 7913 1792 128=58:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1920:segment 7913 1920 128=8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2048:segment 7913 2048 128=2:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2176:segment 7913 2176 128=-54:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2304:segment 7913 2304 128=44:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2432:segment 7913 2432 128=-4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2560:segment 7913 2560 128=2:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2688:segment 7913 2688 128=-8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2816:segment 7913 2816 128=40:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2944:segment 7913 2944 128=2:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3072:segment 7913 3072 128=-42:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3200:segment 7913 3200 128=-24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3328:segment 7913 3328 128=38:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3456:segment 7913 3456 128=-48:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3584:segment 7913 3584 128=52:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3712:segment 7913 3712 128=-98:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3840:segment 7913 3840 128=64:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3968:segment 7913 3968 128=64:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block4096:segment 7913 4096 128=-116:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block4224:segment 7913 4224 128=88:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block4352:segment 7913 4352 128=-40:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block4480:segment 7913 4480 128=34:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block4608:segment 7913 4608 128=-56:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block4736:segment 7913 4736 128=-16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block4864:segment 7913 4864 128=34:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block4992:segment 7913 4992 128=40:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block5120:segment 7913 5120 128=-56:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block5248:segment 7913 5248 128=8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block5376:segment 7913 5376 128=32:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block5504:segment 7913 5504 128=12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block5632:segment 7913 5632 128=-46:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block5760:segment 7913 5760 128=24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block5888:segment 7913 5888 128=-24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block6016:segment 7913 6016 128=26:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block6144:segment 7913 6144 128=-84:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block6272:segment 7913 6272 128=42:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block6400:segment 7913 6400 128=-62:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block6528:segment 7913 6528 128=-12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block6656:segment 7913 6656 128=-92:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block6784:segment 7913 6784 128=38:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block6912:segment 7913 6912 128=48:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block7040:segment 7913 7040 128=20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block7168:segment 7913 7168 128=38:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block7296:segment 7913 7296 128=38:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block7424:segment 7913 7424 128=8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block7552:segment 7913 7552 128=-38:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block7680:segment 7913 7680 128=52:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block7808:segment 7913 7808 105=70:=by decide +kernel
private theorem combine {b s n m:ℕ} {x y:ℤ} (h:segment b s n=x) (k:segment b (s+n) m=y):segment b s (n+m)=x+y:=by rw [segment_split,h,k]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 120000000 in
theorem value:twist 7913=128:=(twist_segment _).trans (combine block0 (combine block128 (combine block256 (combine block384 (combine block512 (combine block640 (combine block768 (combine block896 (combine block1024 (combine block1152 (combine block1280 (combine block1408 (combine block1536 (combine block1664 (combine block1792 (combine block1920 (combine block2048 (combine block2176 (combine block2304 (combine block2432 (combine block2560 (combine block2688 (combine block2816 (combine block2944 (combine block3072 (combine block3200 (combine block3328 (combine block3456 (combine block3584 (combine block3712 (combine block3840 (combine block3968 (combine block4096 (combine block4224 (combine block4352 (combine block4480 (combine block4608 (combine block4736 (combine block4864 (combine block4992 (combine block5120 (combine block5248 (combine block5376 (combine block5504 (combine block5632 (combine block5760 (combine block5888 (combine block6016 (combine block6144 (combine block6272 (combine block6400 (combine block6528 (combine block6656 (combine block6784 (combine block6912 (combine block7040 (combine block7168 (combine block7296 (combine block7424 (combine block7552 (combine block7680 (block7808))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
end Value7913
namespace Value8249
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block0:segment 8249 0 128=58:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block128:segment 8249 128 128=70:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block256:segment 8249 256 128=6:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block384:segment 8249 384 128=122:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block512:segment 8249 512 128=20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block640:segment 8249 640 128=18:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block768:segment 8249 768 128=62:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block896:segment 8249 896 128=60:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1024:segment 8249 1024 128=4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1152:segment 8249 1152 128=30:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1280:segment 8249 1280 128=30:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1408:segment 8249 1408 128=6:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1536:segment 8249 1536 128=36:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1664:segment 8249 1664 128=-78:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1792:segment 8249 1792 128=38:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1920:segment 8249 1920 128=84:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2048:segment 8249 2048 128=-8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2176:segment 8249 2176 128=-10:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2304:segment 8249 2304 128=-2:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2432:segment 8249 2432 128=10:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2560:segment 8249 2560 128=12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2688:segment 8249 2688 128=38:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2816:segment 8249 2816 128=-24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2944:segment 8249 2944 128=34:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3072:segment 8249 3072 128=48:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3200:segment 8249 3200 128=-22:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3328:segment 8249 3328 128=-30:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3456:segment 8249 3456 128=-2:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3584:segment 8249 3584 128=-48:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3712:segment 8249 3712 128=54:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3840:segment 8249 3840 128=-8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3968:segment 8249 3968 128=-22:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block4096:segment 8249 4096 128=-24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block4224:segment 8249 4224 128=6:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block4352:segment 8249 4352 128=6:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block4480:segment 8249 4480 128=-10:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block4608:segment 8249 4608 128=-12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block4736:segment 8249 4736 128=-36:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block4864:segment 8249 4864 128=-10:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block4992:segment 8249 4992 128=-14:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block5120:segment 8249 5120 128=56:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block5248:segment 8249 5248 128=6:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block5376:segment 8249 5376 128=18:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block5504:segment 8249 5504 128=54:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block5632:segment 8249 5632 128=-28:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block5760:segment 8249 5760 128=24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block5888:segment 8249 5888 128=-22:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block6016:segment 8249 6016 128=-18:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block6144:segment 8249 6144 128=72:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block6272:segment 8249 6272 128=18:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block6400:segment 8249 6400 128=2:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block6528:segment 8249 6528 128=10:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block6656:segment 8249 6656 128=-2:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block6784:segment 8249 6784 128=26:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block6912:segment 8249 6912 128=34:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block7040:segment 8249 7040 128=-42:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block7168:segment 8249 7168 128=64:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block7296:segment 8249 7296 128=58:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block7424:segment 8249 7424 128=46:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block7552:segment 8249 7552 128=6:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block7680:segment 8249 7680 128=38:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block7808:segment 8249 7808 128=94:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block7936:segment 8249 7936 128=86:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block8064:segment 8249 8064 128=38:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block8192:segment 8249 8192 57=22:=by decide +kernel
private theorem combine {b s n m:ℕ} {x y:ℤ} (h:segment b s n=x) (k:segment b (s+n) m=y):segment b s (n+m)=x+y:=by rw [segment_split,h,k]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 120000000 in
theorem value:twist 8249=1152:=(twist_segment _).trans (combine block0 (combine block128 (combine block256 (combine block384 (combine block512 (combine block640 (combine block768 (combine block896 (combine block1024 (combine block1152 (combine block1280 (combine block1408 (combine block1536 (combine block1664 (combine block1792 (combine block1920 (combine block2048 (combine block2176 (combine block2304 (combine block2432 (combine block2560 (combine block2688 (combine block2816 (combine block2944 (combine block3072 (combine block3200 (combine block3328 (combine block3456 (combine block3584 (combine block3712 (combine block3840 (combine block3968 (combine block4096 (combine block4224 (combine block4352 (combine block4480 (combine block4608 (combine block4736 (combine block4864 (combine block4992 (combine block5120 (combine block5248 (combine block5376 (combine block5504 (combine block5632 (combine block5760 (combine block5888 (combine block6016 (combine block6144 (combine block6272 (combine block6400 (combine block6528 (combine block6656 (combine block6784 (combine block6912 (combine block7040 (combine block7168 (combine block7296 (combine block7424 (combine block7552 (combine block7680 (combine block7808 (combine block7936 (combine block8064 (block8192)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
end Value8249
namespace Value8857
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block0:segment 8857 0 128=68:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block128:segment 8857 128 128=-16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block256:segment 8857 256 128=18:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block384:segment 8857 384 128=68:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block512:segment 8857 512 128=24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block640:segment 8857 640 128=36:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block768:segment 8857 768 128=74:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block896:segment 8857 896 128=-92:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1024:segment 8857 1024 128=32:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1152:segment 8857 1152 128=12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1280:segment 8857 1280 128=-2:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1408:segment 8857 1408 128=8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1536:segment 8857 1536 128=-28:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1664:segment 8857 1664 128=0:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1792:segment 8857 1792 128=-6:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1920:segment 8857 1920 128=-80:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2048:segment 8857 2048 128=-28:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2176:segment 8857 2176 128=20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2304:segment 8857 2304 128=-48:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2432:segment 8857 2432 128=-22:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2560:segment 8857 2560 128=2:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2688:segment 8857 2688 128=6:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2816:segment 8857 2816 128=-8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2944:segment 8857 2944 128=-10:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3072:segment 8857 3072 128=6:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3200:segment 8857 3200 128=66:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3328:segment 8857 3328 128=-24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3456:segment 8857 3456 128=10:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3584:segment 8857 3584 128=-2:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3712:segment 8857 3712 128=-26:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3840:segment 8857 3840 128=-20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3968:segment 8857 3968 128=42:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block4096:segment 8857 4096 128=2:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block4224:segment 8857 4224 128=-30:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block4352:segment 8857 4352 128=24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block4480:segment 8857 4480 128=-64:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block4608:segment 8857 4608 128=44:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block4736:segment 8857 4736 128=40:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block4864:segment 8857 4864 128=-2:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block4992:segment 8857 4992 128=-28:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block5120:segment 8857 5120 128=-52:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block5248:segment 8857 5248 128=60:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block5376:segment 8857 5376 128=-38:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block5504:segment 8857 5504 128=44:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block5632:segment 8857 5632 128=44:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block5760:segment 8857 5760 128=-32:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block5888:segment 8857 5888 128=-10:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block6016:segment 8857 6016 128=48:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block6144:segment 8857 6144 128=-8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block6272:segment 8857 6272 128=-64:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block6400:segment 8857 6400 128=-42:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block6528:segment 8857 6528 128=20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block6656:segment 8857 6656 128=-22:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block6784:segment 8857 6784 128=-50:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block6912:segment 8857 6912 128=-56:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block7040:segment 8857 7040 128=18:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block7168:segment 8857 7168 128=2:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block7296:segment 8857 7296 128=-18:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block7424:segment 8857 7424 128=-24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block7552:segment 8857 7552 128=10:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block7680:segment 8857 7680 128=40:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block7808:segment 8857 7808 128=-72:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block7936:segment 8857 7936 128=44:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block8064:segment 8857 8064 128=54:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block8192:segment 8857 8192 128=24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block8320:segment 8857 8320 128=60:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block8448:segment 8857 8448 128=52:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block8576:segment 8857 8576 128=-26:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block8704:segment 8857 8704 128=40:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block8832:segment 8857 8832 25=16:=by decide +kernel
private theorem combine {b s n m:ℕ} {x y:ℤ} (h:segment b s n=x) (k:segment b (s+n) m=y):segment b s (n+m)=x+y:=by rw [segment_split,h,k]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 120000000 in
theorem value:twist 8857=128:=(twist_segment _).trans (combine block0 (combine block128 (combine block256 (combine block384 (combine block512 (combine block640 (combine block768 (combine block896 (combine block1024 (combine block1152 (combine block1280 (combine block1408 (combine block1536 (combine block1664 (combine block1792 (combine block1920 (combine block2048 (combine block2176 (combine block2304 (combine block2432 (combine block2560 (combine block2688 (combine block2816 (combine block2944 (combine block3072 (combine block3200 (combine block3328 (combine block3456 (combine block3584 (combine block3712 (combine block3840 (combine block3968 (combine block4096 (combine block4224 (combine block4352 (combine block4480 (combine block4608 (combine block4736 (combine block4864 (combine block4992 (combine block5120 (combine block5248 (combine block5376 (combine block5504 (combine block5632 (combine block5760 (combine block5888 (combine block6016 (combine block6144 (combine block6272 (combine block6400 (combine block6528 (combine block6656 (combine block6784 (combine block6912 (combine block7040 (combine block7168 (combine block7296 (combine block7424 (combine block7552 (combine block7680 (combine block7808 (combine block7936 (combine block8064 (combine block8192 (combine block8320 (combine block8448 (combine block8576 (combine block8704 (block8832))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
end Value8857
namespace Value9673
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block0:segment 9673 0 128=20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block128:segment 9673 128 128=4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block256:segment 9673 256 128=14:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block384:segment 9673 384 128=-20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block512:segment 9673 512 128=28:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block640:segment 9673 640 128=16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block768:segment 9673 768 128=6:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block896:segment 9673 896 128=24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1024:segment 9673 1024 128=44:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1152:segment 9673 1152 128=-28:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1280:segment 9673 1280 128=6:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1408:segment 9673 1408 128=112:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1536:segment 9673 1536 128=74:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1664:segment 9673 1664 128=-2:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1792:segment 9673 1792 128=-46:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block1920:segment 9673 1920 128=-36:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2048:segment 9673 2048 128=-50:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2176:segment 9673 2176 128=46:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2304:segment 9673 2304 128=-84:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2432:segment 9673 2432 128=50:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2560:segment 9673 2560 128=-4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2688:segment 9673 2688 128=10:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2816:segment 9673 2816 128=30:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block2944:segment 9673 2944 128=-46:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3072:segment 9673 3072 128=-28:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3200:segment 9673 3200 128=18:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3328:segment 9673 3328 128=42:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3456:segment 9673 3456 128=-34:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3584:segment 9673 3584 128=60:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3712:segment 9673 3712 128=34:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3840:segment 9673 3840 128=-20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block3968:segment 9673 3968 128=0:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block4096:segment 9673 4096 128=8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block4224:segment 9673 4224 128=-26:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block4352:segment 9673 4352 128=-20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block4480:segment 9673 4480 128=62:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block4608:segment 9673 4608 128=-22:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block4736:segment 9673 4736 128=28:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block4864:segment 9673 4864 128=6:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block4992:segment 9673 4992 128=16:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block5120:segment 9673 5120 128=20:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block5248:segment 9673 5248 128=-52:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block5376:segment 9673 5376 128=-14:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block5504:segment 9673 5504 128=24:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block5632:segment 9673 5632 128=-72:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block5760:segment 9673 5760 128=60:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block5888:segment 9673 5888 128=54:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block6016:segment 9673 6016 128=-4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block6144:segment 9673 6144 128=-8:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block6272:segment 9673 6272 128=76:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block6400:segment 9673 6400 128=-30:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block6528:segment 9673 6528 128=-4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block6656:segment 9673 6656 128=-32:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block6784:segment 9673 6784 128=28:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block6912:segment 9673 6912 128=-4:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block7040:segment 9673 7040 128=42:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block7168:segment 9673 7168 128=-12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block7296:segment 9673 7296 128=-60:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block7424:segment 9673 7424 128=44:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block7552:segment 9673 7552 128=-66:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block7680:segment 9673 7680 128=-44:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block7808:segment 9673 7808 128=-30:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block7936:segment 9673 7936 128=42:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block8064:segment 9673 8064 128=106:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block8192:segment 9673 8192 128=32:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block8320:segment 9673 8320 128=-14:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block8448:segment 9673 8448 128=22:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block8576:segment 9673 8576 128=34:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block8704:segment 9673 8704 128=0:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block8832:segment 9673 8832 128=12:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block8960:segment 9673 8960 128=26:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block9088:segment 9673 9088 128=-22:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block9216:segment 9673 9216 128=26:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block9344:segment 9673 9344 128=0:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block9472:segment 9673 9472 128=10:=by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem block9600:segment 9673 9600 73=30:=by decide +kernel
private theorem combine {b s n m:ℕ} {x y:ℤ} (h:segment b s n=x) (k:segment b (s+n) m=y):segment b s (n+m)=x+y:=by rw [segment_split,h,k]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 120000000 in
theorem value:twist 9673=512:=(twist_segment _).trans (combine block0 (combine block128 (combine block256 (combine block384 (combine block512 (combine block640 (combine block768 (combine block896 (combine block1024 (combine block1152 (combine block1280 (combine block1408 (combine block1536 (combine block1664 (combine block1792 (combine block1920 (combine block2048 (combine block2176 (combine block2304 (combine block2432 (combine block2560 (combine block2688 (combine block2816 (combine block2944 (combine block3072 (combine block3200 (combine block3328 (combine block3456 (combine block3584 (combine block3712 (combine block3840 (combine block3968 (combine block4096 (combine block4224 (combine block4352 (combine block4480 (combine block4608 (combine block4736 (combine block4864 (combine block4992 (combine block5120 (combine block5248 (combine block5376 (combine block5504 (combine block5632 (combine block5760 (combine block5888 (combine block6016 (combine block6144 (combine block6272 (combine block6400 (combine block6528 (combine block6656 (combine block6784 (combine block6912 (combine block7040 (combine block7168 (combine block7296 (combine block7424 (combine block7552 (combine block7680 (combine block7808 (combine block7936 (combine block8064 (combine block8192 (combine block8320 (combine block8448 (combine block8576 (combine block8704 (combine block8832 (combine block8960 (combine block9088 (combine block9216 (combine block9344 (combine block9472 (block9600))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
end Value9673
private theorem values0 {b:ℕ} (h:b∈([697,1241,1649,3281,3961,3977,5321,6001,6953,7913,8249,8857]:List ℕ)):twist b≠0:=by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · rw [Value697.value];decide
  · rw [Value1241.value];decide
  · rw [Value1649.value];decide
  · rw [Value3281.value];decide
  · rw [Value3961.value];decide
  · rw [Value3977.value];decide
  · rw [Value5321.value];decide
  · rw [Value6001.value];decide
  · rw [Value6953.value];decide
  · rw [Value7913.value];decide
  · rw [Value8249.value];decide
  · rw [Value8857.value];decide
private theorem values1 {b:ℕ} (h:b∈([9673]:List ℕ)):twist b≠0:=by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  subst b
  rw [Value9673.value];decide
set_option maxRecDepth 32000 in
set_option maxHeartbeats 80000000 in
private theorem census {b:ℕ} (h:b∈([697,1241,1649,3281,3961,3977,5321,6001,6953,7913,8249,8857,9673]:List ℕ)):b%2=1 ∧ twist b≠0:=by
  have odd:([697,1241,1649,3281,3961,3977,5321,6001,6953,7913,8249,8857,9673]:List ℕ).all (fun t=>decide (t%2=1))=true:=by decide +kernel
  refine ⟨of_decide_eq_true (List.all_eq_true.mp odd b h),?_⟩
  have eq:([697,1241,1649,3281,3961,3977,5321,6001,6953,7913,8249,8857,9673]:List ℕ)=([[697,1241,1649,3281,3961,3977,5321,6001,6953,7913,8249,8857],[9673]]:List (List ℕ)).flatten:=by decide +kernel
  rw [eq,List.mem_flatten] at h
  obtain ⟨t,ht,hb⟩:=h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl
  · exact values0 hb
  · exact values1 hb
end PowerfulEuclid.LinkedTwistComposite
open PowerfulEuclid.LinkedTwistComposite
theorem PowerfulEuclid.VerifiedTwists.Composite : OMA.R_mo_191889_R1_H1_R1_H1_R2_H2_R1.H3 :=by
  intro w law b mem
  have same:w=canonical:=canonical_unique law
  subst w
  obtain ⟨odd,z⟩:=census mem
  intro vanishes
  exact z ((canonical_value b odd).symm.trans vanishes)
