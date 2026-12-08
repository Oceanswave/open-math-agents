import Mathlib
namespace PowerfulEuclid.TwistSymbols
open scoped BigOperators

def inv64:Array ℕ:=#[0,1,0,43,0,13,0,55,0,57,0,35,0,5,0,47,0,49,0,27,0,61,0,39,0,41,0,19,0,53,0,31,0,33,0,11,0,45,0,23,0,25,0,3,0,37,0,15,0,17,0,59,0,29,0,7,0,9,0,51,0,21,0,63]
def manin:Array ℤ:=#[2,0,4,4,2,0,0,0,1,0,0,4,2,0,0,0,0,0,0,0,-2,-4,0,0,-1,0,0,0,-2,-4,-4,0,-2,0,-4,-4,-2,0,0,0,-1,0,0,-4,-2,0,0,0,0,0,0,0,2,4,0,0,1,0,0,0,2,4,4,0,-2,-4,-2,0,-1,0,-2,0,0,0,2,0,1,0,2,4,2,4,2,0,1,0,2,0,0,0,-2,0,-1,0,-2,-4]

def edge (c d:ℕ):ℤ:=if d%2=1 then manin[(c*inv64[d%64]!)%64]!
    else manin[64+((d*inv64[c%64]!)%64)/2]!

def rel (c d:ℕ):Bool:= if c%2=1 ∨ d%2=1 then decide (
    edge c d + edge d (64-c)=0 ∧ edge c d + edge d (128-c-d) + edge (128-c-d) c=0 ∧
    edge (64-c) d=edge c d) else true

def checks (i:ℕ):Bool:=(List.range 4).all fun k=>(List.range 64).all fun d=>rel (4*i+k) d

private theorem row0:checks 0=true:=by decide +kernel
private theorem row1:checks 1=true:=by decide +kernel
private theorem row2:checks 2=true:=by decide +kernel
private theorem row3:checks 3=true:=by decide +kernel
private theorem row4:checks 4=true:=by decide +kernel
private theorem row5:checks 5=true:=by decide +kernel
private theorem row6:checks 6=true:=by decide +kernel
private theorem row7:checks 7=true:=by decide +kernel
private theorem row8:checks 8=true:=by decide +kernel
private theorem row9:checks 9=true:=by decide +kernel
private theorem row10:checks 10=true:=by decide +kernel
private theorem row11:checks 11=true:=by decide +kernel
private theorem row12:checks 12=true:=by decide +kernel
private theorem row13:checks 13=true:=by decide +kernel
private theorem row14:checks 14=true:=by decide +kernel
private theorem row15:checks 15=true:=by decide +kernel
set_option maxHeartbeats 3500000 in
theorem manin_relations:∀c d:Fin 64,c.val%2=1 ∨ d.val%2=1 →
    edge c d + edge d (64-c.val)=0 ∧
    edge c d + edge d (128-c.val-d.val) + edge (128-c.val-d.val) c=0 ∧
    edge (64-c.val) d=edge c d:=by
  intro c d h
  have i:c.val/4<16:=by have b:=c.isLt;omega
  have all_:checks (c.val/4)=true:=by
    interval_cases c.val/4
    · exact row0
    · exact row1
    · exact row2
    · exact row3
    · exact row4
    · exact row5
    · exact row6
    · exact row7
    · exact row8
    · exact row9
    · exact row10
    · exact row11
    · exact row12
    · exact row13
    · exact row14
    · exact row15
  have g:=List.all_eq_true.mp (List.all_eq_true.mp all_ (c.val%4) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))) d.val (List.mem_range.mpr d.isLt)
  simpa only [rel,Nat.div_add_mod,if_pos h,decide_eq_true_eq] using g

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

#print axioms manin_relations
#print axioms jac_correct
#print axioms twist_eq
end PowerfulEuclid.TwistSymbols

